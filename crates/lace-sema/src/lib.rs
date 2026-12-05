#![allow(
    clippy::upper_case_acronyms,
    reason = "HIR, ID, and POSIX use the repository's conventional compiler/domain spellings."
)]

//! Checked semantic meaning for Lace programs.
//!
//! # Problem and boundary
//!
//! Concrete syntax records what a source file wrote. This crate determines what
//! that syntax means: it builds declaration identity and lexical scope, checks
//! types and generic constraints, resolves overloads and protocol evidence,
//! validates control flow, and produces typed high-level IR (HIR). Its successful
//! output is [`CheckedProgram`], the semantic authority from which
//! backend-independent lowering begins.
//!
//! The crate consumes `lace-syntax` trees whose locations come from
//! `lace-source`, and reports failures as structured `lace-diagnostics` values.
//! Target-dependent checking consumes one compiler-neutral
//! [`TargetDescription`] resolved before this crate is entered.
//! It has no dependency on Lace LIR, LLVM, linking, the command-line interface,
//! or driver policy. The production driver is responsible for parsing and for
//! supplying the explicitly trusted kernel, the ordinary prelude, and
//! document-local literate scrap inventories. The LIR lowerer is the principal
//! production consumer of a successful checked program; semantic tests and
//! inspection tools also use the focused kernel-only entry points and
//! [`dump_hir_program`].
//! One exact nullary kernel trap is the deliberate exception to the usual rule
//! that a call's result type determines whether it can continue. Its source
//! signature returns ordinary `Unit`, while its authenticated declaration
//! identity contributes untargeted noncontinuation to HIR control flow. A
//! same-spelled ordinary function receives no such authority.
//!
//! # Ownership and invariants
//!
//! One [`CheckedProgram`] owns every semantic identity that gives its HIR
//! meaning. [`TypeID`], [`DeclBindingID`], [`DeclContentID`], [`EnumID`],
//! [`EnumCaseID`], [`EnumCasePayloadSlotID`], [`StructID`], protocol identities,
//! substitution environments, and related handles are valid only with the
//! stores from that exact program. Spelling and arena index alone are never
//! semantic identity. Public accessors resolve or inspect those handles;
//! clients do not construct HIR nodes or combine stores from independent
//! checks.
//!
//! HIR is checked semantic evidence, not a second syntax tree and not a stable
//! interchange format. It retains the selected declaration reference, normalized
//! checked types, explicit conversions and evidence, and structural control-flow
//! facts needed by later lowering. It does not ask a backend to repeat name
//! lookup, overload ranking, inference, or conformance search. Source-facing
//! spelling and spans remain where they are useful for diagnostics and dumps, but
//! they do not replace exact semantic identities.
//!
//! # Construction
//!
//! Semantic checking is one atomic request:
//!
//! 1. The trusted [`KernelSyntaxInput`] passes a complete structural role gate
//!    before a checker or semantic-program owner exists. Malformed role, kind,
//!    name, arity, label, and annotation structure therefore returns only
//!    kernel-source diagnostics.
//! 2. A checker allocates a fresh owner, binds validated primitive names to
//!    canonical terms and structural families to exact declaration identities,
//!    resolves every written intrinsic signature through that kernel scope, and
//!    publishes the complete kernel registries only after every required source
//!    signature matches its independent compiler contract.
//! 3. All supplied declaration chunks and literate declaration definitions are
//!    indexed before bodies are checked, making forward references independent
//!    of source order.
//! 4. After target facilities and imports are known, foreign declarations pass
//!    one identity-free validation batch. Only a completely healthy batch is
//!    bound into ordinary lookup and the program-owned foreign store.
//! 5. Whole-scope metadata and redeclarations are sealed, then memoized semantic
//!    queries compute signatures, generic and protocol facts, struct closures,
//!    and function bodies. The inference solver may create checker-local drafts;
//!    only solved, owner-consistent facts become HIR.
//! 6. The checker publishes [`CheckedProgram`] only after inference is quiescent,
//!    required definitions are complete, and no diagnostic was emitted. Failure
//!    returns [`SemanticError`] and never exposes a partially checked program.
//!
//! A diagnostic's semantic cause, severity, labels, and supporting notes belong
//! to the checker or query that detects the failed rule. `lace-diagnostics` owns
//! the presentation-neutral data model and rendering machinery; a renderer must
//! not infer new language meaning or decide which semantic failure occurred.
//!
//! # Reading order
//!
//! Start with the checking entry points and [`CheckedProgram`] below, then read
//! the HIR definitions beginning at [`HIRModule`]. For the identities behind
//! those nodes, continue with [`DeclarationIndex`], [`TypeStore`],
//! [`SemanticDatabase`], [`EnumStore`], [`StructStore`], [`ProtocolStore`], and
//! [`ForeignFunctionStore`] in their focused modules. Read the checker
//! implementation and its foreign, elaboration, solver, overload, protocol,
//! and control-flow helpers last: those are construction algorithms for the
//! public checked representation, not alternate semantic models.

mod argument_matching;
mod arrays;
mod assignment_checking;
mod binding_checking;
mod callable_instantiation;
mod compile_time;
mod compiler_operations;
mod conformance_resolution;
mod control_flow;
mod convertibility;
mod core;
mod declaration_visibility;
mod declarations;
mod elaboration;
mod enum_checking;
mod enum_construction;
mod enum_matching;
mod enums;
mod foreign_checking;
mod foreign_functions;
mod foreign_symbol_contracts;
mod generic_constraints;
mod identity;
mod implicit_conversions;
mod inhabitation;
mod integer_literals;
mod kernel;
mod local_scope;
mod locals;
mod modules;
mod named_member_projection;
mod nominal_instantiation;
mod operator_association;
mod operator_metadata;
mod overload;
mod prelude;
mod protocol_checking;
#[cfg(test)]
mod protocol_contract_tests;
#[cfg(test)]
mod protocol_declaration_contract_tests;
mod protocols;
mod query;
mod scalar_boundaries;
mod semantic_database;
mod solver;
mod specialization;
mod string_literals;
mod struct_checking;
mod struct_construction;
mod structs;
mod target_facilities;
mod tuples;
mod type_presentation;
mod types;
mod while_checking;

pub use arrays::{
    HIRArrayBoundsEvidence, HIRArrayCountBase, HIRArrayCountExpression, HIRArrayElementSelection,
    HIRArrayExpression, HIRArrayIndexExpression, HIRRepeatedArrayExpression,
};
pub use compile_time::{
    CheckedTypeTerm, CompileTimeIntrinsic, CompileTimeNormalForm, CompileTimeNormalizationError,
    CompileTimeNormalizer, CompileTimeTerm, CompileTimeTermStore, CompileTimeTermStoreError,
    CompoundCompileTimeTermID, ConcreteRecovery, ConcreteValue, DefinitionalEquality,
    NeutralCompileTimeTerm, NormalizationEnvironment,
};
pub use compiler_operations::{CompilerOperation, CompilerOperationID};
pub use conformance_resolution::{
    ConformanceResolution, ConformanceResolutionCapability, ConformanceResolutionError,
};
pub use control_flow::{
    HIRControlFlowSummary, HIRControlTransfer, HIRControlTransferKind, HIRControlTransferTargetID,
};
pub use convertibility::{
    TypeConvertibilityClassification, TypeConvertibilityWitness, UserDefinedTypeConversionWitness,
};
pub use core::{
    CheckedCoreArrayConstructor, CheckedCoreByteType, CheckedCoreRegistry, CheckedCoreStringType,
    CoreArrayConstructorID, CoreScalarType, CoreStructuralType,
};
pub use declaration_visibility::DeclarationVisibility;
pub use declarations::{
    AliasDeclContent, BuiltinTypeDeclContent, CompilerOperationDeclContent,
    CoreScalarTypeDeclContent, CoreStringTypeDeclContent, CoreStructuralTypeDeclContent,
    DeclBinding, DeclContent, DeclContentKind, DeclName, DeclOrigin, DeclRef, DeclarationIndex,
    DeclarationSelectionError, EnumDeclContent, ForeignByteRegionOperationDeclContent,
    ForeignByteRegionTypeDeclContent, ForeignFunctionDeclContent, FunctionDeclContent,
    FunctionParameterDeclContent, FunctionRequirementDeclContent,
    FunctionRequirementParameterDeclContent, GenericDeclContent, GenericParameterDeclContent,
    ImplementationDeclContent, ImplementationKind, ImplementationMemberError, IndexedSyntax,
    IndexedSyntaxKind, KernelIntrinsicDeclContent, KernelStructuralTypeDeclContent,
    LookupCandidate, NameLookup, NamedDeclName, OverloadSet, ProtocolDeclContent,
    ReservedInterfaceThisBinding, Scope, SourceSyntaxOrigin, StructDeclContent,
    SubstitutionEnvironment, SubstitutionEnvironmentError, SynthesizedDeclOrigin,
    SynthesizedDeclRole, TargetCarrierDeclContent, TargetPointerConstructorDeclContent,
};
pub use enum_checking::{EnumCasePayloadSlot, EnumCaseSignature, EnumSignature};
pub use enum_construction::{HIREnumCaseConstructionExpression, HIREnumCasePayloadInitializer};
pub use enum_matching::{
    HIREnumCasePayloadBindingPattern, HIREnumCasePayloadPattern, HIRMatchArmIndex,
    HIRMatchCaseDecision, HIRMatchDecisionPlan, HIRMatchExpression, HIRMatchExpressionArm,
    HIRMatchPattern, HIRMatchStatement, HIRMatchStatementArm,
};
pub use enums::{
    EnumCase, EnumCaseScrapDefinitionSource, EnumCaseScrapExpansion, EnumCaseScrapReferenceSource,
    EnumCaseSource, EnumCaseUseSiteInventory, EnumDefinition, EnumStore, EnumStoreError,
};
use foreign_checking::IndexedForeignFunction;
pub use foreign_functions::{
    CheckedForeignFunction, CheckedForeignLinkage, ForeignABICompatibilitySignature,
    ForeignABILoweringSignature, ForeignABIParameterProjection, ForeignABIParameterSlot,
    ForeignABIResult, ForeignABIValueType, ForeignFunctionID, ForeignFunctionParameter,
    ForeignFunctionStore, ForeignSymbolName, HIRForeignFunction,
};
pub use foreign_symbol_contracts::{
    validate_foreign_symbol_contracts, CheckedForeignSymbolContractOccurrence,
    ForeignSymbolContractConflict, ForeignSymbolContractConflicts, ForeignSymbolContractDifference,
    ForeignSymbolContractOrigin,
};
pub use generic_constraints::{
    ConformanceEvidence, GenericConformanceRequirement, GenericConformanceRequirementRef,
};
pub use identity::{
    ArrayTypeID, ConformanceWitnessID, DeclBindingID, DeclContentID, EnumCaseID,
    EnumCasePayloadSlotID, EnumID, FieldID, FunctionTypeID, ModuleID, ModuleProviderClosureID,
    OperatorDeclarationID, OperatorMetadataProviderID, PrecedenceGroupID, ProtocolConstructorID,
    ProtocolPropositionID, ScopeID, SemanticProgramID, StructConstructorID, StructID,
    SubstitutionEnvironmentID, SyntaxID, TupleTypeID, TypeID,
};
pub use kernel::{
    CheckedKernel, CheckedKernelIntrinsicParameter, CheckedKernelIntrinsicSignature,
    KernelIntrinsic, KernelIntrinsicDeclarations, KernelIntrinsicParameterContract,
    KernelIntrinsicSignature, KernelPrimitiveTypeDeclarations, KernelPrimitiveTypeRole,
    KernelStructuralTypeDeclarations, KernelStructuralTypeRole, KernelSyntaxInput,
    EMBEDDED_KERNEL_SOURCE, EMBEDDED_KERNEL_SOURCE_NAME,
};
pub use locals::{
    HIRAssignmentStatement, HIRBindingPattern, HIRBindingStatement, HIRInoutParameterPlace,
    HIRLocalBinding, HIRLocalPlace, HIRPlace, HIRPlaceCapabilities, HIRPlaceProjection,
    HIRPlaceReadExpression, HIRPlaceRoot, HIRPlaceRootIdentity, HIRPlaceRootRef, HIRProjectedPlace,
    HIRStoredFieldPlaceProjection, HIRTupleBindingPattern, HIRTupleElementPlaceProjection,
    LocalBindingID, LocalBindingMutability,
};
pub use modules::{
    discover_effective_module_imports, CheckedModule, CheckedModuleImportEdge,
    CheckedModuleImportGraph, CheckedModuleImportProvenance, CheckedModuleInventory,
    CheckedModuleProvenance, EnvironmentModuleKind, EnvironmentModuleRole,
    EnvironmentModuleSourcePartRole, EnvironmentModuleSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleName, ModuleProviderClosure, ModuleProviderClosureStore,
    ModuleSourceChunk, ModuleSyntaxInput, ProviderVisibilityContext, SemanticProgramCheckError,
    SemanticProgramInput, SemanticProgramInputError,
};
pub use named_member_projection::HIRStoredFieldProjectionExpression;
pub use operator_metadata::{
    OperatorCallable, OperatorCallableRole, OperatorDeclaration, OperatorKey,
    OperatorMetadataLookupError, OperatorMetadataProvider, OperatorMetadataProviderSource,
    OperatorMetadataStore, OperatorProviderProjection, PrecedenceAssociativity,
    PrecedenceComparison, PrecedenceGroup,
};
pub use prelude::{
    CheckedPrelude, CompilerPreludeRoles, ImplicitConvertibilityRole, PreludeSyntaxInput,
    StandardInt32OperatorRoles, StandardIntOperatorRoles, StandardOperatorRole,
    EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
pub use protocol_checking::{
    ConformanceTemplate, ConformanceTemplateMapping, ImplementationSignature,
    ProtocolRequirementSignature, ProtocolSignature, RequirementImplementationProvenance,
    SpecializedProtocolSignature,
};
pub use protocols::{
    ConformanceWitness, ProtocolConstructor, ProtocolProposition, ProtocolStore,
    ProtocolStoreError, RequirementImplementation,
};
pub use scalar_boundaries::{
    CheckedScalarBoundaryOperation, CheckedScalarBoundaryRegistry, ScalarBoundaryOperation,
    ScalarBoundaryOperationID, ScalarBoundaryOutcomeEvidence,
};
pub use semantic_database::{
    RedeclarationValidation, SemanticDatabase, SemanticFact, SemanticFactRecord, SemanticQuery,
    SemanticQueryCyclePolicy,
};
pub use specialization::{GenericSpecializationError, SpecializationArgument};
pub use string_literals::{
    CheckedStringOperation, CheckedStringOperationRegistry, HIRStringBoundsEvidence,
    HIRStringCodeUnitCountExpression, HIRStringCodeUnitExpression, HIRStringLiteralExpression,
    HIRStringScalarProvenance, StringOperation, StringOperationID,
};
use struct_construction::StructConstructionCallee;
pub use struct_construction::{HIRStructConstructionExpression, HIRStructFieldInitializer};
use structs::StoredFieldSyntaxSpans;
pub use structs::{
    MemberwiseConstructorParameterSignature, MemberwiseConstructorSignature,
    MemberwiseConstructorVisibility, MemberwiseConstructorVisibilityBlocker, StoredField,
    StoredFieldMutability, StructClosureLookupError, StructCopyableClosure,
    StructCopyableClosureGap, StructCopyableClosureMembership, StructDefinition,
    StructFieldScrapDefinitionSource, StructFieldScrapExpansion, StructFieldScrapReferenceSource,
    StructFieldSignature, StructFieldSource, StructRuntimeClosure, StructRuntimeGap,
    StructRuntimeReadiness, StructSignature, StructStore, StructStoreError,
};
pub use target_facilities::{
    CheckedForeignByteRegionOperation, CheckedForeignByteRegionType, CheckedTargetCarrier,
    CheckedTargetFacilityRegistry, CheckedTargetOperation, CheckedTargetPointerConstructor,
    ForeignByteRegionKind, ForeignByteRegionOperation, ForeignByteRegionOperationID,
    ForeignByteRegionSourceKind, ForeignByteRegionTypeID, TargetCarrier,
    TargetIntegerLiteralContract, TargetOperation, TargetPointerConstructorID,
};
pub use tuples::{HIRTupleElementProjectionExpression, HIRTupleExpression};
pub use types::{
    ArrayTypeData, BuiltinType, CallableEffects, CallableParameterSignature, EnumTypeData,
    ForeignObjectRepresentation, ForeignObjectTypeClassification, ForeignObjectTypeWitness,
    ForeignTypeID, FunctionTypeData, ParameterPassingMode, StructTypeData, TargetPointerTypeData,
    TrueSubtypeRelation, TrueSubtypeWitness, TupleTypeData, TypeData, TypeIdentityWitness,
    TypeProjectionError, TypeStore, TypeStoreError, UniverseLevel, UniverseLevelOverflow,
};

use argument_matching::{
    match_arguments, ArgumentMatchFailure, ArgumentNotation, DuplicateWrittenLabel,
    MatchableParameter, ParameterProvision, UnexpectedLabelContext, ValidatedWrittenArguments,
    WrittenArgument, WrittenExternalLabel,
};
use assignment_checking::CheckedAssignmentStatementDraft;
use binding_checking::{local_binding_mutability, CheckedBindingStatementDraft};
use control_flow::HIRControlTransferTargetAllocator;
use declarations::DeclarationSyntaxDomain;
use elaboration::{CheckedExpressionDraft, DeferredExpression, PrecheckedExpression};
use implicit_conversions::{ImplicitConversionGraph, ImplicitConversionSearchSession};
use integer_literals::{
    decode_int32_literal_value, decode_signed_integer_literal_value, Int32LiteralDecodeError,
    IntegerLiteralMagnitudeError,
};
use local_scope::{
    ActiveLocalAssignmentResolution, ActiveLocalResolution, ActiveLocalTypeShadow,
    FutureLocalBinding, LocalBindingEnvironment, LocalBindingIdentityAllocator,
    LocalBindingIntroduction,
};
use modules::SemanticModuleLayout;
use operator_metadata::{OperatorCallableSource, OperatorMetadataIndexer};
use overload::{
    DeferredCall, DeferredExplicitGenericArguments, DeferredOverloadSet, PrecheckedCallArguments,
};
use solver::{
    ActiveInferenceRoot, InferenceRootBoundary, InferenceRootClosureReason, SolvedInferenceRoot,
};
use specialization::SourceSpecializationArgument;
use type_presentation::NominalTypePresentation;

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt::{self, Write};

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    AliasDeclarationSyntax, ArrayTypeExpressionSyntax, BindingPatternKindSyntax,
    BindingPatternSyntax, BindingStatementSyntax, BlockSyntax, CallExpressionSyntax,
    CoreFunctionDeclarationSyntax, CoreTypeDeclarationSyntax, DeclarationSyntax,
    EnumBodyElementSyntax, EnumCaseDeclarationSyntax, EnumDeclarationSyntax,
    ExpressionStatementSyntax, ExpressionSyntax, ForeignFunctionDeclarationSyntax,
    FunctionDeclarationSyntax, FunctionRequirementSyntax, FunctionSignatureSyntax,
    FunctionTypeExpressionSyntax, GenericApplicationExpressionSyntax, GenericParameterSyntax,
    IdentifierExpressionSyntax, IfStatementSyntax, ImplementationDeclarationSyntax,
    ImportDeclarationSyntax, InfixOperatorSequenceExpressionSyntax, InterfaceDeclarationSyntax,
    InterfaceRequirementSyntax, KernelDeclarationSyntax, MemberAccessExpressionSyntax,
    ModuleSyntax, ParameterSyntax, ParsedDeclarationScrapReference, ParsedEnumBodyScrapReference,
    ParsedStatementScrapReference, ParsedStructBodyScrapReference, PassingModeSyntax,
    ReturnStatementSyntax, ScrapReferenceStatementSyntax, ScrapReferenceSyntax,
    SomeExpressionSyntax, StatementSequenceSyntax, StatementSyntax, StoredFieldDeclarationSyntax,
    StoredFieldIntroducerSyntax, StructBodyElementSyntax, StructDeclarationSyntax,
    TargetFacilityDeclarationSyntax, WhereClauseSyntax, WhereConstraintSyntax,
};
use lace_target::{resolve_target, Target, TargetDescription};

/// Canonicalizes the source-optional parameter mode at the syntax boundary.
///
/// Value passing is intentionally represented by absence in source syntax but
/// must become explicit semantic identity before signatures are compared,
/// substituted, or lowered. Keeping this conversion in one operation prevents
/// individual declaration kinds from silently treating `inout` as part of the
/// parameter's data type.
fn canonical_parameter_passing_mode(written: Option<&PassingModeSyntax>) -> ParameterPassingMode {
    match written {
        None => ParameterPassingMode::Value,
        Some(PassingModeSyntax::Inout(_)) => ParameterPassingMode::Inout,
    }
}

/// Recognizes the one component-only type term needed by C boundary claims.
///
/// This helper deliberately performs exact CST matching rather than name
/// lookup. Its caller invokes it only after authenticating the compiler-owned
/// Core, C, or POSIX declaration role; every other occurrence of
/// `builtin(Int)` remains an ordinary call expression.
fn is_exact_builtin_lace_int_term(expression: &ExpressionSyntax) -> bool {
    let ExpressionSyntax::Call(call) = expression else {
        return false;
    };
    let ExpressionSyntax::Identifier(callee) = call.callee() else {
        return false;
    };
    let [argument] = call.arguments() else {
        return false;
    };
    let ExpressionSyntax::Identifier(type_name) = argument.expression() else {
        return false;
    };
    callee.name().text() == "builtin"
        && type_name.name().text() == "Int"
        && argument.external_label().is_none()
        && argument.passing_mode().is_none()
}

/// Declaration surface that controls the prototype's direct-`inout` boundary.
///
/// Function types retain the mode as type identity independently. Source
/// callable declarations, however, admit executable `inout` only for ordinary
/// named functions; every other surface receives a focused diagnostic before
/// its signature can become callable evidence.
#[derive(Clone, Copy)]
pub(crate) enum CallableInoutSurface {
    DirectFunction,
    ImplementationMember,
    InterfaceRequirement,
    ForeignFunction,
}

impl CallableInoutSurface {
    fn description(self) -> &'static str {
        match self {
            Self::DirectFunction => "direct function",
            Self::ImplementationMember => "implementation member",
            Self::InterfaceRequirement => "interface requirement",
            Self::ForeignFunction => "foreign function",
        }
    }
}

/// Context shared while one callable signature is checked.
///
/// The syntax and active inference root remain the operation's direct inputs.
/// These fields describe the declaration environment around that syntax:
/// admissible passing modes, lexical type scope, generic binders, a possible
/// contextual receiver type, and any opaque parameter types synthesized by an
/// enclosing generic-signature pass. Grouping them keeps the checking boundary
/// explicit without an error-prone positional argument list.
struct CallableSignatureCheckingContext<'context> {
    inout_surface: CallableInoutSurface,
    signature_scope: ScopeID,
    generic_parameters: &'context [GenericParameterSignature],
    contextual_this_type: Option<CheckedTypeTerm>,
    opaque_parameter_types: &'context [Option<CheckedTypeTerm>],
}

/// Checks one parsed module against the compiler kernel only.
///
/// This focused seam intentionally does not inject the standard Lace prelude;
/// the production driver uses [`check_semantic_program`] so every environment
/// axis remains explicit. This API is retained for semantic tests and tools
/// that need to isolate kernel behavior.
/// `kernel` is the explicit trust boundary: callers must parse it in the same
/// source-identity domain as `module` and deliberately construct
/// [`KernelSyntaxInput`]. Its complete role inventory and closed callable shape
/// are validated before a semantic-program owner exists. Written callable
/// types are then resolved through the freshly bound primitive declarations;
/// any failure in either gate returns only kernel-source diagnostics and
/// `module` is not inspected.
///
/// The current semantic surface supports exact external-label matching for
/// unique functions, ordinary overloads, and inferred or explicit generic
/// applications. Operator notation supplies labeled parameters positionally
/// without treating labels as ranking evidence. Labeled structural function
/// types work in compile-time positions alongside dependent generic signatures
/// and bodies, explicit generic function calls, inference of
/// structurally evidenced generic type arguments, and unannotated transparent
/// aliases whose initializer is a supported type expression. Generic bodies
/// are checked once under rigid parameters and remain
/// wrapped explicitly in HIR. Alias syntax already admits ordinary expressions;
/// broader compile-time evaluation and contextual alias annotations also remain
/// later capabilities. Interfaces and implementation blocks are checked into
/// parametric protocol signatures and exact requirement maps. Module-level
/// generic functions may state conformance requirements through parameter
/// shorthand or a trailing `where` clause; their calls select visible witnesses
/// transactionally and retain the chosen evidence in specialization identity
/// and HIR. Argument-position `some` types use that same generic machinery.
/// Constraints on interface declarations and implementation-owned
/// declarations, result-position `some`, and existential `any` types remain
/// explicit later capabilities. Literate scrap references should be resolved
/// and parsed by a higher layer before this API
/// is asked to check their contents.
/// Provider-scoped infix operator declarations and precedence groups are
/// indexed eagerly across the complete input, while their ordinary function
/// overloads and interface requirements retain exact metadata identities.
///
/// This compatibility family resolves [`Target::Host`] internally and retains
/// that host description in the returned [`CheckedProgram`]. Production and
/// target-sensitive callers must use [`check_semantic_program`] with a
/// [`SemanticProgramInput::new_for_target`] constructed from their request's
/// already resolved target evidence.
///
pub fn check_module(
    kernel: KernelSyntaxInput<'_>,
    module: &ModuleSyntax,
) -> Result<CheckedProgram, SemanticError> {
    let input = ModuleSyntaxInput::new(0, module);

    check_modules_with_scraps(kernel, &[input], &[], &[])
}

/// Checks one parsed module and its declaration- and statement-position scraps.
///
/// `module_code_block_index` and the code-block indexes inside the parsed scrap
/// references are local to one source document. This mirrors the resolver's
/// first-slice scope. Call [`check_module_with_scrap_input`] when the module may
/// also contain enum- or struct-body references.
///
/// `kernel` has the explicit trust and short-circuit contract described by
/// [`check_module`].
///
pub fn check_module_with_scraps(
    kernel: KernelSyntaxInput<'_>,
    module_code_block_index: usize,
    module: &ModuleSyntax,
    declaration_scrap_references: &[ParsedDeclarationScrapReference],
    statement_scrap_references: &[ParsedStatementScrapReference],
) -> Result<CheckedProgram, SemanticError> {
    let input = ModuleSyntaxInput::new(module_code_block_index, module);

    check_modules_with_scraps(
        kernel,
        &[input],
        declaration_scrap_references,
        statement_scrap_references,
    )
}

/// Checks one parsed module with all four literate grammar contexts.
///
/// `module_code_block_index` and every coordinate in `scraps` must be local to
/// the same source document.
///
/// `kernel` has the explicit trust and short-circuit contract described by
/// [`check_module`].
///
pub fn check_module_with_scrap_input(
    kernel: KernelSyntaxInput<'_>,
    module_code_block_index: usize,
    module: &ModuleSyntax,
    scraps: ParsedScrapSyntaxInput<'_>,
) -> Result<CheckedProgram, SemanticError> {
    check_modules_with_scrap_input(
        kernel,
        &[ModuleSyntaxInput::new(module_code_block_index, module)],
        scraps,
    )
}

/// Checks physical chunks of one primary logical module.
///
/// Like [`check_module`], this is a kernel-only compatibility seam. Production
/// compilation uses [`check_semantic_program`]; focused callers that need only
/// a prelude dependency may use [`check_modules_with_prelude_and_scrap_input`].
///
/// Declarations are indexed across all supplied module chunks and declaration
/// scrap definitions before any body is checked. This compatibility seam does
/// not accept enum- or struct-body scraps; use
/// [`check_modules_with_scrap_input`] when those may occur. Same-name functions
/// form structured candidate sets; other
/// same-name groups and canonical same-signature function redeclarations are
/// diagnosed before bodies.
///
/// `kernel` has the explicit trust and short-circuit contract described by
/// [`check_module`].
///
pub fn check_modules_with_scraps(
    kernel: KernelSyntaxInput<'_>,
    modules: &[ModuleSyntaxInput<'_>],
    declaration_scrap_references: &[ParsedDeclarationScrapReference],
    statement_scrap_references: &[ParsedStatementScrapReference],
) -> Result<CheckedProgram, SemanticError> {
    check_modules_with_scrap_input(
        kernel,
        modules,
        ParsedScrapSyntaxInput::new(
            declaration_scrap_references,
            &[],
            statement_scrap_references,
        ),
    )
}

/// Checks physical chunks of one primary logical module with every scrap grammar.
///
/// Grouping the parallel reference inventories in [`ParsedScrapSyntaxInput`]
/// keeps this boundary explicit as new syntax positions acquire specialized
/// grammars. Every reference and module chunk must use code-block indexes local
/// to the same source document.
///
/// `kernel` has the explicit trust and short-circuit contract described by
/// [`check_module`].
///
pub fn check_modules_with_scrap_input(
    kernel: KernelSyntaxInput<'_>,
    modules: &[ModuleSyntaxInput<'_>],
    scraps: ParsedScrapSyntaxInput<'_>,
) -> Result<CheckedProgram, SemanticError> {
    let validated_kernel = kernel::ValidatedKernelSyntax::validate(kernel)?;
    let mut checker =
        SemanticChecker::new_with_components(resolve_target(Target::Host), scraps, false, &[]);
    checker.bootstrap_kernel(validated_kernel)?;
    checker.check_modules(
        None,
        &[],
        &LogicalModuleSyntaxInput::new("<primary>", modules),
        &[],
        &[],
        &[],
    )
}

/// Checks one primary logical module with an explicit parsed Lace prelude.
///
/// The dependency is indexed before primary syntax under the dedicated prelude
/// scope and provenance domain. Its functions are checked through the same
/// semantic queries as primary functions, but its HIR and compiler-known roles
/// are published separately so output remains primary-only. This
/// compatibility seam omits enum- and struct-body scraps; use
/// [`check_modules_with_prelude_and_scrap_input`] when those may occur.
///
/// `kernel` has the explicit trust and short-circuit contract described by
/// [`check_module`].
///
pub fn check_modules_with_prelude_and_scraps(
    kernel: KernelSyntaxInput<'_>,
    prelude: PreludeSyntaxInput<'_>,
    modules: &[ModuleSyntaxInput<'_>],
    declaration_scrap_references: &[ParsedDeclarationScrapReference],
    statement_scrap_references: &[ParsedStatementScrapReference],
) -> Result<CheckedProgram, SemanticError> {
    check_modules_with_prelude_and_scrap_input(
        kernel,
        prelude,
        modules,
        ParsedScrapSyntaxInput::new(
            declaration_scrap_references,
            &[],
            statement_scrap_references,
        ),
    )
}

/// Checks one primary logical module and a prelude with every scrap grammar.
///
/// The prelude remains a separate dependency domain; `scraps` describes only
/// the primary source document represented by the physical chunks in `modules`.
///
/// `kernel` has the explicit trust and short-circuit contract described by
/// [`check_module`]; kernel validation finishes before either the prelude or
/// primary chunks are inspected.
///
pub fn check_modules_with_prelude_and_scrap_input(
    kernel: KernelSyntaxInput<'_>,
    prelude: PreludeSyntaxInput<'_>,
    modules: &[ModuleSyntaxInput<'_>],
    scraps: ParsedScrapSyntaxInput<'_>,
) -> Result<CheckedProgram, SemanticError> {
    let validated_kernel = kernel::ValidatedKernelSyntax::validate(kernel)?;
    let mut checker =
        SemanticChecker::new_with_components(resolve_target(Target::Host), scraps, true, &[]);
    checker.bootstrap_kernel(validated_kernel)?;
    checker.check_modules(
        Some(prelude),
        &[],
        &LogicalModuleSyntaxInput::new("<primary>", modules),
        &[],
        &[],
        &[],
    )
}

/// Checks one structured inventory of semantic program components atomically.
///
/// Environment components are ordinary Lace syntax selected by a trusted
/// driver role; activation alone does not create an import edge. Known catalog
/// and availability policy survive into successful output. Explicit source and
/// primary automatic imports resolve to exact activated module identities before
/// any provider-sensitive subsystem seals. Invalid relationships among these
/// trusted inventories return
/// [`SemanticProgramCheckError::InvalidInput`]; they are integration failures,
/// not malformed Lace source and therefore do not manufacture diagnostics.
pub fn check_semantic_program(
    kernel: KernelSyntaxInput<'_>,
    input: SemanticProgramInput<'_>,
) -> Result<CheckedProgram, SemanticProgramCheckError> {
    input
        .validate()
        .map_err(SemanticProgramCheckError::InvalidInput)?;
    let validated_kernel = kernel::ValidatedKernelSyntax::validate(kernel)
        .map_err(SemanticProgramCheckError::Semantic)?;
    let roles = input
        .environment_modules()
        .iter()
        .map(EnvironmentModuleSyntaxInput::role)
        .collect::<Vec<_>>();
    let mut checker = SemanticChecker::new_with_components(
        input.target_description(),
        input.primary_scraps(),
        input.prelude().is_some(),
        &roles,
    );
    checker
        .bootstrap_kernel(validated_kernel)
        .map_err(SemanticProgramCheckError::Semantic)?;
    checker
        .check_modules(
            input.prelude(),
            input.environment_modules(),
            input.primary(),
            input.known_environment_modules(),
            input.available_environment_modules(),
            input.automatic_environment_imports(),
        )
        .map_err(SemanticProgramCheckError::Semantic)
}

/// One successfully resolved source expression whose meaning is a type.
///
/// Semantic types are canonical and intentionally erase source presentation.
/// This companion fact retains the provenance needed by downstream capability
/// boundaries without coupling those boundaries to every HIR declaration kind
/// that can contain a type expression.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CheckedTypeExpressionOccurrence {
    span: Span,
    checked_type: CheckedTypeTerm,
}

impl CheckedTypeExpressionOccurrence {
    /// Returns the exact source expression that was interpreted as a type.
    pub fn span(self) -> Span {
        self.span
    }

    /// Returns the canonical checked meaning of this source expression.
    pub fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Successful semantic output and the identity tables that give its HIR meaning.
///
/// The current driver creates one checked program for each explicit compile
/// input because those inputs are checked independently today.  That is a
/// pipeline boundary, not a claim that a future Lace module must occupy one
/// file: this owner already accepts multiple module chunks sharing one
/// unordered declaration scope.
///
/// This value is the sole published authority for one semantic check. Every HIR
/// node and every identity-bearing store below was constructed under the same
/// fresh [`SemanticProgramID`]; taking a similarly shaped handle from another
/// checked program does not make it meaningful here. Construction is atomic:
/// semantic recovery may build poisoned checker-local drafts, but a
/// `CheckedProgram` is returned only when checking produced no diagnostics and
/// all required semantic facts are complete.
#[derive(Debug, Eq, PartialEq)]
pub struct CheckedProgram {
    target_description: TargetDescription,
    types: TypeStore,
    checked_type_expressions: Vec<CheckedTypeExpressionOccurrence>,
    /// Canonical nominal naming retained for selected post-check materialization.
    ///
    /// Production semantic checking currently materializes every demanded type
    /// before publication. Keeping the owner beside the type and declaration
    /// stores nevertheless preserves one coherent commit seam for tests and
    /// future incremental semantic queries.
    type_presentation: NominalTypePresentation,
    declarations: DeclarationIndex,
    enums: EnumStore,
    structs: StructStore,
    operator_metadata: OperatorMetadataStore,
    protocols: ProtocolStore,
    semantic_database: SemanticDatabase,
    compile_time_terms: CompileTimeTermStore,
    kernel: CheckedKernel,
    core: CheckedCoreRegistry,
    scalar_boundary_operations: CheckedScalarBoundaryRegistry,
    string_operations: CheckedStringOperationRegistry,
    target_facilities: CheckedTargetFacilityRegistry,
    foreign_functions: ForeignFunctionStore,
    prelude: Option<CheckedPrelude>,
    module_inventory: CheckedModuleInventory,
}

impl CheckedProgram {
    /// Returns the resolved target evidence used by semantic checking.
    ///
    /// Later target-aware phases must consume this value rather than resolve a
    /// second description or infer ABI facts from their private representation.
    ///
    pub fn target_description(&self) -> TargetDescription {
        self.target_description
    }

    /// Returns complete authenticated facility knowledge for activated target modules.
    pub fn target_facilities(&self) -> &CheckedTargetFacilityRegistry {
        &self.target_facilities
    }

    /// Returns the authenticated explicit scalar-boundary operations.
    pub fn scalar_boundary_operations(&self) -> &CheckedScalarBoundaryRegistry {
        &self.scalar_boundary_operations
    }

    /// Returns the exact authenticated observations over `Core.String`.
    pub fn string_operations(&self) -> &CheckedStringOperationRegistry {
        &self.string_operations
    }

    /// Returns every atomically admitted foreign declaration in this program.
    pub fn foreign_functions(&self) -> &ForeignFunctionStore {
        &self.foreign_functions
    }

    /// Returns one same-program checked foreign function.
    pub fn foreign_function(&self, id: ForeignFunctionID) -> Option<&CheckedForeignFunction> {
        self.foreign_functions.get(id)
    }

    /// Iterates admitted foreign symbol contracts in artifact comparison order.
    ///
    /// The current program is one artifact input. Occurrences follow checked
    /// module-inventory order and each HIR module's foreign declaration order;
    /// callers assembling several checked inputs can chain those iterators in
    /// their explicit artifact-input order before calling
    /// [`validate_foreign_symbol_contracts`].
    pub fn foreign_symbol_contract_occurrences(
        &self,
    ) -> impl Iterator<Item = CheckedForeignSymbolContractOccurrence<'_>> {
        foreign_symbol_contracts::ordered_foreign_symbol_contract_occurrences(
            &self.module_inventory,
        )
    }

    /// Returns direct-literal evidence for one exact authenticated target integer.
    ///
    /// The ABI layout always comes from this checked program's retained target
    /// description. Callers cannot combine a carrier identity from this
    /// semantic owner with facts resolved for another target.
    pub fn target_integer_literal_contract(
        &self,
        expected_type: CheckedTypeTerm,
    ) -> Option<TargetIntegerLiteralContract> {
        self.target_facilities
            .integer_literal_contract(expected_type, self.target_description)
    }

    /// Returns the program-owned semantic type inventory and relation kernel.
    pub fn types(&self) -> &TypeStore {
        &self.types
    }

    /// Iterates successful source type-expression resolutions in check order.
    ///
    /// Each occurrence preserves both its checked meaning and the exact source
    /// expression that produced it. Downstream capability gates can therefore
    /// reject an otherwise valid semantic type without reconstructing syntax
    /// ownership from selected HIR declaration categories.
    pub fn checked_type_expressions(
        &self,
    ) -> impl Iterator<Item = CheckedTypeExpressionOccurrence> + '_ {
        self.checked_type_expressions.iter().copied()
    }

    /// Returns the program-owned declaration inventory.
    pub fn declarations(&self) -> &DeclarationIndex {
        &self.declarations
    }

    /// Returns nominal enum definitions and owner-qualified case provenance.
    pub fn enums(&self) -> &EnumStore {
        &self.enums
    }

    /// Returns the checked structural outcomes of evaluating one HIR expression.
    ///
    /// The expression must belong to this exact checked program. Later CFG
    /// lowering uses this semantic fact to distinguish an SSA value from
    /// untargeted noncontinuation; it must not infer inhabitation again from a
    /// lowered runtime representation.
    pub fn expression_control_flow_summary(
        &self,
        expression: &HIRExpression,
    ) -> HIRControlFlowSummary {
        summarize_hir_expression_control_flow(
            &self.types,
            &self.enums,
            &self.structs,
            &self.declarations,
            &self.semantic_database,
            expression,
        )
    }

    /// Reports whether one exact enum case may have a finite value.
    ///
    /// `Some(false)` is a static proof that the complete payload product is
    /// uninhabited. `Some(true)` includes both a concrete finite construction
    /// witness and conservative uncertainty. `None` means the case is foreign,
    /// unknown, or belongs to a generic source template for which a case
    /// identity alone cannot select one application. The complete payload
    /// contract remains compiler-owned; this query never publishes hidden slot
    /// names or source evidence.
    pub fn enum_case_may_be_inhabited(&self, case: EnumCaseID) -> Option<bool> {
        self.enums.case(case).ok()?;
        if self.enum_is_generic_template(case.owner()) {
            return None;
        }
        let enumeration_type = self.enum_signature(case.owner())?.checked_type();
        Some(
            inhabitation::InhabitationAnalysis::new(
                &self.types,
                &self.enums,
                &self.structs,
                &self.semantic_database,
            )
            .enum_case_may_be_inhabited(enumeration_type, case),
        )
    }

    /// Reports whether one source case may occur in an exact enum type.
    ///
    /// The checked type selects a concrete or rigid application while the case
    /// retains its source-owned identity. `Some(false)` proves that at least one
    /// required instantiated payload slot is uninhabited. `Some(true)` includes
    /// conservative uncertainty; `None` means the type or case is foreign,
    /// unknown, or does not describe the same source enum.
    pub fn enum_case_may_be_inhabited_for_type(
        &self,
        enumeration_type: CheckedTypeTerm,
        case: EnumCaseID,
    ) -> Option<bool> {
        self.enums.case(case).ok()?;
        let Some(TypeData::Enum(application)) = self.types.data(enumeration_type.type_id()) else {
            return None;
        };
        if application.enum_id() != case.owner() {
            return None;
        }
        Some(
            inhabitation::InhabitationAnalysis::with_applications(
                &self.types,
                &self.declarations,
                &self.enums,
                &self.structs,
                &self.protocols,
                &self.semantic_database,
                &self.compile_time_terms,
            )
            .enum_case_may_be_inhabited(enumeration_type, case),
        )
    }

    /// Reports whether semantic checking can prove that a type has no values.
    pub fn type_is_statically_uninhabited(&self, checked_type: CheckedTypeTerm) -> bool {
        !inhabitation::InhabitationAnalysis::with_applications(
            &self.types,
            &self.declarations,
            &self.enums,
            &self.structs,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        )
        .type_may_be_inhabited(checked_type)
    }

    /// Projects visible enum cases that may contribute values to coverage.
    ///
    /// The returned sequence includes conservative unknowns. Hidden cases that
    /// may be inhabited collapse to one opaque remainder bit. Proven
    /// uninhabited cases contribute nothing, and neither path publishes hidden
    /// identities, payload shapes, counts, or source locations. Generic source
    /// templates retain every case conservatively because this source-keyed
    /// query cannot select an application.
    pub fn enum_case_use_site_inventory<V: DeclarationVisibility + ?Sized>(
        &self,
        enumeration: EnumID,
        visibility: &V,
    ) -> Result<EnumCaseUseSiteInventory, EnumStoreError> {
        let generic_template = self.enum_is_generic_template(enumeration);
        let inhabitation = inhabitation::InhabitationAnalysis::new(
            &self.types,
            &self.enums,
            &self.structs,
            &self.semantic_database,
        );
        let enumeration_type = self
            .enum_signature(enumeration)
            .map(EnumSignature::checked_type);
        self.enums
            .potentially_inhabited_case_use_site_inventory(enumeration, visibility, |case| {
                generic_template
                    || enumeration_type.is_none_or(|enumeration_type| {
                        inhabitation.enum_case_may_be_inhabited(enumeration_type, case)
                    })
            })
    }

    /// Projects application-specific coverage facts through one visibility boundary.
    ///
    /// The exact enum type selects payload substitutions before the enum store
    /// hides cases. Visible possible cases retain source identities; every
    /// hidden possible case collapses into one opaque remainder bit. `None`
    /// means the checked term does not denote a local enum type, or the enum is
    /// not visible through `visibility`.
    pub fn enum_case_use_site_inventory_for_type<V: DeclarationVisibility + ?Sized>(
        &self,
        enumeration_type: CheckedTypeTerm,
        visibility: &V,
    ) -> Option<EnumCaseUseSiteInventory> {
        let Some(TypeData::Enum(application)) = self.types.data(enumeration_type.type_id()) else {
            return None;
        };
        let inhabitation = inhabitation::InhabitationAnalysis::with_applications(
            &self.types,
            &self.declarations,
            &self.enums,
            &self.structs,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        );
        self.enums
            .potentially_inhabited_case_use_site_inventory(
                application.enum_id(),
                visibility,
                |case| inhabitation.enum_case_may_be_inhabited(enumeration_type, case),
            )
            .ok()
    }

    /// Returns an enum's exact checked declaration, type, and payload contract.
    ///
    /// This operation observes an already completed semantic fact and never
    /// triggers checking. `None` means the identity is foreign, unknown, or did
    /// not produce a healthy signature in this program.
    pub fn enum_signature(&self, enumeration: EnumID) -> Option<&EnumSignature> {
        let record = self
            .semantic_database
            .record(SemanticQuery::EnumSignature(enumeration))?;
        let SemanticFact::EnumSignature(signature) = record.fact() else {
            unreachable!("an enum-signature query stores its matching fact")
        };

        (!signature.contains_error()).then_some(signature)
    }

    /// Identifies a source enum whose checked signature is one rigid template.
    ///
    /// Source case identities alone do not identify a closed application.
    /// Queries keyed only by [`EnumID`] or [`EnumCaseID`] must therefore remain
    /// conservative; callers that possess an exact [`CheckedTypeTerm`] can use
    /// the application-indexed queries above instead.
    fn enum_is_generic_template(&self, enumeration: EnumID) -> bool {
        enum_source_is_generic_template(&self.declarations, &self.semantic_database, enumeration)
    }

    /// Returns nominal struct definitions and their owner-qualified fields.
    ///
    pub fn structs(&self) -> &StructStore {
        &self.structs
    }

    /// Returns the completed field and memberwise-constructor contract.
    ///
    /// This operation observes an already completed semantic fact and never
    /// triggers checking. `None` means the identity is foreign, unknown, or
    /// did not produce a healthy signature in this program.
    ///
    pub fn struct_signature(&self, structure: StructID) -> Option<&StructSignature> {
        let record = self
            .semantic_database
            .record(SemanticQuery::StructSignature(structure))?;
        let SemanticFact::StructSignature(signature) = record.fact() else {
            unreachable!("a struct-signature query stores its matching fact")
        };

        (!signature.contains_error()).then_some(signature)
    }

    /// Returns this struct's current runtime-readiness classification.
    ///
    /// Valid Lace data outside the prototype's executable closure is retained
    /// as [`StructRuntimeReadiness::Unsupported`], not reclassified as invalid
    /// source. Generic source templates are
    /// [`StructRuntimeReadiness::DeferredGeneric`] until a later planner
    /// selects reachable closed applications. `None` means no complete closure
    /// fact or matching local identity exists.
    ///
    pub fn struct_runtime_readiness(&self, structure: StructID) -> Option<&StructRuntimeReadiness> {
        let record = self
            .semantic_database
            .record(SemanticQuery::StructRuntimeClosure)?;
        let SemanticFact::StructRuntimeClosure(closure) = record.fact() else {
            unreachable!("a struct-runtime-closure query stores its matching fact")
        };

        closure.readiness(structure).ok()
    }

    /// Returns membership in the initially specified copyable-type closure.
    ///
    /// Being outside this closure does not assert that a type can never become
    /// copyable; it leaves ownership behavior to later language facilities.
    /// Generic templates similarly defer application-specific membership.
    /// `None` means no complete closure fact or matching local identity exists.
    ///
    pub fn struct_copyable_closure_membership(
        &self,
        structure: StructID,
    ) -> Option<&StructCopyableClosureMembership> {
        let record = self
            .semantic_database
            .record(SemanticQuery::StructCopyableClosure)?;
        let SemanticFact::StructCopyableClosure(closure) = record.fact() else {
            unreachable!("a struct-copyable-closure query stores its matching fact")
        };

        closure.membership(structure).ok()
    }

    /// Returns validated operator declarations and precedence meaning.
    pub fn operator_metadata(&self) -> &OperatorMetadataStore {
        &self.operator_metadata
    }

    /// Returns program-owned protocol constructors, propositions, and witnesses.
    pub fn protocols(&self) -> &ProtocolStore {
        &self.protocols
    }

    /// Returns one interface's checked parametric callable contract.
    ///
    /// This operation observes an already completed semantic fact and never
    /// triggers checking. `None` means the constructor is foreign, unknown, or
    /// did not produce a healthy signature. Whole-program representation
    /// boundaries use this view for interface requirements that do not appear
    /// in executable HIR until a conformance is selected.
    pub fn protocol_signature(
        &self,
        constructor: ProtocolConstructorID,
    ) -> Option<&ProtocolSignature> {
        let record = self
            .semantic_database
            .record(SemanticQuery::ProtocolSignature(constructor))?;
        let SemanticFact::ProtocolSignature(signature) = record.fact() else {
            unreachable!("a protocol-signature query stores its matching fact")
        };

        (!signature.contains_error()).then_some(signature)
    }

    /// Returns the memoized semantic facts that justify this program's HIR.
    pub fn semantic_database(&self) -> &SemanticDatabase {
        &self.semantic_database
    }

    /// Creates a read-only evaluator for this program's compile-time terms.
    ///
    /// Successful semantic checking transfers its compound-term DAG into the
    /// checked program alongside every HIR handle that may refer to it. This
    /// operation therefore resolves program-produced compound terms without an
    /// external owner and still keeps normalization separate from [`TypeStore`].
    pub fn compile_time_normalizer(&self) -> CompileTimeNormalizer<'_> {
        self.compile_time_normalizer_with_terms(&self.compile_time_terms)
    }

    /// Creates a read-only evaluator using an explicitly supplied term store.
    ///
    /// This seam supports semantic-kernel tests and tools that construct their
    /// own compound terms against an otherwise checked program. Only compound
    /// handles allocated by `terms` resolve through the returned normalizer;
    /// passing a handle owned by this program or another store instead produces
    /// the normalizer's structured foreign-store error. Type, declaration,
    /// protocol, and semantic-fact identities must still belong to this checked
    /// program.
    pub fn compile_time_normalizer_with_terms<'program>(
        &'program self,
        terms: &'program CompileTimeTermStore,
    ) -> CompileTimeNormalizer<'program> {
        CompileTimeNormalizer::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            terms,
        )
    }

    /// Returns a parametrically checked function body by inner content identity.
    ///
    /// Generic functions return the one body checked under their rigid
    /// parameters; this operation never specializes or rechecks it. Module,
    /// prelude, and implementation-member functions use the same lookup, so
    /// clients need not infer definition ownership from module presentation.
    /// `None` means that the content belongs to another program, is unknown, is
    /// not an inner function definition, or has no completed healthy body fact.
    pub fn function_definition(&self, content: DeclContentID) -> Option<&HIRFunction> {
        let record = self
            .semantic_database
            .record(SemanticQuery::CheckedFunction(content))?;
        let SemanticFact::CheckedFunction(function) = record.fact() else {
            unreachable!("a checked-function query stores its matching fact")
        };

        function.as_ref()
    }

    /// Iterates every completed healthy function body in declaration-content order.
    ///
    /// Module presentation intentionally excludes implementation members, but
    /// downstream whole-program readiness checks must still inspect them.
    /// Sorting program-owned content IDs makes that inventory deterministic
    /// without exposing semantic-query map order or asking clients to rebuild
    /// declaration ownership.
    pub fn function_definitions(&self) -> impl Iterator<Item = (DeclContentID, &HIRFunction)> {
        let mut contents = self.semantic_database.checked_function_contents();
        contents.sort_by_key(|content| content.index());
        contents.into_iter().filter_map(|content| {
            self.function_definition(content)
                .map(|function| (content, function))
        })
    }

    /// Returns the completed dependent signature for an exact generic reference.
    ///
    /// The declaration reference includes its enclosing substitution environment;
    /// callers must preserve that complete identity for nested specializations.
    /// This operation observes only facts already completed during semantic
    /// checking and never creates a new demand. `None` means that the reference
    /// belongs to another program, is unknown, does not denote generic content,
    /// or has no completed signature fact under that exact environment.
    pub fn generic_signature(&self, declaration: DeclRef) -> Option<&GenericSignature> {
        let record = self
            .semantic_database
            .record(SemanticQuery::GenericSignature(declaration))?;
        let SemanticFact::GenericSignature(signature) = record.fact() else {
            unreachable!("a generic-signature query stores its matching fact")
        };

        Some(signature)
    }

    /// Returns the unordered root scope of the primary logical module.
    pub fn module_scope(&self) -> ScopeID {
        self.primary_module().declaration_scope()
    }

    /// Returns the atomically validated compiler-kernel dependency.
    pub fn kernel(&self) -> &CheckedKernel {
        &self.kernel
    }

    /// Returns authenticated structural vocabulary from activated Core source.
    pub fn core(&self) -> &CheckedCoreRegistry {
        &self.core
    }

    /// Returns the atomically checked prelude dependency, when one was supplied.
    ///
    /// Production driver compilation always supplies this dependency. `None`
    /// is reserved for the kernel-only semantic APIs used by focused compiler
    /// tests; it never represents a partially validated prelude.
    pub fn prelude(&self) -> Option<&CheckedPrelude> {
        self.prelude.as_ref()
    }

    /// Returns the complete logical module inventory for this semantic program.
    pub fn module_inventory(&self) -> &CheckedModuleInventory {
        &self.module_inventory
    }

    /// Constructs provider visibility for one lexical scope in this program.
    ///
    /// The returned context couples the requested scope to the closure owned by
    /// that scope's exact [`ModuleID`]. `None` means that the scope belongs to
    /// another program, is unknown, or belongs to the kernel rather than an
    /// ordinary provider module.
    pub fn provider_visibility_context(
        &self,
        lexical_scope: ScopeID,
    ) -> Option<ProviderVisibilityContext> {
        self.module_inventory
            .provider_closures()
            .visibility_context(&self.declarations, lexical_scope)
    }

    /// Resolves one owner-qualified logical module identity.
    pub fn module(&self, module: ModuleID) -> Option<&CheckedModule> {
        self.module_inventory.module(module)
    }

    /// Returns the authenticated compiler-kernel module record.
    pub fn kernel_module(&self) -> &CheckedModule {
        self.module(self.module_inventory.kernel_id())
            .expect("the module inventory retains its kernel role")
    }

    /// Returns the checked prelude module record, when one was supplied.
    pub fn prelude_module(&self) -> Option<&CheckedModule> {
        self.module_inventory
            .prelude_id()
            .and_then(|module| self.module(module))
    }

    /// Returns one selected environment module by its exact typed role.
    pub fn environment_module(&self, role: EnvironmentModuleRole) -> Option<&CheckedModule> {
        self.module_inventory
            .environment_id(role)
            .and_then(|module| self.module(module))
    }

    /// Returns the primary source module used for output and root discovery.
    pub fn primary_module(&self) -> &CheckedModule {
        self.module(self.module_inventory.primary_id())
            .expect("the module inventory retains its primary role")
    }

    /// Returns primary HIR as the output and executable-root presentation.
    ///
    /// Physical chunks aggregate into this one logical module. Dependency HIR
    /// remains available through [`Self::prelude_module`] and
    /// [`Self::environment_module`] without becoming user output or executable
    /// root presentation.
    pub fn primary_hir_module(&self) -> &HIRModule {
        self.primary_module()
            .hir()
            .expect("the primary module always retains checked HIR")
    }
}

/// Formats the primary HIR presentation of one checked program.
///
/// Prelude and environment dependency HIR remain available through the module
/// inventory but are intentionally excluded from user-facing output. The dump
/// is intended for tests and early compiler debugging, not as a stable
/// interchange format.
pub fn dump_hir_program(program: &CheckedProgram) -> String {
    dump_hir_module(program, program.primary_hir_module())
}

/// Formats one checked module's HIR presentation for diagnostics and tests.
///
/// Unlike [`dump_hir_program`], this helper can inspect prelude or environment
/// dependency HIR selected through the checked program's module inventory. The
/// module identity must belong to that same program so its type and declaration
/// handles cannot be interpreted through an unrelated semantic store.
pub fn dump_hir_module(program: &CheckedProgram, module: &HIRModule) -> String {
    assert!(
        program.module(module.module()).is_some(),
        "an HIR module can only be dumped through its owning checked program",
    );
    let mut dumper = HIRTreeDumper::new(
        program.types(),
        program.declarations(),
        program.enums(),
        program.structs(),
    );

    dumper.dump_module(module);

    dumper.finish()
}

/// Parsed literate references grouped by the grammar of their use site.
///
/// Resolution determines which definition chunks a reference expands, while
/// syntax parsing must still interpret those chunks under the declaration,
/// enum-body, struct-body, or statement grammar selected by the reference
/// position. This borrowed aggregate prevents those distinct inventories from
/// being paired by convention at the semantic boundary.
///
#[derive(Clone, Copy, Debug)]
pub struct ParsedScrapSyntaxInput<'syntax> {
    declaration_references: &'syntax [ParsedDeclarationScrapReference],
    enum_body_references: &'syntax [ParsedEnumBodyScrapReference],
    struct_body_references: &'syntax [ParsedStructBodyScrapReference],
    statement_references: &'syntax [ParsedStatementScrapReference],
}

impl<'syntax> ParsedScrapSyntaxInput<'syntax> {
    /// Creates an input with no literate scrap references.
    pub const fn empty() -> Self {
        Self::new(&[], &[], &[])
    }

    /// Groups parsed references from one document-local resolution scope.
    ///
    pub const fn new(
        declaration_references: &'syntax [ParsedDeclarationScrapReference],
        struct_body_references: &'syntax [ParsedStructBodyScrapReference],
        statement_references: &'syntax [ParsedStatementScrapReference],
    ) -> Self {
        Self {
            declaration_references,
            enum_body_references: &[],
            struct_body_references,
            statement_references,
        }
    }

    /// Adds references whose definitions use enum-body case grammar.
    pub const fn with_enum_body_references(
        mut self,
        enum_body_references: &'syntax [ParsedEnumBodyScrapReference],
    ) -> Self {
        self.enum_body_references = enum_body_references;
        self
    }

    /// Returns references whose definitions use module declaration grammar.
    ///
    pub fn declaration_references(self) -> &'syntax [ParsedDeclarationScrapReference] {
        self.declaration_references
    }

    /// Finds the parsed definition set for one exact declaration reference.
    ///
    /// A token index is only local to its code block, while equal indexes may
    /// also occur in distinct source files. Matching the document-local block,
    /// token index, and source identity preserves the same occurrence rule for
    /// syntax-demand discovery and semantic expansion.
    pub fn declaration_reference(
        self,
        code_block_index: usize,
        reference: &ScrapReferenceSyntax,
    ) -> Option<&'syntax ParsedDeclarationScrapReference> {
        self.declaration_references.iter().find(|parsed| {
            parsed.reference_code_block_index() == code_block_index
                && parsed.reference().token().token_index() == reference.token().token_index()
                && parsed.reference().token().span().source_id()
                    == reference.token().span().source_id()
        })
    }

    /// Returns references whose definitions use struct-body grammar.
    ///
    pub fn struct_body_references(self) -> &'syntax [ParsedStructBodyScrapReference] {
        self.struct_body_references
    }

    /// Returns references whose definitions use enum-body case grammar.
    pub fn enum_body_references(self) -> &'syntax [ParsedEnumBodyScrapReference] {
        self.enum_body_references
    }

    /// Finds the parsed definition set for one exact enum-body reference.
    pub fn enum_body_reference(
        self,
        code_block_index: usize,
        reference: &ScrapReferenceSyntax,
    ) -> Option<&'syntax ParsedEnumBodyScrapReference> {
        self.enum_body_references.iter().find(|parsed| {
            parsed.reference_code_block_index() == code_block_index
                && parsed.reference().token().token_index() == reference.token().token_index()
                && parsed.reference().token().span().source_id()
                    == reference.token().span().source_id()
        })
    }

    /// Returns references whose definitions use statement grammar.
    ///
    pub fn statement_references(self) -> &'syntax [ParsedStatementScrapReference] {
        self.statement_references
    }
}

/// Checked presentation membership for one logical module.
///
/// Nominal enums, nominal structs, authenticated target carriers, target
/// constructors, compiler operations, foreign declarations, and executable
/// declarations remain separate semantic kinds. This module therefore retains
/// seven stable, kind-local inventories without inventing a cross-kind source
/// order. Nominal membership records the module selected by indexing across all
/// of its physical chunks, including literate declaration syntax defined in a
/// separate scrap block.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRModule {
    module: ModuleID,
    nominal_enums: Vec<EnumID>,
    nominal_structs: Vec<StructID>,
    target_carriers: Vec<DeclRef>,
    target_pointer_constructors: Vec<TargetPointerConstructorID>,
    compiler_operations: Vec<HIRCompilerOperationDeclaration>,
    foreign_functions: Vec<HIRForeignFunction>,
    declarations: Vec<HIRDeclaration>,
}

impl HIRModule {
    /// Returns the logical module whose declarations this HIR presents.
    pub fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns checked nominal enums owned by this module in kind-local order.
    ///
    /// Enums remain semantic definitions rather than executable HIR
    /// declarations. Keeping their presentation membership beside executable
    /// declarations preserves the exact module selected during indexing,
    /// including when literate scrap syntax lives in another source block. The
    /// two lists deliberately do not claim a fabricated cross-kind source
    /// order.
    ///
    pub fn nominal_enums(&self) -> &[EnumID] {
        &self.nominal_enums
    }

    /// Returns checked nominal structs owned by this module in kind-local order.
    ///
    /// Structs share the nominal-definition presentation boundary described by
    /// [`Self::nominal_enums`], while their fields and signatures remain in the
    /// program-owned struct and semantic-fact stores.
    pub fn nominal_structs(&self) -> &[StructID] {
        &self.nominal_structs
    }

    /// Returns authenticated carrier declarations in kind-local source order.
    ///
    /// Carriers are semantic type definitions rather than executable HIR, so
    /// they remain separate from [`Self::declarations`] just as nominal structs
    /// do. Every reference retains its exact module and syntax provenance in
    /// the program-owned declaration index.
    pub fn target_carriers(&self) -> &[DeclRef] {
        &self.target_carriers
    }

    /// Returns authenticated target-pointer constructors in kind-local order.
    ///
    /// Constructors are semantic metadata rather than executable generic HIR.
    /// Each ID resolves through the target-facility registry to exact source,
    /// binder, module, and declaration evidence.
    pub fn target_pointer_constructors(&self) -> &[TargetPointerConstructorID] {
        &self.target_pointer_constructors
    }

    /// Returns authenticated compiler operations in kind-local source order.
    ///
    /// Operations participate in ordinary callable selection but retain their
    /// own declaration inventory so backend staging never confuses them with
    /// source functions, kernel intrinsics, or foreign symbols.
    pub fn compiler_operations(&self) -> &[HIRCompilerOperationDeclaration] {
        &self.compiler_operations
    }

    /// Returns checked foreign functions in kind-local source discovery order.
    ///
    /// These declarations participate in ordinary lookup and calls but remain
    /// metadata inventory rather than executable Lace definitions. Executable
    /// call occurrences are rejected at the current native-lowering capability
    /// boundary.
    pub fn foreign_functions(&self) -> &[HIRForeignFunction] {
        &self.foreign_functions
    }

    /// Returns checked declarations in source order.
    pub fn declarations(&self) -> &[HIRDeclaration] {
        &self.declarations
    }
}

/// HIR presentation of one authenticated compiler-provided callable operation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRCompilerOperationDeclaration {
    operation: CompilerOperationID,
    declaration_span: Span,
    name_span: Span,
    signature_span: Span,
    signature: CallableSignature,
    scalar_outcome: Option<ScalarBoundaryOutcomeEvidence>,
}

impl HIRCompilerOperationDeclaration {
    fn from_checked(operation: &CheckedTargetOperation) -> Self {
        Self {
            operation: operation.id(),
            declaration_span: operation.declaration_span(),
            name_span: operation.name_span(),
            signature_span: operation.signature_span(),
            signature: operation.signature().clone(),
            scalar_outcome: None,
        }
    }

    /// Reuses the bodyless callable HIR record for one scalar boundary.
    ///
    /// The nested semantic identity remains a
    /// [`CompilerOperation::ScalarBoundary`] case, so representation sharing
    /// cannot erase which logical integer crossing lowering must perform.
    fn from_scalar_boundary(operation: &CheckedScalarBoundaryOperation) -> Self {
        Self {
            operation: operation.id().compiler_operation(),
            declaration_span: operation.declaration_span(),
            name_span: operation.name_span(),
            signature_span: operation.signature_span(),
            signature: operation.signature().clone(),
            scalar_outcome: operation.outcome(),
        }
    }

    /// Reuses bodyless callable HIR while retaining exact String semantics.
    fn from_string_operation(operation: &CheckedStringOperation) -> Self {
        Self {
            operation: operation.id().compiler_operation(),
            declaration_span: operation.declaration_span(),
            name_span: operation.name_span(),
            signature_span: operation.signature_span(),
            signature: operation.signature().clone(),
            scalar_outcome: None,
        }
    }

    /// Returns the exact compiler-operation identity represented by this HIR node.
    pub fn operation(&self) -> CompilerOperationID {
        self.operation
    }

    /// Returns the complete source declaration extent.
    pub fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the exact source span of the declared name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source extent of the operation's callable signature.
    pub fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns the canonical signature consumed by ordinary call checking.
    pub fn signature(&self) -> &CallableSignature {
        &self.signature
    }

    /// Returns exact nominal outcome identities for a checked scalar boundary.
    ///
    /// The total `Core.int32` operation and non-scalar compiler operations
    /// return `None`. Checked scalar conversions carry the case and payload
    /// identities captured during Core authentication so no later phase needs
    /// to rediscover constructor names.
    pub fn scalar_outcome(&self) -> Option<ScalarBoundaryOutcomeEvidence> {
        self.scalar_outcome
    }
}

/// One checked executable declaration preserved in HIR.
///
/// Generic structure remains explicit rather than becoming optional metadata
/// on a concrete declaration. This lets later specialization transform a
/// wrapper deliberately without losing the distinction between `Foo` and the
/// declaration content that it produces when applied.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRDeclaration {
    /// A directly callable, nongeneric function declaration.
    Function(HIRFunction),
    /// A generic binder wrapping another declaration.
    Generic(HIRGenericDeclaration),
}

impl HIRDeclaration {
    /// Returns the source span covered by this declaration.
    pub fn span(&self) -> Span {
        match self {
            Self::Function(function) => function.span(),
            Self::Generic(generic) => generic.span(),
        }
    }
}

/// HIR for one generic declaration wrapper.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRGenericDeclaration {
    declaration: DeclRef,
    span: Span,
    name: String,
    name_span: Span,
    parameters: Vec<HIRGenericParameter>,
    requirements: Vec<GenericConformanceRequirement>,
    inner_declaration: Box<HIRDeclaration>,
}

impl HIRGenericDeclaration {
    /// Returns the outer generic content represented by this wrapper.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the source span covered by the complete generic declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source name bound by the generic declaration.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source span covered by the declaration name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns rigid generic parameters in telescope order.
    pub fn parameters(&self) -> &[HIRGenericParameter] {
        &self.parameters
    }

    /// Returns conformance propositions in implicit-evidence order.
    pub fn requirements(&self) -> &[GenericConformanceRequirement] {
        &self.requirements
    }

    /// Returns the concrete declaration wrapped by this generic layer.
    pub fn inner_declaration(&self) -> &HIRDeclaration {
        &self.inner_declaration
    }
}

/// HIR for one typed compile-time parameter of a generic declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRGenericParameter {
    binding: DeclBindingID,
    declaration: DeclRef,
    presentation: HIRGenericParameterPresentation,
    term: CompileTimeTerm,
    declared_type: CheckedTypeTerm,
    type_term: Option<CheckedTypeTerm>,
}

/// Source-facing presentation of one generic HIR binder.
///
/// Synthesized opaque parameters have semantic identity and a diagnostic
/// anchor, but no source identifier. Keeping that distinction explicit avoids
/// manufacturing a name that later diagnostics might ask a programmer to use.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRGenericParameterPresentation {
    /// A generic parameter written in an angle-bracket telescope.
    Written {
        /// Source span of the complete parameter declaration.
        span: Span,
        /// Source spelling of the parameter name.
        name: String,
        /// Source span of the parameter name.
        name_span: Span,
    },
    /// A hidden binder introduced by one runtime parameter's `some` type.
    OpaqueFunctionParameter {
        /// Source span of the complete `some InterfaceExpression` annotation.
        span: Span,
        /// Position of the runtime parameter whose type introduced the binder.
        parameter_ordinal: usize,
    },
}

impl HIRGenericParameter {
    /// Returns the stable logical binding introduced by this parameter.
    pub fn binding(&self) -> DeclBindingID {
        self.binding
    }

    /// Returns the parameter content under its enclosing substitutions.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns whether source wrote this binder or a `some` parameter synthesized it.
    pub fn presentation(&self) -> &HIRGenericParameterPresentation {
        &self.presentation
    }

    /// Returns the source span covered by the complete parameter.
    pub fn span(&self) -> Span {
        match self.presentation {
            HIRGenericParameterPresentation::Written { span, .. }
            | HIRGenericParameterPresentation::OpaqueFunctionParameter { span, .. } => span,
        }
    }

    /// Returns the written source name, or `None` for a hidden binder.
    pub fn written_name(&self) -> Option<&str> {
        match &self.presentation {
            HIRGenericParameterPresentation::Written { name, .. } => Some(name),
            HIRGenericParameterPresentation::OpaqueFunctionParameter { .. } => None,
        }
    }

    /// Returns the written name span, or `None` for a hidden binder.
    pub fn written_name_span(&self) -> Option<Span> {
        match self.presentation {
            HIRGenericParameterPresentation::Written { name_span, .. } => Some(name_span),
            HIRGenericParameterPresentation::OpaqueFunctionParameter { .. } => None,
        }
    }

    /// Returns the runtime-parameter position that introduced a hidden binder.
    pub fn opaque_parameter_ordinal(&self) -> Option<usize> {
        match self.presentation {
            HIRGenericParameterPresentation::Written { .. } => None,
            HIRGenericParameterPresentation::OpaqueFunctionParameter {
                parameter_ordinal, ..
            } => Some(parameter_ordinal),
        }
    }

    /// Returns the rigid compile-time term denoted by the parameter.
    pub fn term(&self) -> CompileTimeTerm {
        self.term
    }

    /// Returns the checked type declared for the parameter.
    pub fn declared_type(&self) -> CheckedTypeTerm {
        self.declared_type
    }

    /// Returns the symbolic type denoted by a type-valued parameter.
    pub fn type_term(&self) -> Option<CheckedTypeTerm> {
        self.type_term
    }
}

/// HIR for a function declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRFunction {
    declaration: DeclRef,
    span: Span,
    name: String,
    name_span: Span,
    parameters: Vec<HIRParameter>,
    effects: CallableEffects,
    return_type: CheckedTypeTerm,
    body: Box<HIRBlock>,
    exit_target: HIRControlTransferTargetID,
    completion: HIRFunctionCompletion,
}

impl HIRFunction {
    /// Returns the function content under its enclosing substitutions.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the indexed function-content identity defined by this HIR node.
    ///
    /// Prefer [`Self::declaration`] when specialization context matters.
    pub fn declaration_content(&self) -> DeclContentID {
        self.declaration.content()
    }

    /// Returns the source span covered by this function declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the declared function name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source span covered by the function name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns checked source parameters in declaration order.
    ///
    pub fn parameters(&self) -> &[HIRParameter] {
        &self.parameters
    }

    /// Returns the invocation effects declared by this function.
    pub fn effects(&self) -> CallableEffects {
        self.effects
    }

    /// Returns the checked function result type.
    pub fn return_type(&self) -> CheckedTypeTerm {
        self.return_type
    }

    /// Returns the checked function body.
    pub fn body(&self) -> &HIRBlock {
        &self.body
    }

    /// Returns the semantic destination of every return from this function.
    pub fn exit_target(&self) -> HIRControlTransferTargetID {
        self.exit_target
    }

    /// Returns how evaluation completes after the source body statements.
    pub fn completion(&self) -> &HIRFunctionCompletion {
        &self.completion
    }
}

/// Semantic completion of a checked function after its source statements.
///
/// The source block stays source-exact: implicit function completion is a
/// separate fact rather than a fabricated entry in [`HIRBlock::statements`].
/// Lowering may therefore translate the selected variant without rediscovering
/// whether the closing brace is reachable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRFunctionCompletion {
    /// No path from the body reaches the closing brace.
    ClosingBraceUnreachable,
    /// A reachable brace supplies the canonical Unit value and returns it.
    ImplicitUnitReturn(Box<HIRImplicitFunctionCompletion>),
}

/// The implicit Unit return supplied by a reachable function closing brace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRImplicitFunctionCompletion {
    span: Span,
    expression: HIRExpression,
    target: HIRControlTransferTargetID,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRImplicitFunctionCompletion {
    /// Returns the exact closing-brace span that supplied this completion.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the direct canonical Unit value supplied at the brace.
    pub fn expression(&self) -> &HIRExpression {
        &self.expression
    }

    /// Returns the surrounding function exit selected by this return.
    pub fn target(&self) -> HIRControlTransferTargetID {
        self.target
    }

    /// Returns the structural flow caused by implicit completion.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// The source-facing external label retained for one checked HIR parameter.
///
/// Labels remain declaration and call-selection information. Retaining their
/// spelling and source span here supports diagnostics and HIR inspection while
/// keeping them out of body bindings and positional lowering.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRExternalParameterLabel {
    spelling: String,
    span: Span,
}

impl HIRExternalParameterLabel {
    /// Returns the identifier-shaped label spelling.
    ///
    pub fn spelling(&self) -> &str {
        &self.spelling
    }

    /// Returns the source span covered by the label token.
    ///
    pub fn span(&self) -> Span {
        self.span
    }
}

/// HIR for one checked function parameter.
///
/// The external label belongs to the callable contract, while the internal
/// name introduces the binding used by the body. The passing mode determines
/// whether that binding is an ordinary value or caller-owned storage. Keeping
/// all three concepts explicit prevents declaration identity from depending on
/// a local name and prevents later phases from reconstructing storage meaning
/// from syntax.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRParameter {
    declaration: DeclRef,
    span: Span,
    external_label: Option<HIRExternalParameterLabel>,
    internal_name: String,
    internal_name_span: Span,
    passing_mode: ParameterPassingMode,
    checked_type: CheckedTypeTerm,
}

impl HIRParameter {
    /// Returns the stable parameter declaration under enclosing substitutions.
    ///
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the source span covered by this parameter.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the external label required at a direct call, when present.
    ///
    pub fn external_label(&self) -> Option<&HIRExternalParameterLabel> {
        self.external_label.as_ref()
    }

    /// Returns the internal name introduced into the function body.
    ///
    pub fn internal_name(&self) -> &str {
        &self.internal_name
    }

    /// Returns the source span covered by the internal parameter name.
    ///
    pub fn internal_name_span(&self) -> Span {
        self.internal_name_span
    }

    /// Returns the canonical transfer contract selected by this declaration.
    ///
    pub fn passing_mode(&self) -> ParameterPassingMode {
        self.passing_mode
    }

    /// Returns the checked parameter type.
    ///
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// HIR for a statement block.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRBlock {
    span: Span,
    statements: Vec<HIRStatement>,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRBlock {
    /// Returns the source span covered by this block.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns source-written checked statements in source order.
    ///
    /// An implicit Unit return belongs to [`HIRFunction::completion`] and is
    /// deliberately absent from this slice.
    pub fn statements(&self) -> &[HIRStatement] {
        &self.statements
    }

    /// Returns the structural outcomes of the source statement sequence.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// HIR for a checked statement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRStatement {
    /// An ordinary expression admitted in statement position without result context.
    Expression(HIRExpressionStatement),
    /// An irrefutable binding pattern applied after checking its initializer.
    Binding(HIRBindingStatement),
    /// A checked write to an existing writable place.
    Assignment(HIRAssignmentStatement),
    /// An ordered statement-position conditional chain with structurally joined flow.
    Conditional(HIRConditionalStatement),
    /// An exhaustive source-order-independent choice over one nominal enum value.
    Match(HIRMatchStatement),
    /// A condition-controlled loop with one stable semantic transfer target.
    While(HIRWhileStatement),
    /// A return statement checked against the surrounding function result type.
    Return(HIRReturnStatement),
    /// A statement-position scrap reference with checked definition bodies.
    ScrapReference(HIRStatementScrapReference),
}

impl HIRStatement {
    /// Returns the source span covered by this statement.
    pub fn span(&self) -> Span {
        match self {
            HIRStatement::Expression(statement) => statement.span(),
            HIRStatement::Binding(statement) => statement.span(),
            HIRStatement::Assignment(statement) => statement.span(),
            HIRStatement::Conditional(statement) => statement.span(),
            HIRStatement::Match(statement) => statement.span(),
            HIRStatement::While(statement) => statement.span(),
            HIRStatement::Return(statement) => statement.span(),
            HIRStatement::ScrapReference(statement) => statement.span(),
        }
    }

    /// Returns the structural outcomes of evaluating this statement.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        match self {
            HIRStatement::Expression(statement) => statement.control_flow_summary(),
            HIRStatement::Binding(statement) => statement.control_flow_summary(),
            HIRStatement::Assignment(statement) => statement.control_flow_summary(),
            HIRStatement::Conditional(statement) => statement.control_flow_summary(),
            HIRStatement::Match(statement) => statement.control_flow_summary(),
            HIRStatement::While(statement) => statement.control_flow_summary(),
            HIRStatement::Return(statement) => statement.control_flow_summary(),
            HIRStatement::ScrapReference(statement) => statement.control_flow_summary(),
        }
    }

    /// Reports recovery HIR that must not enter a successful semantic fact.
    fn contains_error(&self) -> bool {
        match self {
            Self::Expression(statement) => statement.expression.contains_error(),
            Self::Binding(statement) => statement.initializer().contains_error(),
            Self::Assignment(statement) => statement.value().contains_error(),
            Self::Conditional(statement) => {
                statement.arms.iter().any(|arm| {
                    arm.condition.contains_error()
                        || arm.body.statements.iter().any(HIRStatement::contains_error)
                }) || statement
                    .else_block
                    .as_ref()
                    .is_some_and(|block| block.statements.iter().any(HIRStatement::contains_error))
            }
            Self::Match(statement) => {
                statement.scrutinee().contains_error()
                    || statement.arms().iter().any(|arm| {
                        arm.body()
                            .statements()
                            .iter()
                            .any(HIRStatement::contains_error)
                    })
            }
            Self::While(statement) => {
                statement.condition.contains_error()
                    || statement
                        .body
                        .statements
                        .iter()
                        .any(HIRStatement::contains_error)
            }
            Self::Return(statement) => statement.expression.contains_error(),
            Self::ScrapReference(statement) => statement
                .definition_bodies
                .iter()
                .flat_map(|body| &body.statements)
                .any(HIRStatement::contains_error),
        }
    }
}

/// HIR for one condition-controlled `while` statement.
///
/// The condition retains its explicit conversion to canonical `Bool`, while
/// the body remains a structured nested block. `target` names the loop itself,
/// rather than either of its eventual CFG blocks, so future `break` and
/// `continue` transfers can resolve source meaning before lowering chooses an
/// exit or header destination.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRWhileStatement {
    span: Span,
    target: HIRControlTransferTargetID,
    condition: HIRExpression,
    body: HIRBlock,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRWhileStatement {
    /// Returns the complete source extent from `while` through the body.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the stable function-owned identity of this loop construct.
    pub fn target(&self) -> HIRControlTransferTargetID {
        self.target
    }

    /// Returns the condition after explicit conversion to canonical `Bool`.
    pub fn condition(&self) -> &HIRExpression {
        &self.condition
    }

    /// Returns the nested block repeated while the condition succeeds.
    pub fn body(&self) -> &HIRBlock {
        &self.body
    }

    /// Returns the conservative structural outcomes of evaluating the loop.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// HIR for one statement-position `if` / `else if` / `else` chain.
///
/// Condition-bearing clauses remain a flat, source-ordered list rather than
/// becoming synthetic nested conditionals. This shape preserves the source
/// evaluation order directly: each condition is considered only along the
/// false path left by every preceding arm. A final unconditional `else` is a
/// distinct optional block because it has neither a condition nor conversion
/// evidence of its own.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRConditionalStatement {
    span: Span,
    arms: Vec<HIRConditionalArm>,
    else_block: Option<HIRBlock>,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRConditionalStatement {
    /// Returns the complete source extent of the conditional chain.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the leading `if` arm followed by written `else if` arms.
    pub fn arms(&self) -> &[HIRConditionalArm] {
        &self.arms
    }

    /// Returns the final unconditional `else` block, when one was written.
    pub fn else_block(&self) -> Option<&HIRBlock> {
        self.else_block.as_ref()
    }

    /// Returns all structural outcomes of evaluating this conditional chain.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// One condition-bearing arm of a checked statement conditional.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRConditionalArm {
    span: Span,
    condition: HIRExpression,
    body: HIRBlock,
}

impl HIRConditionalArm {
    /// Returns the source extent from this arm's introducer through its block.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the condition after explicit coercion to canonical `Bool`.
    pub fn condition(&self) -> &HIRExpression {
        &self.condition
    }

    /// Returns the checked block executed along this condition's true path.
    pub fn body(&self) -> &HIRBlock {
        &self.body
    }
}

/// HIR for an ordinary expression used as a statement.
///
/// Semantic checking completes the expression without a destination type and
/// admits it only when the source meaning either continues with `Unit` or does
/// not continue normally. The flow contract admits non-continuing expressions
/// even though no statically uninhabited source type is currently expressible.
/// This representation remains distinct from
/// [`HIRBindingPattern::Wildcard`], which records an explicit request to
/// discard a synthesized value of any type.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRExpressionStatement {
    span: Span,
    expression: HIRExpression,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRExpressionStatement {
    /// Returns the source span covered by this expression statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the fully checked expression evaluated by this statement.
    pub fn expression(&self) -> &HIRExpression {
        &self.expression
    }

    /// Returns the structural outcomes of evaluating the expression.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// HIR for a checked `return` statement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRReturnStatement {
    span: Span,
    expression: HIRExpression,
    target: HIRControlTransferTargetID,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRReturnStatement {
    /// Returns the source span covered by this return statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the checked expression being returned.
    pub fn expression(&self) -> &HIRExpression {
        &self.expression
    }

    /// Returns the surrounding function exit selected by this return.
    pub fn target(&self) -> HIRControlTransferTargetID {
        self.target
    }

    /// Returns the structural outcomes of evaluating and returning the value.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// HIR for a statement-position literate scrap reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStatementScrapReference {
    span: Span,
    raw_name: String,
    definition_bodies: Vec<HIRBlock>,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRStatementScrapReference {
    /// Returns the source span covered by the scrap reference site.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact scrap name text from the reference site.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns checked statement bodies matched to this reference.
    pub fn definition_bodies(&self) -> &[HIRBlock] {
        &self.definition_bodies
    }

    /// Returns the sequential outcomes of the referenced definition bodies.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// HIR for a checked expression.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRExpression {
    /// A poisoned expression produced after a recoverable semantic error.
    Error(HIRErrorExpression),
    /// An already-checked operand adapted using explicit convertibility evidence.
    Coercion(Box<HIRCoercionExpression>),
    /// Lace's unique no-information value.
    Unit(HIRUnitExpression),
    /// One of Lace's two canonical Boolean values.
    BooleanLiteral(HIRBooleanLiteralExpression),
    /// An integer literal after a concrete type has been selected.
    IntegerLiteral(HIRIntegerLiteralExpression),
    /// A decoded, length-bearing immutable `Core.String` literal value.
    StringLiteral(HIRStringLiteralExpression),
    /// A runtime or compile-time parameter selected by declaration identity.
    ParameterReference(HIRParameterReferenceExpression),
    /// A value loaded explicitly from a typed storage place.
    PlaceRead(Box<HIRPlaceReadExpression>),
    /// A field value selected from a value-producing nominal aggregate base.
    StoredFieldProjection(Box<HIRStoredFieldProjectionExpression>),
    /// One element selected by ordinal from a structural tuple value.
    TupleElementProjection(Box<HIRTupleElementProjectionExpression>),
    /// A direct call whose selected declaration is preserved by identity.
    Call(Box<HIRCallExpression>),
    /// A nominal product value initialized through its synthetic constructor.
    StructConstruction(Box<HIRStructConstructionExpression>),
    /// A nominal sum value selected by case with ordered payload initializers.
    EnumCaseConstruction(HIREnumCaseConstructionExpression),
    /// A structural product value whose children remain in evaluation order.
    Tuple(Box<HIRTupleExpression>),
    /// A fixed-array value whose initializers remain in evaluation order.
    Array(Box<HIRArrayExpression>),
    /// A fixed-array value formed by one evaluation followed by value copies.
    RepeatedArray(Box<HIRRepeatedArrayExpression>),
    /// An Array count projection that retains evaluation of its base.
    ArrayCount(Box<HIRArrayCountExpression>),
    /// A bounds-checked fixed-Array value selection with retained provenance.
    ArrayIndex(Box<HIRArrayIndexExpression>),
    /// The exact canonical UTF-8 code-unit count of a String value.
    StringCodeUnitCount(Box<HIRStringCodeUnitCountExpression>),
    /// One checked canonical UTF-8 code unit of a String value.
    StringCodeUnit(Box<HIRStringCodeUnitExpression>),
    /// An exhaustive source-order-independent value choice over one nominal enum.
    Match(Box<HIRMatchExpression>),
}

impl HIRExpression {
    /// Returns the source span covered by this expression.
    pub fn span(&self) -> Span {
        match self {
            HIRExpression::Error(expression) => expression.span(),
            HIRExpression::Coercion(expression) => expression.span(),
            HIRExpression::Unit(expression) => expression.span(),
            HIRExpression::BooleanLiteral(expression) => expression.span(),
            HIRExpression::IntegerLiteral(expression) => expression.span(),
            HIRExpression::StringLiteral(expression) => expression.span(),
            HIRExpression::ParameterReference(expression) => expression.span(),
            HIRExpression::PlaceRead(expression) => expression.span(),
            HIRExpression::StoredFieldProjection(expression) => expression.span(),
            HIRExpression::TupleElementProjection(expression) => expression.span(),
            HIRExpression::Call(expression) => expression.span(),
            HIRExpression::StructConstruction(expression) => expression.span(),
            HIRExpression::EnumCaseConstruction(expression) => expression.span(),
            HIRExpression::Tuple(expression) => expression.span(),
            HIRExpression::Array(expression) => expression.span(),
            HIRExpression::RepeatedArray(expression) => expression.span(),
            HIRExpression::ArrayCount(expression) => expression.span(),
            HIRExpression::ArrayIndex(expression) => expression.span(),
            HIRExpression::StringCodeUnitCount(expression) => expression.span(),
            HIRExpression::StringCodeUnit(expression) => expression.span(),
            HIRExpression::Match(expression) => expression.span(),
        }
    }

    /// Returns the semantic type of this expression.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        match self {
            HIRExpression::Error(expression) => expression.checked_type(),
            HIRExpression::Coercion(expression) => expression.checked_type(),
            HIRExpression::Unit(expression) => expression.checked_type(),
            HIRExpression::BooleanLiteral(expression) => expression.checked_type(),
            HIRExpression::IntegerLiteral(expression) => expression.checked_type(),
            HIRExpression::StringLiteral(expression) => expression.checked_type(),
            HIRExpression::ParameterReference(expression) => expression.checked_type(),
            HIRExpression::PlaceRead(expression) => expression.checked_type(),
            HIRExpression::StoredFieldProjection(expression) => expression.checked_type(),
            HIRExpression::TupleElementProjection(expression) => expression.checked_type(),
            HIRExpression::Call(expression) => expression.checked_type(),
            HIRExpression::StructConstruction(expression) => expression.checked_type(),
            HIRExpression::EnumCaseConstruction(expression) => expression.checked_type(),
            HIRExpression::Tuple(expression) => expression.checked_type(),
            HIRExpression::Array(expression) => expression.checked_type(),
            HIRExpression::RepeatedArray(expression) => expression.checked_type(),
            HIRExpression::ArrayCount(expression) => expression.checked_type(),
            HIRExpression::ArrayIndex(expression) => expression.checked_type(),
            HIRExpression::StringCodeUnitCount(expression) => expression.checked_type(),
            HIRExpression::StringCodeUnit(expression) => expression.checked_type(),
            HIRExpression::Match(expression) => expression.checked_type(),
        }
    }

    /// Reports whether this tree contains semantic error recovery.
    fn contains_error(&self) -> bool {
        if self.checked_type().contains_error() {
            return true;
        }

        match self {
            Self::Error(_) => true,
            Self::Coercion(expression) => expression.operand.contains_error(),
            Self::StoredFieldProjection(expression) => expression.base().contains_error(),
            Self::TupleElementProjection(expression) => expression.base().contains_error(),
            Self::Call(expression) => expression
                .arguments
                .iter()
                .any(HIRCallArgument::contains_error),
            Self::StructConstruction(expression) => expression
                .initializers
                .iter()
                .any(|initializer| initializer.value.contains_error()),
            Self::EnumCaseConstruction(expression) => expression
                .initializers()
                .iter()
                .any(|initializer| initializer.value().contains_error()),
            Self::Tuple(expression) => expression.elements().iter().any(Self::contains_error),
            Self::Array(expression) => expression.elements().iter().any(Self::contains_error),
            Self::RepeatedArray(expression) => expression.element().contains_error(),
            Self::ArrayCount(expression) => expression.base().contains_error(),
            Self::ArrayIndex(expression) => {
                expression.base().contains_error() || expression.index().contains_error()
            }
            Self::StringCodeUnitCount(expression) => expression.operand().contains_error(),
            Self::StringCodeUnit(expression) => {
                expression.operand().contains_error() || expression.index().contains_error()
            }
            Self::Match(expression) => {
                expression.scrutinee().contains_error()
                    || expression
                        .arms()
                        .iter()
                        .any(|arm| arm.expression().contains_error())
            }
            Self::Unit(_)
            | Self::BooleanLiteral(_)
            | Self::IntegerLiteral(_)
            | Self::StringLiteral(_)
            | Self::ParameterReference(_) => false,
            Self::PlaceRead(expression) => expression
                .place()
                .projections()
                .iter()
                .filter_map(HIRPlaceProjection::as_array_element)
                .any(|selection| selection.index().contains_error()),
        }
    }

    /// Collects every storage-place access performed while evaluating this tree.
    ///
    /// Direct-call argument checking uses this structural walk only for the
    /// narrow synchronous exclusivity interval: once an earlier `inout`
    /// argument has prepared a place, a later argument may
    /// access only a place proven spatially disjoint from it. General borrow
    /// liveness remains a later analysis rather than being inferred from this
    /// call-local inventory.
    fn collect_accessed_places(&self, accesses: &mut Vec<HIRPlaceAccess>) {
        match self {
            Self::Error(_)
            | Self::Unit(_)
            | Self::BooleanLiteral(_)
            | Self::IntegerLiteral(_)
            | Self::StringLiteral(_)
            | Self::ParameterReference(_) => {}
            Self::Coercion(expression) => expression.operand().collect_accessed_places(accesses),
            Self::PlaceRead(expression) => {
                expression.place().collect_preparation_accesses(accesses);
                accesses.push(HIRPlaceAccess::new(expression.place().clone()));
            }
            Self::StoredFieldProjection(expression) => {
                expression.base().collect_accessed_places(accesses)
            }
            Self::TupleElementProjection(expression) => {
                expression.base().collect_accessed_places(accesses)
            }
            Self::Call(expression) => {
                for argument in expression.arguments() {
                    match argument {
                        HIRCallArgument::Value(expression) => {
                            expression.collect_accessed_places(accesses)
                        }
                        HIRCallArgument::Inout(argument) => {
                            argument.place().collect_preparation_accesses(accesses);
                            accesses.push(HIRPlaceAccess::new(argument.place().clone()));
                        }
                        HIRCallArgument::ForeignByteRegion(argument) => {
                            match argument.source() {
                                HIRForeignByteRegionSource::ReadOnlyArray(source)
                                | HIRForeignByteRegionSource::ReadOnlyString(source) => {
                                    source.collect_accessed_places(accesses)
                                }
                                HIRForeignByteRegionSource::MutableArray(source) => {
                                    source.place().collect_preparation_accesses(accesses);
                                    accesses.push(HIRPlaceAccess::new(source.place().clone()));
                                }
                            }
                            argument.start().collect_accessed_places(accesses);
                            argument.count().collect_accessed_places(accesses);
                        }
                    }
                }
            }
            Self::StructConstruction(expression) => {
                for initializer in expression.initializers() {
                    initializer.value().collect_accessed_places(accesses);
                }
            }
            Self::EnumCaseConstruction(expression) => {
                for initializer in expression.initializers() {
                    initializer.value().collect_accessed_places(accesses);
                }
            }
            Self::Tuple(expression) => {
                for element in expression.elements() {
                    element.collect_accessed_places(accesses);
                }
            }
            Self::Array(expression) => {
                for element in expression.elements() {
                    element.collect_accessed_places(accesses);
                }
            }
            Self::RepeatedArray(expression) => {
                expression.element().collect_accessed_places(accesses);
            }
            Self::ArrayCount(expression) => match expression.base() {
                HIRArrayCountBase::Value(base) => base.collect_accessed_places(accesses),
                HIRArrayCountBase::Place(place) => place.collect_preparation_accesses(accesses),
            },
            Self::ArrayIndex(expression) => {
                expression.base().collect_accessed_places(accesses);
                expression.index().collect_accessed_places(accesses);
            }
            Self::StringCodeUnitCount(expression) => {
                expression.operand().collect_accessed_places(accesses);
            }
            Self::StringCodeUnit(expression) => {
                expression.operand().collect_accessed_places(accesses);
                expression.index().collect_accessed_places(accesses);
            }
            Self::Match(expression) => {
                expression.scrutinee().collect_accessed_places(accesses);
                for arm in expression.arms() {
                    arm.expression().collect_accessed_places(accesses);
                }
            }
        }
    }
}

/// Peels only representation-free identity wrappers for local static proofs.
///
/// String bounds checking must not evaluate, fold, or otherwise reinterpret
/// arbitrary expressions. Contextual identity coercions are nevertheless
/// transparent evidence around the exact same value, so retaining them as a
/// barrier would make source-equivalent literal calls receive different
/// diagnostics.
fn transparent_value_expression(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        if !matches!(coercion.witness(), TypeConvertibilityWitness::Identity(_)) {
            break;
        }
        expression = coercion.operand();
    }
    expression
}

fn transparent_integer_literal_value(expression: &HIRExpression) -> Option<i128> {
    let HIRExpression::IntegerLiteral(literal) = transparent_value_expression(expression) else {
        return None;
    };
    Some(literal.value())
}

fn transparent_string_literal(expression: &HIRExpression) -> Option<&HIRStringLiteralExpression> {
    let HIRExpression::StringLiteral(literal) = transparent_value_expression(expression) else {
        return None;
    };
    Some(literal)
}

/// One complete place access nested in expression or place preparation.
///
/// The place supplies overlap evidence; the copied terminal span supplies the
/// occurrence that should own any call-local exclusivity diagnostic.
struct HIRPlaceAccess {
    span: Span,
    place: HIRPlace,
}

impl HIRPlaceAccess {
    fn new(place: HIRPlace) -> Self {
        Self {
            span: place.span(),
            place,
        }
    }
}

impl HIRPlace {
    /// Collects accesses performed to prepare this designation.
    ///
    /// Root and field/tuple designation performs no storage access. Every Array
    /// edge, however, evaluates its owned index expression before the next edge
    /// or terminal read/borrow. Walking the flattened path therefore recovers
    /// the exact left-to-right preparation sequence without reopening syntax.
    fn collect_preparation_accesses(&self, accesses: &mut Vec<HIRPlaceAccess>) {
        for projection in self.projections() {
            if let Some(array) = projection.as_array_element() {
                array.index().collect_accessed_places(accesses);
            }
        }
    }
}

/// Replays the checked expression-flow algebra from immutable semantic facts.
///
/// Semantic checking and later CFG lowering share this one implementation so a
/// lowerable statically uninhabited enum result cannot regain a continuation
/// merely because the two stages walk different representation code. The
/// result boundary intentionally excludes generic enum applications and
/// uninhabited product types until executable LIR can carry those broader
/// proofs.
fn summarize_hir_expression_control_flow(
    types: &TypeStore,
    enums: &EnumStore,
    structs: &StructStore,
    declarations: &DeclarationIndex,
    semantic_database: &SemanticDatabase,
    expression: &HIRExpression,
) -> HIRControlFlowSummary {
    let result_flow = |type_| {
        summarize_hir_expression_result_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            type_,
        )
    };
    match expression {
        HIRExpression::Error(_) => HIRControlFlowSummary::normal(),
        HIRExpression::Coercion(expression) => summarize_hir_expression_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            expression.operand(),
        )
        .then(&result_flow(expression.checked_type())),
        HIRExpression::Call(expression) => {
            let call_result_flow = if hir_call_is_authenticated_trap(declarations, expression) {
                HIRControlFlowSummary::untargeted_noncontinuation()
            } else {
                result_flow(expression.checked_type())
            };
            expression
                .arguments()
                .iter()
                .fold(HIRControlFlowSummary::normal(), |summary, argument| {
                    let argument_flow = match argument {
                        HIRCallArgument::Value(argument) => summarize_hir_expression_control_flow(
                            types,
                            enums,
                            structs,
                            declarations,
                            semantic_database,
                            argument,
                        ),
                        HIRCallArgument::Inout(argument) => {
                            summarize_hir_place_preparation_control_flow(
                                types,
                                enums,
                                structs,
                                declarations,
                                semantic_database,
                                argument.place(),
                            )
                        }
                        HIRCallArgument::ForeignByteRegion(argument) => {
                            let source = match argument.source() {
                                HIRForeignByteRegionSource::ReadOnlyArray(source)
                                | HIRForeignByteRegionSource::ReadOnlyString(source) => {
                                    summarize_hir_expression_control_flow(
                                        types,
                                        enums,
                                        structs,
                                        declarations,
                                        semantic_database,
                                        source,
                                    )
                                }
                                HIRForeignByteRegionSource::MutableArray(source) => {
                                    summarize_hir_place_preparation_control_flow(
                                        types,
                                        enums,
                                        structs,
                                        declarations,
                                        semantic_database,
                                        source.place(),
                                    )
                                }
                            };
                            source
                                .then(&summarize_hir_expression_control_flow(
                                    types,
                                    enums,
                                    structs,
                                    declarations,
                                    semantic_database,
                                    argument.start(),
                                ))
                                .then(&summarize_hir_expression_control_flow(
                                    types,
                                    enums,
                                    structs,
                                    declarations,
                                    semantic_database,
                                    argument.count(),
                                ))
                        }
                    };
                    summary.then(&argument_flow)
                })
                .then(&call_result_flow)
        }
        HIRExpression::StoredFieldProjection(expression) => summarize_hir_expression_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            expression.base(),
        )
        .then(&result_flow(expression.checked_type())),
        HIRExpression::TupleElementProjection(expression) => summarize_hir_expression_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            expression.base(),
        )
        .then(&result_flow(expression.checked_type())),
        HIRExpression::StructConstruction(expression) => expression
            .initializers()
            .iter()
            .fold(HIRControlFlowSummary::normal(), |summary, initializer| {
                summary.then(&summarize_hir_expression_control_flow(
                    types,
                    enums,
                    structs,
                    declarations,
                    semantic_database,
                    initializer.value(),
                ))
            })
            .then(&result_flow(expression.checked_type())),
        HIRExpression::EnumCaseConstruction(expression) => expression
            .initializers()
            .iter()
            .fold(HIRControlFlowSummary::normal(), |summary, initializer| {
                summary.then(&summarize_hir_expression_control_flow(
                    types,
                    enums,
                    structs,
                    declarations,
                    semantic_database,
                    initializer.value(),
                ))
            })
            .then(&result_flow(expression.checked_type())),
        HIRExpression::Tuple(expression) => expression
            .elements()
            .iter()
            .fold(HIRControlFlowSummary::normal(), |summary, element| {
                summary.then(&summarize_hir_expression_control_flow(
                    types,
                    enums,
                    structs,
                    declarations,
                    semantic_database,
                    element,
                ))
            })
            .then(&result_flow(expression.checked_type())),
        HIRExpression::Array(expression) => expression
            .elements()
            .iter()
            .fold(HIRControlFlowSummary::normal(), |summary, element| {
                summary.then(&summarize_hir_expression_control_flow(
                    types,
                    enums,
                    structs,
                    declarations,
                    semantic_database,
                    element,
                ))
            })
            .then(&result_flow(expression.checked_type())),
        HIRExpression::RepeatedArray(expression) => summarize_hir_expression_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            expression.element(),
        )
        .then(&result_flow(expression.checked_type())),
        HIRExpression::ArrayCount(expression) => {
            let base_flow = match expression.base() {
                HIRArrayCountBase::Value(base) => summarize_hir_expression_control_flow(
                    types,
                    enums,
                    structs,
                    declarations,
                    semantic_database,
                    base,
                ),
                HIRArrayCountBase::Place(place) => summarize_hir_place_preparation_control_flow(
                    types,
                    enums,
                    structs,
                    declarations,
                    semantic_database,
                    place,
                ),
            };
            base_flow.then(&result_flow(expression.checked_type()))
        }
        HIRExpression::ArrayIndex(expression) => {
            let base_flow = summarize_hir_expression_control_flow(
                types,
                enums,
                structs,
                declarations,
                semantic_database,
                expression.base(),
            );
            base_flow
                .then(&summarize_hir_expression_control_flow(
                    types,
                    enums,
                    structs,
                    declarations,
                    semantic_database,
                    expression.index(),
                ))
                .then(&result_flow(expression.checked_type()))
        }
        HIRExpression::StringCodeUnitCount(expression) => summarize_hir_expression_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            expression.operand(),
        )
        .then(&result_flow(expression.checked_type())),
        HIRExpression::StringCodeUnit(expression) => summarize_hir_expression_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            expression.operand(),
        )
        .then(&summarize_hir_expression_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            expression.index(),
        ))
        .then(&result_flow(expression.checked_type())),
        HIRExpression::Match(expression) => {
            let arm_flows = expression
                .arms()
                .iter()
                .map(|arm| {
                    summarize_hir_expression_control_flow(
                        types,
                        enums,
                        structs,
                        declarations,
                        semantic_database,
                        arm.expression(),
                    )
                })
                .collect::<Vec<_>>();
            let scrutinee_flow = summarize_hir_expression_control_flow(
                types,
                enums,
                structs,
                declarations,
                semantic_database,
                expression.scrutinee(),
            );
            let match_flow = if arm_flows.is_empty() {
                assert!(
                    expression.decision().exact_decisions().is_empty()
                        && expression.decision().fallback_arm().is_none(),
                    "an empty exhaustive match retains no selected source arm",
                );
                scrutinee_flow.then_impossible_choice()
            } else {
                scrutinee_flow.then_alternatives(&arm_flows)
            };
            match_flow.then(&result_flow(expression.checked_type()))
        }
        HIRExpression::PlaceRead(expression) => summarize_hir_place_preparation_control_flow(
            types,
            enums,
            structs,
            declarations,
            semantic_database,
            expression.place(),
        )
        .then(&result_flow(expression.checked_type())),
        HIRExpression::Unit(_)
        | HIRExpression::BooleanLiteral(_)
        | HIRExpression::IntegerLiteral(_)
        | HIRExpression::StringLiteral(_)
        | HIRExpression::ParameterReference(_) => result_flow(expression.checked_type()),
    }
}

/// Recognizes the one kernel-authenticated abrupt-termination expression.
///
/// Source spelling is deliberately absent from this decision. A user function
/// named `__lace_trap` has ordinary function content and therefore continues
/// according to its own result type. Keeping this query beside the shared HIR
/// flow algebra makes semantic checking and generic CFG lowering consume the
/// same identity-owned noncontinuation fact.
fn hir_call_is_authenticated_trap(
    declarations: &DeclarationIndex,
    call: &HIRCallExpression,
) -> bool {
    matches!(
        declarations
            .content(call.callee().content())
            .map(DeclContent::kind),
        Some(DeclContentKind::KernelIntrinsic(intrinsic))
            if intrinsic.intrinsic() == KernelIntrinsic::Trap
    )
}

/// Replays the source-order expression flow required to designate one place.
///
/// Only fixed-Array edges evaluate expressions. The flattened projection path
/// makes their root-to-leaf order explicit, so all other edges contribute the
/// identity flow and no later phase needs source syntax to recover sequencing.
fn summarize_hir_place_preparation_control_flow(
    types: &TypeStore,
    enums: &EnumStore,
    structs: &StructStore,
    declarations: &DeclarationIndex,
    semantic_database: &SemanticDatabase,
    place: &HIRPlace,
) -> HIRControlFlowSummary {
    place
        .projections()
        .iter()
        .filter_map(HIRPlaceProjection::as_array_element)
        .fold(HIRControlFlowSummary::normal(), |summary, selection| {
            summary.then(&summarize_hir_expression_control_flow(
                types,
                enums,
                structs,
                declarations,
                semantic_database,
                selection.index(),
            ))
        })
}

fn summarize_hir_expression_result_control_flow(
    types: &TypeStore,
    enums: &EnumStore,
    structs: &StructStore,
    declarations: &DeclarationIndex,
    semantic_database: &SemanticDatabase,
    source_type: CheckedTypeTerm,
) -> HIRControlFlowSummary {
    if checked_type_has_lowerable_uninhabited_evidence(
        types,
        enums,
        structs,
        declarations,
        semantic_database,
        source_type,
    ) {
        HIRControlFlowSummary::untargeted_noncontinuation()
    } else {
        HIRControlFlowSummary::normal()
    }
}

/// Recognizes the uninhabited proof carried by today's executable LIR.
///
/// Semantic inhabitation is broader: products containing an impossible field
/// also have no values. Generic LIR's evidence-bearing `unreachable`, however,
/// currently authenticates a nominal enum source. Keeping this boundary
/// explicit prevents semantic precision from silently producing an invalid
/// downstream graph. Direct non-generic enum results have source-authenticated
/// evidence here. Generic enum applications instead stay conservative because
/// source-owned case identities cannot select application-indexed evidence.
/// Match planning carries the exact application and may therefore prove more
/// than this deliberately narrower lowering-facing predicate.
fn checked_type_has_lowerable_uninhabited_evidence(
    types: &TypeStore,
    enums: &EnumStore,
    structs: &StructStore,
    declarations: &DeclarationIndex,
    semantic_database: &SemanticDatabase,
    source_type: CheckedTypeTerm,
) -> bool {
    let Some(TypeData::Enum(enumeration)) = types.data(source_type.type_id()) else {
        return false;
    };
    if enum_source_is_generic_template(declarations, semantic_database, enumeration.enum_id()) {
        return false;
    }
    !inhabitation::InhabitationAnalysis::new(types, enums, structs, semantic_database)
        .type_may_be_inhabited(source_type)
}

/// Recognizes a source enum whose checked declaration is one generic template.
///
/// Case and payload identities are source-owned, so an [`EnumID`] cannot name
/// one particular application. Source-keyed consumers use this guard when they
/// do not possess the exact [`CheckedTypeTerm`] required to select
/// application-indexed evidence.
fn enum_source_is_generic_template(
    declarations: &DeclarationIndex,
    semantic_database: &SemanticDatabase,
    enumeration: EnumID,
) -> bool {
    let Some(record) = semantic_database.record(SemanticQuery::EnumSignature(enumeration)) else {
        return false;
    };
    let SemanticFact::EnumSignature(signature) = record.fact() else {
        unreachable!("an enum-signature query stores its matching fact")
    };
    if signature.contains_error() {
        return false;
    }
    declarations
        .content(signature.declaration().content())
        .and_then(DeclContent::outer_content)
        .and_then(|outer| declarations.content(outer))
        .is_some_and(|outer| matches!(outer.kind(), DeclContentKind::Generic(_)))
}

/// HIR for the unique value of Lace's `Unit` type.
///
/// The span covers either a written zero-element tuple or the source construct
/// that supplied the value implicitly, such as a bare `return` token. The
/// checked type is always the producing program's canonical semantic `Unit`
/// identity; aliases do not survive as distinct runtime types.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRUnitExpression {
    span: Span,
    checked_type: CheckedTypeTerm,
}

impl HIRUnitExpression {
    /// Returns the source extent that supplied this Unit value.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the canonical semantic `Unit` type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// HIR for one of Lace's two Boolean literal values.
///
/// The source spelling determines only the retained truth value and span. The
/// semantic checker assigns the producing program's canonical `Bool` type
/// before contextual conversion, so aliases and expected types cannot create a
/// second literal representation or change the literal's source type.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRBooleanLiteralExpression {
    span: Span,
    value: bool,
    checked_type: CheckedTypeTerm,
}

impl HIRBooleanLiteralExpression {
    /// Returns the exact source extent of the literal word.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the truth value selected by the source spelling.
    pub fn value(&self) -> bool {
        self.value
    }

    /// Returns the canonical semantic `Bool` type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// HIR for applying proven type convertibility to an already-checked operand.
///
/// The witness is the sole record of the source and destination types. The
/// wrapper records the source extent of the coercion expression and derives its
/// result type from the witness. Implicit coercions use the operand's extent;
/// an explicit type ascription instead retains the complete `operand as Type`
/// extent for diagnostics in later phases.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRCoercionExpression {
    span: Span,
    operand: HIRExpression,
    witness: TypeConvertibilityWitness,
}

impl HIRCoercionExpression {
    /// Constructs coercion HIR after checking its internal type agreement.
    ///
    /// Semantic checking is the only producer. A disagreement is therefore a
    /// compiler invariant violation rather than invalid user source.
    fn new(operand: HIRExpression, witness: TypeConvertibilityWitness) -> Self {
        let span = operand.span();
        Self::new_with_span(span, operand, witness)
    }

    /// Constructs coercion HIR with an explicit source extent.
    ///
    /// This path belongs to syntax that denotes the coercion itself, currently
    /// type ascription. Ordinary contextual coercions continue to use
    /// [`Self::new`] so their extent remains exactly the operand's extent.
    fn new_with_span(
        span: Span,
        operand: HIRExpression,
        witness: TypeConvertibilityWitness,
    ) -> Self {
        Self::assert_span_covers_operand(span, operand.span());
        assert_eq!(
            operand.checked_type(),
            witness.source_type(),
            "coercion witness source type must match the checked operand type"
        );

        Self {
            span,
            operand,
            witness,
        }
    }

    /// Replaces the implicit operand extent with syntax that names a coercion.
    fn with_explicit_span(mut self, span: Span) -> Self {
        Self::assert_span_covers_operand(span, self.operand.span());
        self.span = span;
        self
    }

    fn assert_span_covers_operand(span: Span, operand_span: Span) {
        assert_eq!(
            span.source_id(),
            operand_span.source_id(),
            "a coercion and its operand must belong to the same source"
        );
        assert!(
            span.start() <= operand_span.start() && span.end() >= operand_span.end(),
            "a coercion source extent must cover its operand"
        );
    }

    /// Returns the already-checked expression to which the witness applies.
    pub fn operand(&self) -> &HIRExpression {
        &self.operand
    }

    /// Returns the evidence selected for this coercion.
    pub fn witness(&self) -> &TypeConvertibilityWitness {
        &self.witness
    }

    /// Returns the source span covered by this coercion expression.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the destination type proven by the witness.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.witness.destination_type()
    }
}

/// HIR for an expression whose source already produced a semantic diagnostic.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRErrorExpression {
    span: Span,
    checked_type: CheckedTypeTerm,
}

impl HIRErrorExpression {
    fn new(span: Span, checked_type: CheckedTypeTerm) -> Self {
        Self { span, checked_type }
    }

    /// Returns the source span covered by the poisoned expression.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the recovery type assigned to the poisoned expression.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// HIR for a checked integer literal.
///
/// Semantic checking retains the source spelling for diagnostics and dumps,
/// while `value` is the decoded signed mathematical value consumed by lowering.
/// An `Int32` value is proven against its language bound; ordinary Lace `Int`
/// is proven against the independently audited language data layout; and an
/// authenticated foreign target integer is proven against its ABI layout.
/// Keeping the canonical checked type beside the value prevents later phases
/// from reparsing text or rediscovering which boundary applied.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRIntegerLiteralExpression {
    span: Span,
    text: String,
    value: i128,
    checked_type: CheckedTypeTerm,
}

/// HIR for a use of one function or generic parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRParameterReferenceExpression {
    span: Span,
    declaration: DeclRef,
    name: String,
    checked_type: CheckedTypeTerm,
}

impl HIRParameterReferenceExpression {
    /// Returns the source span covered by this reference.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the selected parameter declaration.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the source spelling retained for dumps and diagnostics.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the checked type of this parameter use.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Source notation retained for one checked direct call.
///
/// Named and operator calls select the same ordinary callable representation,
/// but an operator occurrence additionally carries the exact metadata identity
/// that fixed its meaning before overload resolution. Keeping those alternatives
/// sum-typed prevents a symbolic spelling from impersonating operator meaning
/// and gives source-facing tools one coherent diagnostic anchor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRCallSite {
    /// An ordinary direct call whose callee was written as a name.
    Named {
        /// Reader-facing source spelling of the selected name.
        spelling: String,
        /// Exact source extent of the written callee name.
        callee_span: Span,
    },
    /// An infix occurrence associated through one exact operator declaration.
    InfixOperator {
        /// Stable metadata identity selected before overload resolution.
        declaration: OperatorDeclarationID,
        /// Reader-facing symbolic spelling retained for diagnostics and dumps.
        spelling: String,
        /// Exact source extent of this operator occurrence.
        operator_span: Span,
    },
}

/// Source authorization retained for one checked call.
///
/// Authorization is use-site evidence rather than part of callee identity. An
/// unmarked call records the absence of special source notation, while an
/// explicit marker retains its exact span for diagnostics and source-aware
/// inspection. Semantic checking compares this evidence with the selected
/// callable's [`CallableEffects`]. Later lowering preserves and cross-checks
/// that evidence without rerunning overload selection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HIRCallAuthorization {
    /// The call was written without a contextual `unsafe` marker.
    Unmarked,
    /// The call was explicitly authorized by one exact source marker.
    ExplicitUnsafe {
        /// Source extent of the written contextual `unsafe` token.
        marker_span: Span,
    },
}

impl HIRCallAuthorization {
    /// Returns the explicit authorization marker span, when one was written.
    pub fn marker_span(self) -> Option<Span> {
        match self {
            Self::Unmarked => None,
            Self::ExplicitUnsafe { marker_span } => Some(marker_span),
        }
    }
}

impl HIRCallSite {
    /// Returns the reader-facing source spelling of the callee.
    pub fn spelling(&self) -> &str {
        match self {
            Self::Named { spelling, .. } | Self::InfixOperator { spelling, .. } => spelling,
        }
    }

    /// Returns the source extent of the written name or operator occurrence.
    pub fn source_span(&self) -> Span {
        match self {
            Self::Named { callee_span, .. } => *callee_span,
            Self::InfixOperator { operator_span, .. } => *operator_span,
        }
    }

    /// Returns the exact operator metadata identity, when operator notation was used.
    pub fn operator_declaration(&self) -> Option<OperatorDeclarationID> {
        match self {
            Self::Named { .. } => None,
            Self::InfixOperator { declaration, .. } => Some(*declaration),
        }
    }
}

/// Checked evidence that one direct `inout` argument is spatially independent
/// from one earlier simultaneous mutable argument.
///
/// A call argument retains one value of this sum for every earlier `inout`
/// operand, in their preparation order. Distinct roots derive their proof from
/// the activation's unique-root invariant. Same-root Array elements instead
/// retain the exact common projection position and normalized unequal indices
/// that established non-overlap. Bounds evidence remains on each Array
/// projection; inequality never substitutes for proving an index valid.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRInoutDisjointnessEvidence {
    /// Two different local or incoming-`inout` roots are unique.
    DistinctUniqueRoots {
        earlier_inout_ordinal: usize,
        earlier_root: HIRPlaceRootIdentity,
        current_root: HIRPlaceRootIdentity,
    },
    /// One common Array place selects two unequal compile-time indices.
    UnequalArrayElementIndices {
        earlier_inout_ordinal: usize,
        projection_ordinal: usize,
        array_type: CheckedTypeTerm,
        earlier_index: CompileTimeNormalForm,
        current_index: CompileTimeNormalForm,
    },
}

/// One checked direct-call argument that preserves its transfer category.
///
/// Value arguments have completed ordinary contextual conversion. An `inout`
/// argument instead retains the exact writable place and source marker; it
/// never passes through place-to-value coercion merely to recover place meaning
/// later.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRCallArgument {
    /// One ordinary, already-converted value operand.
    Value(HIRExpression),
    /// One synchronous exclusive place operand.
    Inout(HIRInoutCallArgument),
    /// One non-first-class byte-region operand consumed by this foreign call.
    ForeignByteRegion(Box<HIRForeignByteRegionCallArgument>),
}

impl HIRCallArgument {
    /// Returns the source extent of this complete operand.
    pub fn span(&self) -> Span {
        match self {
            Self::Value(expression) => expression.span(),
            Self::Inout(argument) => argument.span(),
            Self::ForeignByteRegion(argument) => argument.span(),
        }
    }

    /// Returns the exact data type transferred through this slot.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Value(expression) => expression.checked_type(),
            Self::Inout(argument) => argument.place().stored_type(),
            Self::ForeignByteRegion(argument) => argument.checked_type(),
        }
    }

    /// Returns the ordinary value expression, when this slot is value-passed.
    pub fn as_value(&self) -> Option<&HIRExpression> {
        match self {
            Self::Value(expression) => Some(expression),
            Self::Inout(_) | Self::ForeignByteRegion(_) => None,
        }
    }

    /// Returns the value operand required by a value-only consumer.
    ///
    /// Consumers that can encounter direct `inout` calls must branch through
    /// [`Self::as_value`] instead. This assertion-oriented accessor keeps
    /// established value-only contracts concise without erasing the operand
    /// mode from HIR.
    pub fn value(&self) -> &HIRExpression {
        self.as_value()
            .expect("this consumer requires a value-passed call argument")
    }

    /// Reports whether ordinary value checking retained an error.
    pub fn contains_error(&self) -> bool {
        match self {
            Self::Value(expression) => expression.contains_error(),
            Self::Inout(_) => false,
            Self::ForeignByteRegion(argument) => argument.contains_error(),
        }
    }
}

/// Source ownership retained by one checked byte-region operand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRForeignByteRegionSource {
    /// One by-value Array expression whose selected bytes become read-only.
    ReadOnlyArray(Box<HIRExpression>),
    /// One by-value String expression whose selected UTF-8 bytes become read-only.
    ReadOnlyString(Box<HIRExpression>),
    /// One exclusive whole-Array place republished after a normal native return.
    MutableArray(Box<HIRInoutCallArgument>),
}

/// Whether semantic checking discharged a region's complete bounds obligation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HIRForeignByteRegionBoundsEvidence {
    /// Concrete source literals proved the complete interval within its extent.
    KnownInBounds {
        /// Exact nonnegative literal offset.
        start: i128,
        /// Exact nonnegative literal extent.
        count: i128,
    },
    /// A runtime-known source count requires runtime start/count checks.
    RuntimeGuardRequired,
    /// A rigid Array count defers the final judgment to specialization.
    DeferredToSpecialization {
        /// Literal start when the source supplied one.
        start: Option<i128>,
        /// Literal count when the source supplied one.
        count: Option<i128>,
    },
}

/// Extent authority available while semantic checking proves one region.
///
/// Fixed Arrays may retain a rigid count for specialization. Strings always
/// carry a runtime descriptor count, while a transparent literal additionally
/// supplies an exact semantic count that can discharge literal bounds now.
enum ForeignByteRegionAvailableCount {
    FixedArray(CompileTimeNormalForm),
    String { literal_count: Option<i128> },
}

/// One immediate foreign-call byte-region operand.
///
/// This record is deliberately nested under [`HIRCallArgument`]. No HIR
/// expression variant can produce it, so later phases cannot accidentally
/// assign, return, compare, or route a region through an ordinary call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRForeignByteRegionCallArgument {
    span: Span,
    operation: ForeignByteRegionOperationID,
    source: HIRForeignByteRegionSource,
    source_type: CheckedTypeTerm,
    start: Box<HIRExpression>,
    count: Box<HIRExpression>,
    bounds_evidence: HIRForeignByteRegionBoundsEvidence,
    checked_type: CheckedTypeTerm,
}

impl HIRForeignByteRegionCallArgument {
    /// Returns the complete constructor-call extent.
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact authenticated construction operation.
    pub const fn operation(&self) -> ForeignByteRegionOperationID {
        self.operation
    }

    /// Returns by-value or exclusive source ownership.
    pub const fn source(&self) -> &HIRForeignByteRegionSource {
        &self.source
    }

    /// Returns the exact ordinary source type carried by the descriptor.
    pub const fn source_type(&self) -> CheckedTypeTerm {
        self.source_type
    }

    /// Returns the checked start expression, evaluated after the source.
    pub const fn start(&self) -> &HIRExpression {
        &self.start
    }

    /// Returns the checked selected-count expression.
    pub const fn count(&self) -> &HIRExpression {
        &self.count
    }

    /// Returns the retained static, runtime, or specialization obligation.
    pub const fn bounds_evidence(&self) -> HIRForeignByteRegionBoundsEvidence {
        self.bounds_evidence
    }

    /// Returns the capability type required by the outer foreign parameter.
    pub const fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }

    fn contains_error(&self) -> bool {
        let source_error = match &self.source {
            HIRForeignByteRegionSource::ReadOnlyArray(source)
            | HIRForeignByteRegionSource::ReadOnlyString(source) => source.contains_error(),
            HIRForeignByteRegionSource::MutableArray(_) => false,
        };
        source_error || self.start.contains_error() || self.count.contains_error()
    }
}

/// Durable source and place evidence for one direct `inout` argument.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRInoutCallArgument {
    span: Span,
    marker_span: Span,
    place: HIRPlace,
    disjointness: Box<[HIRInoutDisjointnessEvidence]>,
}

impl HIRInoutCallArgument {
    fn new(
        span: Span,
        marker_span: Span,
        place: HIRPlace,
        disjointness: Vec<HIRInoutDisjointnessEvidence>,
    ) -> Self {
        assert!(
            place.capabilities().is_writable(),
            "checked inout call HIR retains a writable place"
        );
        let current_root = place.root_identity();
        assert!(
            disjointness.iter().all(|evidence| match evidence {
                HIRInoutDisjointnessEvidence::DistinctUniqueRoots {
                    current_root: proven_root,
                    ..
                } => *proven_root == current_root,
                HIRInoutDisjointnessEvidence::UnequalArrayElementIndices { .. } => true,
            }),
            "each root-based proof names the retained current place"
        );
        Self {
            span,
            marker_span,
            place,
            disjointness: disjointness.into_boxed_slice(),
        }
    }

    /// Returns the complete source extent of the marked argument.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact `inout` marker extent.
    pub fn marker_span(&self) -> Span {
        self.marker_span
    }

    /// Returns the checked writable place, without an intervening value coercion.
    pub fn place(&self) -> &HIRPlace {
        &self.place
    }

    /// Returns the proof selected by call-local exclusivity checking.
    pub fn disjointness(&self) -> &[HIRInoutDisjointnessEvidence] {
        &self.disjointness
    }
}

/// One already-prepared exclusive operand in a direct call.
///
/// Keeping the complete place, rather than only its root, lets later operands
/// prove same-root Array elements disjoint and lets their index expressions be
/// checked against the precise access interval already in progress.
pub(crate) struct ActiveInoutArgument {
    place: HIRPlace,
    span: Span,
}

/// HIR for a direct call after one function declaration has been selected.
///
/// `call_site` preserves reader-facing source notation for dumps and
/// diagnostics. Later compiler phases must use `callee`, which is the stable
/// semantic link and already includes the specialization environment required
/// by generic declaration references. Both call-site forms lower through that
/// exact same ordinary-call path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRCallExpression {
    span: Span,
    call_site: HIRCallSite,
    authorization: HIRCallAuthorization,
    callee: DeclRef,
    arguments: Vec<HIRCallArgument>,
    evidence_arguments: Vec<ConformanceEvidence>,
    checked_type: CheckedTypeTerm,
}

impl HIRCallExpression {
    /// Returns the source span covered by the entire call.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the complete source notation retained for this call.
    pub fn call_site(&self) -> &HIRCallSite {
        &self.call_site
    }

    /// Returns the source authorization supplied for this exact call.
    pub fn authorization(&self) -> HIRCallAuthorization {
        self.authorization
    }

    /// Returns the callee spelling retained for diagnostics and debug output.
    ///
    /// Prefer [`Self::call_site`] when operator identity matters.
    pub fn callee_name(&self) -> &str {
        self.call_site.spelling()
    }

    /// Returns the source span covered by the callee name or operator token.
    ///
    /// Prefer [`Self::call_site`] when operator identity matters.
    pub fn callee_span(&self) -> Span {
        self.call_site.source_span()
    }

    /// Returns the selected semantic declaration reference.
    pub fn callee(&self) -> DeclRef {
        self.callee
    }

    /// Returns label-free operands in the selected callee's parameter order.
    ///
    /// Source labels participate only in semantic matching. Default omission or
    /// implicit receiver notation may make source and parameter ordinals differ,
    /// while lowering always consumes this canonical positional order.
    ///
    pub fn arguments(&self) -> &[HIRCallArgument] {
        &self.arguments
    }

    /// Returns implicit conformance proofs in the callee's requirement order.
    pub fn evidence_arguments(&self) -> &[ConformanceEvidence] {
        &self.evidence_arguments
    }

    /// Returns the selected function's result type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

impl HIRIntegerLiteralExpression {
    /// Returns the source span covered by this literal.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the literal spelling from source.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the decoded value accepted for this literal's checked type.
    ///
    /// `Int32`, target-selected Lace `Int`, and authenticated foreign target
    /// integers have passed their respective semantic range contracts.
    ///
    pub fn value(&self) -> i128 {
        self.value
    }

    /// Returns the semantic type selected for this literal.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Error returned when semantic analysis rejects parsed syntax.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SemanticError {
    diagnostics: Vec<Diagnostic>,
}

impl SemanticError {
    /// Returns structured diagnostics emitted by semantic analysis.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
}

impl fmt::Display for SemanticError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.diagnostics.as_slice() {
            [] => formatter.write_str("semantic analysis failed"),
            [diagnostic] => write!(
                formatter,
                "semantic analysis failed: {}",
                diagnostic.message()
            ),
            diagnostics => write!(
                formatter,
                "semantic analysis failed with {} diagnostics",
                diagnostics.len()
            ),
        }
    }
}

impl Error for SemanticError {}

/// Copies physical source provenance into one checked logical-module record.
fn source_chunks(input: &LogicalModuleSyntaxInput<'_>) -> Box<[ModuleSourceChunk]> {
    input
        .chunks()
        .iter()
        .map(|chunk| ModuleSourceChunk::new(chunk.code_block_index(), chunk.module().span()))
        .collect::<Vec<_>>()
        .into_boxed_slice()
}

/// Copies explicit public/private component roles into physical provenance.
fn environment_source_chunks(input: &EnvironmentModuleSyntaxInput<'_>) -> Box<[ModuleSourceChunk]> {
    input
        .module()
        .chunks()
        .iter()
        .map(|chunk| {
            ModuleSourceChunk::environment_part(
                chunk.code_block_index(),
                chunk.module().span(),
                EnvironmentModuleSourcePartRole::PublicInterface,
            )
        })
        .chain(input.private_implementation_chunks().iter().map(|chunk| {
            ModuleSourceChunk::environment_part(
                chunk.code_block_index(),
                chunk.module().span(),
                EnvironmentModuleSourcePartRole::PrivateImplementation,
            )
        }))
        .collect::<Vec<_>>()
        .into_boxed_slice()
}

#[derive(Clone, Copy)]
struct IndexedAlias<'syntax> {
    content: DeclContentID,
    implementation: Option<DeclContentID>,
    syntax: &'syntax AliasDeclarationSyntax,
}

/// Checker-local placement and health for one indexed nominal enum.
#[derive(Clone)]
struct IndexedEnum<'syntax> {
    enumeration: EnumID,
    content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
    cases: Vec<IndexedEnumCase>,
    has_structural_error: bool,
    placement: IndexedEnumPlacement,
    syntax: &'syntax EnumDeclarationSyntax,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IndexedEnumPlacement {
    Prelude,
    Module(ModuleID),
    Implementation,
}

/// One stable case identity paired with its unvalidated payload syntax.
///
/// EnumStore retains identity and literate provenance only. This checker-local
/// bridge lets signature checking resolve payload type expressions without
/// turning labels or types into durable store facts.
#[derive(Clone)]
struct IndexedEnumCase {
    id: EnumCaseID,
    syntax: EnumCaseDeclarationSyntax,
}

/// Correlated state for flattening one enum's effective case sequence.
struct EnumCaseIndexingState {
    owner: EnumID,
    expansion_path: Vec<EnumCaseScrapExpansion>,
    first_name_spans: HashMap<String, Span>,
    cases: Vec<EnumCase>,
    indexed_cases: Vec<IndexedEnumCase>,
    is_structurally_valid: bool,
}

impl EnumCaseIndexingState {
    fn new(owner: EnumID) -> Self {
        Self {
            owner,
            expansion_path: Vec::new(),
            first_name_spans: HashMap::new(),
            cases: Vec::new(),
            indexed_cases: Vec::new(),
            is_structurally_valid: true,
        }
    }

    fn finish(self) -> (bool, Vec<EnumCase>, Vec<IndexedEnumCase>) {
        (self.is_structurally_valid, self.cases, self.indexed_cases)
    }
}

/// Checker-local bridge from indexed struct identities to unvalidated syntax.
///
/// This record deliberately does not enter HIR. The struct-signature checker
/// consumes the exact field annotations, validates a complete signature, and
/// only then publishes executable semantic output for the declaration.
///
#[derive(Clone)]
struct IndexedStruct<'syntax> {
    structure: StructID,
    binding: DeclBindingID,
    content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
    fields: Vec<IndexedStoredField>,
    has_structural_error: bool,
    placement: IndexedStructPlacement,
    syntax: &'syntax StructDeclarationSyntax,
}

/// Where one indexed nominal struct belongs in the declaration graph.
///
/// Prelude and module structs may enter the initial checked product-type
/// surface. An implementation member can depend on an enclosing rigid
/// environment, so that form remains an explicit capability boundary until
/// generic nominal declarations have a representation.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IndexedStructPlacement {
    Prelude,
    Module(ModuleID),
    Implementation,
}

/// One owner-qualified field paired with its exact annotation syntax.
///
/// Nested scrap syntax is cloned from the parsed-reference inventory because
/// indexing must recurse mutably through the checker. Identity and provenance
/// remain store-owned and do not depend on this temporary CST copy.
///
#[derive(Clone)]
struct IndexedStoredField {
    id: FieldID,
    syntax: StoredFieldDeclarationSyntax,
}

/// Correlated state for flattening one struct's effective field sequence.
///
/// A single traversal assigns logical ordinals, snapshots nested literate
/// provenance, detects owner-local duplicate names, and builds the durable and
/// checker-local inventories together. Keeping those outputs in one state
/// prevents separate passes from disagreeing about field order.
///
struct StructFieldIndexingState {
    owner: StructID,
    expansion_path: Vec<StructFieldScrapExpansion>,
    first_name_spans: HashMap<String, Span>,
    stored_fields: Vec<StoredField>,
    indexed_fields: Vec<IndexedStoredField>,
    is_structurally_valid: bool,
}

impl StructFieldIndexingState {
    /// Starts an empty effective field sequence for one nominal owner.
    ///
    fn new(owner: StructID) -> Self {
        Self {
            owner,
            expansion_path: Vec::new(),
            first_name_spans: HashMap::new(),
            stored_fields: Vec::new(),
            indexed_fields: Vec::new(),
            is_structurally_valid: true,
        }
    }

    /// Separates the completed durable fields from checker-local syntax.
    ///
    fn finish(self) -> (bool, Vec<StoredField>, Vec<IndexedStoredField>) {
        (
            self.is_structurally_valid,
            self.stored_fields,
            self.indexed_fields,
        )
    }
}

#[derive(Clone, Copy)]
struct IndexedFunction<'syntax> {
    binding: DeclBindingID,
    exposed_content: DeclContentID,
    function_content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
    code_block_index: usize,
    placement: IndexedFunctionPlacement,
    syntax: &'syntax FunctionDeclarationSyntax,
}

/// Where an indexed function definition belongs in the source declaration graph.
///
/// Implementation members need stable callable identity before signature
/// checking, but they must not be checked or emitted as top-level HIR while
/// their enclosing implementation remains at a capability boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IndexedFunctionPlacement {
    Prelude,
    Module(ModuleID),
    Implementation(DeclContentID),
}

/// Destination of declarations indexed at one top-level dependency boundary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum IndexedTopLevelPlacement {
    Prelude,
    Module(ModuleID),
}

impl IndexedTopLevelPlacement {
    fn function_placement(self) -> IndexedFunctionPlacement {
        match self {
            Self::Prelude => IndexedFunctionPlacement::Prelude,
            Self::Module(index) => IndexedFunctionPlacement::Module(index),
        }
    }
}

/// Complete traversal context for one declaration-owned lexical scope.
///
/// Declaration syntax can be reached through module, prelude, implementation,
/// and literate-scrap paths. Keeping those correlated coordinates together
/// prevents recursive indexing from accidentally changing provenance while
/// retaining a stale scope, placement, or operator-metadata provider.
#[derive(Clone, Copy)]
struct DeclarationIndexingContext {
    domain: DeclarationSyntaxDomain,
    top_level_placement: IndexedTopLevelPlacement,
    metadata_provider: OperatorMetadataProviderID,
    code_block_index: usize,
    declaration_scope: ScopeID,
    implementation_content: Option<DeclContentID>,
}

impl DeclarationIndexingContext {
    fn implementation_body(
        self,
        declaration_scope: ScopeID,
        implementation_content: DeclContentID,
    ) -> Self {
        Self {
            declaration_scope,
            implementation_content: Some(implementation_content),
            ..self
        }
    }

    fn scrap_definition(self, code_block_index: usize) -> Self {
        Self {
            code_block_index,
            ..self
        }
    }
}

/// Source and declaration identities retained for one indexed interface.
#[derive(Clone)]
struct IndexedInterface<'syntax> {
    generic_content: DeclContentID,
    protocol_content: DeclContentID,
    constructor: ProtocolConstructorID,
    this_parameter: DeclBindingID,
    written_parameters: Vec<DeclBindingID>,
    owning_implementation: Option<DeclContentID>,
    syntax: &'syntax InterfaceDeclarationSyntax,
}

/// Source and declaration identities retained for one interface requirement.
#[derive(Clone, Copy)]
struct IndexedRequirement<'syntax> {
    exposed_content: DeclContentID,
    requirement_content: DeclContentID,
    generic_content: Option<DeclContentID>,
    signature_scope: ScopeID,
    protocol_content: DeclContentID,
    syntax: &'syntax FunctionRequirementSyntax,
}

/// Source and declaration identities retained for one indexed implementation.
#[derive(Clone, Copy)]
struct IndexedImplementation<'syntax> {
    exposed_content: DeclContentID,
    implementation_content: DeclContentID,
    generic_content: Option<DeclContentID>,
    telescope_scope: ScopeID,
    member_scope: ScopeID,
    owning_implementation: Option<DeclContentID>,
    syntax: &'syntax ImplementationDeclarationSyntax,
}

/// Module-owned shell retained for import resolution after syntax indexing.
///
/// Keeping the exact owner and source coordinate lets the dedicated graph phase
/// resolve catalog spelling, profile availability, activation, and provenance
/// without rediscovering imports from CST.
#[derive(Clone, Copy)]
struct IndexedImport<'syntax> {
    module: ModuleID,
    code_block_index: usize,
    syntax: &'syntax ImportDeclarationSyntax,
}

/// The declaration-kind-neutral source of one generic-signature fact.
///
/// Functions and implementations both introduce dependent telescopes. Their
/// wrapped declaration kinds differ, but checking the telescope itself needs
/// only the written parameters, the completed parameter scope, and any
/// lexically enclosing implementation whose rigid parameters are visible.
struct IndexedOpaqueParameterSource<'syntax> {
    parameter_ordinal: usize,
    parameter_name: &'syntax str,
    syntax: &'syntax SomeExpressionSyntax,
    binding: DeclBindingID,
}

struct IndexedGenericSignatureSource<'syntax> {
    written_parameters: &'syntax [GenericParameterSyntax],
    opaque_parameters: Vec<IndexedOpaqueParameterSource<'syntax>>,
    where_clause: Option<&'syntax WhereClauseSyntax>,
    parameter_scope: ScopeID,
    owning_implementation: Option<DeclContentID>,
    supports_requirements: bool,
}

/// One checked local telescope and the propositions quantified beside it.
///
/// Parameters and requirements are deliberately returned together: shorthand
/// annotations introduce one of each, while a trailing `where` clause adds
/// only requirements after the complete parameter prefix is visible.
struct CheckedGenericTelescope {
    parameters: Vec<GenericParameterSignature>,
    requirements: Vec<GenericConformanceRequirement>,
    poisoned: bool,
}

enum GenericParameterAnnotationClassification {
    DeclaredType(CheckedTypeTerm),
    ConformanceShorthand,
    Poisoned,
}

/// The canonical callable information available before any function body is checked.
///
/// Each parameter retains exactly the source contract that contributes to
/// callable identity: its optional external label and checked type. Internal
/// names are deliberately absent. Effects and result information are present
/// because both participate in callable identity, and Lace permits the expected
/// result type to distinguish overloads.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallableSignature {
    parameters: Vec<CallableParameterSignature>,
    effects: CallableEffects,
    return_type: CheckedTypeTerm,
    poisoned: bool,
}

/// Checked semantic information for one rigid generic parameter.
///
/// Every parameter uses this representation. Whether it is conventionally a
/// "type parameter" or a value parameter follows from `declared_type`; it is
/// not encoded as a categorical declaration distinction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenericParameterSignature {
    binding: DeclBindingID,
    declaration: DeclRef,
    term: CompileTimeTerm,
    declared_type: CheckedTypeTerm,
    type_term: Option<CheckedTypeTerm>,
}

impl GenericParameterSignature {
    /// Returns the stable logical binding introduced by the parameter.
    pub fn binding(self) -> DeclBindingID {
        self.binding
    }

    /// Returns the parameter's unspecialized declaration reference.
    pub fn declaration(self) -> DeclRef {
        self.declaration
    }

    /// Returns the rigid compile-time term denoted by the parameter name.
    pub fn term(self) -> CompileTimeTerm {
        self.term
    }

    /// Returns the checked type declared for this compile-time parameter.
    pub fn declared_type(self) -> CheckedTypeTerm {
        self.declared_type
    }

    /// Returns the symbolic type denoted by this parameter, when it is known
    /// to be type-valued.
    pub fn type_term(self) -> Option<CheckedTypeTerm> {
        self.type_term
    }
}

/// The checked dependent signature of one source generic declaration.
///
/// The outer and inner references are both explicit so clients never infer
/// declaration structure from arena adjacency. This fact deliberately stops
/// at the generic boundary: callable, protocol, and later declaration kinds
/// retain their own semantic facts, checked under this ordered telescope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericSignature {
    declaration: DeclRef,
    parameters: Vec<GenericParameterSignature>,
    written_parameter_count: usize,
    requirements: Vec<GenericConformanceRequirement>,
    poisoned: bool,
    inner_declaration: DeclRef,
}

impl GenericSignature {
    /// Returns the outer generic declaration that keys this signature.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns checked rigid parameters in declaration order.
    pub fn parameters(&self) -> &[GenericParameterSignature] {
        &self.parameters
    }

    /// Returns how many leading parameters may be supplied by source generic arguments.
    ///
    /// The remaining suffix contains compiler-synthesized binders, such as the
    /// fresh type introduced for an argument-position `some` annotation.
    pub fn written_parameter_count(&self) -> usize {
        self.written_parameter_count
    }

    /// Returns required conformance propositions in implicit-evidence order.
    pub fn requirements(&self) -> &[GenericConformanceRequirement] {
        &self.requirements
    }

    /// Returns the wrapped declaration content under the same substitutions.
    pub fn inner_declaration(&self) -> DeclRef {
        self.inner_declaration
    }

    fn contains_error(&self) -> bool {
        self.poisoned
            || self
                .parameters
                .iter()
                .any(|parameter| parameter.declared_type.contains_error())
    }
}

/// One immutable lexical frame of expression-arm payload bindings.
///
/// Expression arms do not own a statement sequence in which bindings can be
/// published, so nested matches form this linked view instead. The current
/// pattern precedes its parent in lexical lookup; sibling arms never share a
/// frame.
struct MatchPatternBindingScope<'hir> {
    pattern: &'hir HIRMatchPattern,
    parent: Option<&'hir MatchPatternBindingScope<'hir>>,
}

impl MatchPatternBindingScope<'_> {
    /// Finds the nearest payload binding in nested expression-match arms.
    fn find(&self, name: &str) -> Option<&HIRLocalBinding> {
        self.pattern
            .introduced_locals()
            .find(|binding| binding.name() == name)
            .or_else(|| self.parent.and_then(|parent| parent.find(name)))
    }
}

/// Immutable lexical and semantic context for checking one function body.
///
/// Passing this context explicitly keeps nested literate scrap bodies and
/// later speculative checking independent of mutable ambient checker state.
struct FunctionBodyEnvironment<'hir> {
    body_scope: ScopeID,
    /// Present only in contexts where statement-level `return` is legal.
    exit_target: Option<HIRControlTransferTargetID>,
    generic_parameters: &'hir [GenericParameterSignature],
    generic_requirements: &'hir [GenericConformanceRequirement],
    function_parameters: &'hir [HIRParameter],
    /// Function-wide stable identity stream shared by every lexical arm.
    local_binding_identities: Option<&'hir LocalBindingIdentityAllocator>,
    /// Immutable payload bindings owned by nested expression-match arms.
    ///
    /// Statement arms publish their bindings into a fresh sequential frame
    /// because declarations follow them. Expression arms have no statement
    /// sequence to mutate, so this linked view supplies the same lookup
    /// precedence without cloning the enclosing environment.
    match_pattern_bindings: Option<&'hir MatchPatternBindingScope<'hir>>,
    /// Active sequential locals for the statement currently being checked.
    ///
    /// Signature checking and focused semantic tests have no function-local
    /// sequence, so they retain `None`.  Function-body statement checking
    /// constructs a short-lived view over the separately threaded mutable
    /// environment.
    local_bindings: Option<&'hir LocalBindingEnvironment>,
    /// The named introductions currently having their initializer checked.
    ///
    /// Their entries have already been claimed from the future queue. Keeping
    /// the complete source-order group separate preserves self-reference
    /// diagnostics and the rule that no leaf becomes visible before another.
    current_local_introductions: &'hir [LocalBindingIntroduction],
}

impl<'hir> FunctionBodyEnvironment<'hir> {
    /// Borrows the active local prefix for one source statement.
    fn with_local_bindings<'statement>(
        &'statement self,
        local_bindings: &'statement LocalBindingEnvironment,
    ) -> FunctionBodyEnvironment<'statement> {
        FunctionBodyEnvironment {
            body_scope: self.body_scope,
            exit_target: self.exit_target,
            generic_parameters: self.generic_parameters,
            generic_requirements: self.generic_requirements,
            function_parameters: self.function_parameters,
            local_binding_identities: self.local_binding_identities,
            match_pattern_bindings: self.match_pattern_bindings,
            local_bindings: Some(local_bindings),
            current_local_introductions: &[],
        }
    }

    /// Borrows scope while one claimed binding pattern is being initialized.
    fn with_local_introductions<'statement>(
        &'statement self,
        local_bindings: &'statement LocalBindingEnvironment,
        introductions: &'statement [LocalBindingIntroduction],
    ) -> FunctionBodyEnvironment<'statement> {
        FunctionBodyEnvironment {
            body_scope: self.body_scope,
            exit_target: self.exit_target,
            generic_parameters: self.generic_parameters,
            generic_requirements: self.generic_requirements,
            function_parameters: self.function_parameters,
            local_binding_identities: self.local_binding_identities,
            match_pattern_bindings: self.match_pattern_bindings,
            local_bindings: Some(local_bindings),
            current_local_introductions: introductions,
        }
    }

    /// Adds one expression-arm pattern scope in front of the enclosing view.
    fn with_match_pattern_bindings<'arm>(
        &'arm self,
        scope: &'arm MatchPatternBindingScope<'arm>,
    ) -> FunctionBodyEnvironment<'arm> {
        FunctionBodyEnvironment {
            body_scope: self.body_scope,
            exit_target: self.exit_target,
            generic_parameters: self.generic_parameters,
            generic_requirements: self.generic_requirements,
            function_parameters: self.function_parameters,
            local_binding_identities: self.local_binding_identities,
            match_pattern_bindings: Some(scope),
            local_bindings: self.local_bindings,
            current_local_introductions: self.current_local_introductions,
        }
    }

    /// Resolves durable active-local meaning before declaration-index lookup.
    fn resolve_active_local(&self, name: &str, span: Span) -> Option<ActiveLocalResolution> {
        if let Some(binding) = self
            .match_pattern_bindings
            .and_then(|scope| scope.find(name))
        {
            return Some(ActiveLocalResolution::Place(HIRPlace::Local(
                HIRLocalPlace::at_use(binding, span),
            )));
        }
        self.local_bindings?.resolve_active(name, span)
    }

    /// Resolves an identifier specifically for place-required assignment.
    fn resolve_active_local_assignment(
        &self,
        name: &str,
        span: Span,
    ) -> Option<ActiveLocalAssignmentResolution> {
        if let Some(binding) = self
            .match_pattern_bindings
            .and_then(|scope| scope.find(name))
        {
            return Some(ActiveLocalAssignmentResolution::Place(HIRPlace::Local(
                HIRLocalPlace::at_use(binding, span),
            )));
        }
        self.local_bindings?.resolve_active_assignment(name, span)
    }

    /// Finds a later introduction only after ordinary lookup has failed.
    fn find_future_local(&self, name: &str) -> Option<&FutureLocalBinding> {
        self.local_bindings?
            .find_future(name, self.current_local_introductions)
    }
}

/// Reachability state shared by one effective source sequence.
///
/// Literate statement definitions borrow the same cursor as their reference
/// site, so appended definitions and the surrounding block form one sequence
/// for diagnostics. Once a suffix has been reported, semantic checking still
/// visits every statement but does not repeat the reachability consequence.
struct SequenceReachability {
    next_is_reachable: bool,
    unreachable_suffix_diagnosed: bool,
}

/// Mutable state shared by one effective function-body statement sequence.
///
/// A literate scrap reference splices each definition body into the caller's
/// semantic order. Lexical visibility, reachability, and declaration-owned
/// control-target allocation must therefore all advance through those
/// definitions before checking the following source statement. Bundling the
/// three cursors prevents recursive scrap checking from resetting any one of
/// them and makes loop-target ordinals follow the same effective order as name
/// lookup and diagnostics.
struct EffectiveStatementSequence {
    local_bindings: LocalBindingEnvironment,
    reachability: SequenceReachability,
    control_transfer_targets: HIRControlTransferTargetAllocator,
}

impl EffectiveStatementSequence {
    fn new(owner: DeclRef, future_local_bindings: Vec<FutureLocalBinding>) -> Self {
        Self {
            local_bindings: LocalBindingEnvironment::new(owner, future_local_bindings),
            reachability: SequenceReachability::reachable_entry(),
            control_transfer_targets: HIRControlTransferTargetAllocator::new(owner),
        }
    }
}

/// Syntax identity and contents of one statement sequence being checked.
struct StatementSliceInput<'syntax> {
    code_block_index: usize,
    span: Span,
    statements: &'syntax [StatementSyntax],
}

/// One statement paired with the document-local code block that contains it.
///
/// Scrap-reference resolution needs both pieces as a single source identity;
/// carrying them together prevents statement checking from losing that
/// provenance while it threads semantic context separately.
struct StatementInput<'syntax> {
    code_block_index: usize,
    syntax: &'syntax StatementSyntax,
}

/// Syntax and checked pattern that jointly establish one statement-arm scope.
struct MatchArmStatementInput<'arm> {
    code_block_index: usize,
    body: &'arm StatementSequenceSyntax,
    pattern: &'arm HIRMatchPattern,
}

/// Returns every identifier leaf of one binding pattern in source order.
///
/// Future-scope planning and reached-statement reservation both use this exact
/// traversal. Keeping one recursive definition prevents nested syntax support
/// from making those two lexical cursors disagree, even while semantic
/// checking diagnoses nested tuple decomposition in the initial subset.
fn named_binding_pattern_leaves(pattern: &BindingPatternSyntax) -> Vec<(String, Span)> {
    fn collect(pattern: &BindingPatternSyntax, leaves: &mut Vec<(String, Span)>) {
        match pattern.kind() {
            BindingPatternKindSyntax::Identifier(identifier) => {
                leaves.push((identifier.text().to_owned(), identifier.span()));
            }
            BindingPatternKindSyntax::Wildcard(_) => {}
            BindingPatternKindSyntax::Tuple(tuple) => {
                for element in tuple.elements() {
                    collect(element, leaves);
                }
            }
        }
    }

    let mut leaves = Vec::new();
    collect(pattern, &mut leaves);
    leaves
}

/// Source identity and syntax consumed while checking one conditional arm.
struct ConditionalArmInput<'syntax> {
    code_block_index: usize,
    span: Span,
    condition: &'syntax ExpressionSyntax,
    body: &'syntax BlockSyntax,
}

impl SequenceReachability {
    fn reachable_entry() -> Self {
        Self {
            next_is_reachable: true,
            unreachable_suffix_diagnosed: false,
        }
    }

    /// Claims the one diagnostic for the current unreachable suffix.
    ///
    /// The result is true only for the first statement observed after normal
    /// continuation was lost. Later statements remain checked, but they share
    /// the already-reported reachability consequence.
    fn claim_unreachable_suffix_diagnostic(&mut self) -> bool {
        if self.next_is_reachable || self.unreachable_suffix_diagnosed {
            return false;
        }

        self.unreachable_suffix_diagnosed = true;
        true
    }

    /// Advances reachable flow through one valid checked statement.
    fn advance(&mut self, summary: &HIRControlFlowSummary) {
        if self.next_is_reachable {
            self.next_is_reachable = summary.has_normal_continuation();
        }
    }
}

/// The visible prefix and lexical scope used to interpret one telescope type.
///
/// Keeping this related state together makes the left-to-right visibility rule
/// explicit at each call site. The full syntax list remains available so a
/// reference to the current or a later binder can be diagnosed instead of
/// accidentally falling through to an outer declaration with the same name.
#[derive(Clone, Copy)]
struct GenericTelescopeTypeEnvironment<'signature> {
    annotation_scope: ScopeID,
    visible_parameter_count: usize,
    parameter_syntax: &'signature [GenericParameterSyntax],
    checked_parameters: &'signature [GenericParameterSignature],
    duplicate_names: &'signature HashSet<String>,
}

/// One of the three lexical environments that can interpret a type expression.
///
/// Ordinary declaration annotations see a completed generic environment.
/// Function-body annotations add the active sequential-local prefix so a value
/// shadow cannot fall through to an imported module inside a qualified member.
/// A generic parameter's own annotation instead sees only the earlier
/// telescope prefix and needs additional source knowledge to diagnose self and
/// forward references. Recursive type forms preserve whichever environment
/// selected the outer expression for every nested component.
///
#[derive(Clone, Copy)]
enum TypeExpressionResolutionEnvironment<'signature> {
    Scoped {
        starting_scope: ScopeID,
        generic_parameters: &'signature [GenericParameterSignature],
    },
    Body {
        starting_scope: ScopeID,
        generic_parameters: &'signature [GenericParameterSignature],
        local_bindings: Option<&'signature LocalBindingEnvironment>,
        match_pattern_bindings: Option<&'signature MatchPatternBindingScope<'signature>>,
    },
    Telescope(GenericTelescopeTypeEnvironment<'signature>),
}

/// Source nominal identity selected before generic application checking.
///
/// Struct and enum applications share one telescope, specialization,
/// declaration-selection, presentation, and interning protocol. Retaining the
/// kind-local source identity here prevents those paths from drifting while
/// still requiring the final declaration selection to prove the exact kind.
#[derive(Clone, Copy)]
enum NominalTypeApplicationSource {
    Struct(StructID),
    Enum(EnumID),
}

impl<'signature> TypeExpressionResolutionEnvironment<'signature> {
    fn starting_scope(self) -> ScopeID {
        match self {
            Self::Scoped { starting_scope, .. } => starting_scope,
            Self::Body { starting_scope, .. } => starting_scope,
            Self::Telescope(environment) => environment.annotation_scope,
        }
    }

    fn generic_parameters(self) -> &'signature [GenericParameterSignature] {
        match self {
            Self::Scoped {
                generic_parameters, ..
            } => generic_parameters,
            Self::Body {
                generic_parameters, ..
            } => generic_parameters,
            Self::Telescope(environment) => environment.checked_parameters,
        }
    }

    fn active_local_type_shadow(self, name: &str) -> Option<ActiveLocalTypeShadow> {
        match self {
            Self::Body {
                local_bindings,
                match_pattern_bindings,
                ..
            } => match_pattern_bindings
                .and_then(|scope| scope.find(name))
                .map(|binding| ActiveLocalTypeShadow {
                    stored_type: binding.stored_type(),
                    introduction_span: binding.name_span(),
                })
                .or_else(|| local_bindings.and_then(|locals| locals.find_active_type_shadow(name))),
            Self::Scoped { .. } | Self::Telescope(_) => None,
        }
    }
}

/// Source and ambient knowledge consumed by one generic-telescope judgment.
struct WrittenGenericTelescopeInput<'input> {
    generic_declaration: DeclRef,
    parameter_syntax: &'input [GenericParameterSyntax],
    parameter_bindings: &'input [DeclBindingID],
    ambient: &'input RigidGenericEnvironment,
    supports_requirements: bool,
}

/// The completed rigid context in which a trailing constraint list is read.
struct GenericWhereEnvironment<'input> {
    generic_declaration: DeclRef,
    scope: ScopeID,
    parameters: &'input [GenericParameterSignature],
    available_requirements: &'input [GenericConformanceRequirement],
}

/// The complete rigid compile-time environment visible at one declaration.
///
/// Parameters remain ordered outermost to innermost. Each nested declaration
/// extends an immutable snapshot, so signature and body queries reconstruct
/// the same lexical knowledge without consulting mutable checker state.
#[derive(Clone, Debug, Default)]
struct RigidGenericEnvironment {
    parameters: Vec<GenericParameterSignature>,
    requirements: Vec<GenericConformanceRequirement>,
}

impl RigidGenericEnvironment {
    fn from_parameters(parameters: &[GenericParameterSignature]) -> Self {
        Self {
            parameters: parameters.to_vec(),
            requirements: Vec::new(),
        }
    }

    fn extend(
        &self,
        parameters: &[GenericParameterSignature],
        requirements: &[GenericConformanceRequirement],
    ) -> Self {
        let mut combined = self.parameters.clone();
        combined.extend_from_slice(parameters);
        let mut combined_requirements = self.requirements.clone();
        combined_requirements.extend_from_slice(requirements);
        Self {
            parameters: combined,
            requirements: combined_requirements,
        }
    }

    fn parameters(&self) -> &[GenericParameterSignature] {
        &self.parameters
    }

    fn requirements(&self) -> &[GenericConformanceRequirement] {
        &self.requirements
    }
}

#[derive(Clone, Debug)]
enum DeclarationSignature {
    Ordinary(CallableSignature),
    Generic {
        generic: GenericSignature,
        callable: CallableSignature,
    },
}

/// Canonical callable meaning attached to one exact declaration identity.
///
/// A locally generic callable retains both its exposed generic declaration and
/// its inner callable content. Enclosing interface or implementation binders
/// occur in the checked types but are intentionally not folded into the local
/// generic signature: that separation is what makes alpha-equivalence apply to
/// the callable's own binders without confusing outer rigid identities.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallableContract {
    exposed_declaration: DeclRef,
    local_generic: Option<GenericSignature>,
    callable_declaration: DeclRef,
    operator_declaration: Option<OperatorDeclarationID>,
    signature: CallableSignature,
}

impl CallableContract {
    fn new(
        exposed_declaration: DeclRef,
        local_generic: Option<GenericSignature>,
        callable_declaration: DeclRef,
        operator_declaration: Option<OperatorDeclarationID>,
        signature: CallableSignature,
    ) -> Self {
        Self {
            exposed_declaration,
            local_generic,
            callable_declaration,
            operator_declaration,
            signature,
        }
    }

    /// Returns the ordinary declaration selected by lookup.
    pub fn exposed_declaration(&self) -> DeclRef {
        self.exposed_declaration
    }

    /// Returns locally introduced generic parameters in telescope order.
    pub fn generic_parameters(&self) -> &[GenericParameterSignature] {
        self.local_generic
            .as_ref()
            .map_or(&[], |generic| generic.parameters())
    }

    /// Returns the requirement-local generic wrapper, when one was written.
    ///
    /// Protocol checking owns this signature because its parameter annotations
    /// are interpreted beneath the interface's rigid `This` environment. It is
    /// therefore not duplicated as an independently queried
    /// [`SemanticQuery::GenericSignature`] fact. Later representation layers
    /// can use this accessor to preserve the same declaration boundary without
    /// reconstructing the telescope from syntax.
    pub fn local_generic_signature(&self) -> Option<&GenericSignature> {
        self.local_generic.as_ref()
    }

    /// Returns the concrete function or requirement content.
    pub fn callable_declaration(&self) -> DeclRef {
        self.callable_declaration
    }

    /// Returns the exact operator metadata implemented or required, if any.
    ///
    /// Operator identity is part of a callable's semantic role. In particular,
    /// a same-spelling ordinary function cannot satisfy an operator protocol
    /// requirement solely because its parameter and result types agree.
    pub fn operator_declaration(&self) -> Option<OperatorDeclarationID> {
        self.operator_declaration
    }

    /// Returns the canonical callable parameter contracts and result type.
    ///
    pub fn signature(&self) -> &CallableSignature {
        &self.signature
    }

    fn contains_error(&self) -> bool {
        self.signature.contains_error()
            || self
                .local_generic
                .as_ref()
                .is_some_and(GenericSignature::contains_error)
    }

    fn declaration_signature(&self) -> DeclarationSignature {
        match &self.local_generic {
            Some(generic) => DeclarationSignature::Generic {
                generic: generic.clone(),
                callable: self.signature.clone(),
            },
            None => DeclarationSignature::Ordinary(self.signature.clone()),
        }
    }

    /// Tests the complete exact contract used for interface satisfaction.
    ///
    /// Callable-signature equivalence handles alpha-renamed local generics;
    /// operator identity is an additional nominal role and must agree exactly.
    fn exactly_matches(
        &self,
        expected: &Self,
        types: &TypeStore,
        protocols: &ProtocolStore,
    ) -> bool {
        self.operator_declaration == expected.operator_declaration
            && self.declaration_signature().equivalent_to(
                &expected.declaration_signature(),
                types,
                protocols,
            )
    }
}

impl DeclarationSignature {
    fn contains_error(&self) -> bool {
        match self {
            Self::Ordinary(signature) => signature.contains_error(),
            Self::Generic { generic, callable } => {
                generic.contains_error() || callable.contains_error()
            }
        }
    }

    /// Compares callable meaning while treating corresponding rigid binders as
    /// alpha-equivalent. Raw `TypeID` equality cannot perform this comparison:
    /// `f<T>(T)` and `f<U>(U)` intentionally use distinct parameter identities.
    fn equivalent_to(&self, other: &Self, types: &TypeStore, protocols: &ProtocolStore) -> bool {
        if self.contains_error() || other.contains_error() {
            return false;
        }

        match (self, other) {
            (Self::Ordinary(left), Self::Ordinary(right)) => left == right,
            (
                Self::Generic {
                    generic: left_generic,
                    callable: left_callable,
                },
                Self::Generic {
                    generic: right_generic,
                    callable: right_callable,
                },
            ) => generic_callable_signatures_are_alpha_equivalent(
                left_generic,
                left_callable,
                right_generic,
                right_callable,
                types,
                protocols,
            ),
            (Self::Ordinary(_), Self::Generic { .. })
            | (Self::Generic { .. }, Self::Ordinary(_)) => false,
        }
    }
}

fn generic_callable_signatures_are_alpha_equivalent(
    left_generic: &GenericSignature,
    left_callable: &CallableSignature,
    right_generic: &GenericSignature,
    right_callable: &CallableSignature,
    types: &TypeStore,
    protocols: &ProtocolStore,
) -> bool {
    if left_generic.contains_error()
        || right_generic.contains_error()
        || left_callable.contains_error()
        || right_callable.contains_error()
        || left_callable.effects != right_callable.effects
        || left_generic.parameters.len() != right_generic.parameters.len()
        || left_generic.requirements.len() != right_generic.requirements.len()
        || left_callable.parameters.len() != right_callable.parameters.len()
        || !left_callable
            .parameters
            .iter()
            .zip(&right_callable.parameters)
            .all(|(left, right)| {
                left.external_label() == right.external_label()
                    && left.passing_mode() == right.passing_mode()
            })
    {
        return false;
    }

    let requirements_match = left_generic.requirements.iter().all(|left| {
        right_generic.requirements.iter().any(|right| {
            let (Some(left), Some(right)) = (
                protocols.proposition(left.proposition()),
                protocols.proposition(right.proposition()),
            ) else {
                return false;
            };
            left.constructor() == right.constructor()
                && left.arguments().len() == right.arguments().len()
                && left
                    .arguments()
                    .iter()
                    .zip(right.arguments())
                    .all(|(left, right)| {
                        generic_normal_forms_are_alpha_equivalent(
                            left,
                            right,
                            left_generic,
                            right_generic,
                        )
                    })
        })
    });

    requirements_match
        && left_generic
            .parameters
            .iter()
            .zip(&right_generic.parameters)
            .all(|(left_parameter, right_parameter)| {
                generic_type_terms_are_alpha_equivalent(
                    left_parameter.declared_type,
                    right_parameter.declared_type,
                    left_generic,
                    right_generic,
                    types,
                )
            })
        && left_callable
            .parameters
            .iter()
            .zip(&right_callable.parameters)
            .all(|(left_parameter, right_parameter)| {
                generic_type_terms_are_alpha_equivalent(
                    left_parameter.checked_type(),
                    right_parameter.checked_type(),
                    left_generic,
                    right_generic,
                    types,
                )
            })
        && generic_type_terms_are_alpha_equivalent(
            left_callable.return_type,
            right_callable.return_type,
            left_generic,
            right_generic,
            types,
        )
}

fn generic_normal_forms_are_alpha_equivalent(
    left: &CompileTimeNormalForm,
    right: &CompileTimeNormalForm,
    left_signature: &GenericSignature,
    right_signature: &GenericSignature,
) -> bool {
    match (left, right) {
        (CompileTimeNormalForm::Concrete(left), CompileTimeNormalForm::Concrete(right)) => {
            left == right
        }
        (
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(left)),
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(right)),
        ) => {
            let left = left_signature
                .parameters
                .iter()
                .position(|p| p.declaration == *left);
            let right = right_signature
                .parameters
                .iter()
                .position(|p| p.declaration == *right);
            left.is_some() && left == right
        }
        (
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic: li,
                arguments: la,
            }),
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic: ri,
                arguments: ra,
            }),
        ) => {
            li == ri
                && la.len() == ra.len()
                && la.iter().zip(ra).all(|(l, r)| {
                    generic_normal_forms_are_alpha_equivalent(l, r, left_signature, right_signature)
                })
        }
        (
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration: ld,
                arguments: la,
            }),
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration: rd,
                arguments: ra,
            }),
        ) => {
            ld.content() == rd.content()
                && la.len() == ra.len()
                && la.iter().zip(ra).all(|(l, r)| {
                    generic_normal_forms_are_alpha_equivalent(l, r, left_signature, right_signature)
                })
        }
        (CompileTimeNormalForm::Poisoned { .. }, _)
        | (_, CompileTimeNormalForm::Poisoned { .. }) => false,
        _ => false,
    }
}

/// Compares type structure under two corresponding generic telescopes.
///
/// Direct rigid parameters are remapped by telescope ordinal. Function and
/// tuple types recurse through their ordered children so their canonical
/// `TypeID`s do not conceal alpha-equivalent binders. Future structural type
/// forms must extend this same correspondence rather than fall back to raw
/// identity.
///
fn generic_type_terms_are_alpha_equivalent(
    left_type: CheckedTypeTerm,
    right_type: CheckedTypeTerm,
    left_signature: &GenericSignature,
    right_signature: &GenericSignature,
    types: &TypeStore,
) -> bool {
    if left_type == right_type {
        return true;
    }

    if let (Some(left_function), Some(right_function)) = (
        types.function_type_data(left_type),
        types.function_type_data(right_type),
    ) {
        return left_function.effects() == right_function.effects()
            && left_function.parameters().len() == right_function.parameters().len()
            && left_function
                .parameters()
                .iter()
                .zip(right_function.parameters())
                .all(|(left, right)| {
                    left.external_label() == right.external_label()
                        && generic_type_terms_are_alpha_equivalent(
                            left.checked_type(),
                            right.checked_type(),
                            left_signature,
                            right_signature,
                            types,
                        )
                })
            && generic_type_terms_are_alpha_equivalent(
                left_function.result_type(),
                right_function.result_type(),
                left_signature,
                right_signature,
                types,
            );
    }

    if let (Some(left_tuple), Some(right_tuple)) = (
        types.tuple_type_data(left_type),
        types.tuple_type_data(right_type),
    ) {
        return left_tuple.elements().len() == right_tuple.elements().len()
            && left_tuple
                .elements()
                .iter()
                .zip(right_tuple.elements())
                .all(|(left, right)| {
                    generic_type_terms_are_alpha_equivalent(
                        *left,
                        *right,
                        left_signature,
                        right_signature,
                        types,
                    )
                });
    }

    let (
        Some(TypeData::RigidParameterType(left_parameter)),
        Some(TypeData::RigidParameterType(right_parameter)),
    ) = (
        types.data(left_type.type_id()),
        types.data(right_type.type_id()),
    )
    else {
        return false;
    };
    let left_ordinal = left_signature
        .parameters
        .iter()
        .position(|parameter| parameter.declaration == left_parameter);
    let right_ordinal = right_signature
        .parameters
        .iter()
        .position(|parameter| parameter.declaration == right_parameter);

    left_ordinal.is_some() && left_ordinal == right_ordinal
}

impl CallableSignature {
    /// Returns canonical parameter contracts in declaration order.
    ///
    pub fn parameters(&self) -> &[CallableParameterSignature] {
        &self.parameters
    }

    /// Returns the canonical invocation effects in this callable contract.
    pub fn effects(&self) -> CallableEffects {
        self.effects
    }

    /// Returns the canonical result type.
    ///
    pub fn return_type(&self) -> CheckedTypeTerm {
        self.return_type
    }

    fn contains_error(&self) -> bool {
        self.poisoned
            || self.return_type.contains_error()
            || self
                .parameters
                .iter()
                .any(|parameter| parameter.checked_type().contains_error())
    }
}

/// One uniquely resolved direct callee before its arguments are matched.
///
/// Name lookup and signature construction establish this candidate identity.
/// Keeping those facts together lets the later matching phase consume one
/// explicit input instead of extending the already broad call-prechecking API.
///
struct ResolvedDirectCallee {
    spelling: String,
    source_span: Span,
    declaration: DeclRef,
    signature: CallableSignature,
}

/// Source presentation and exact declarations for one deferred direct call.
///
/// Bundling this lookup result prevents qualified and unqualified call paths
/// from growing parallel parameter lists while overload/generic selection
/// retains the same use-site context.
struct DeferredDirectCallSource<'candidate> {
    spelling: &'candidate str,
    source_span: Span,
    candidates: &'candidate [LookupCandidate],
}

/// One parsed call paired with the complete expression extent and authorization.
///
/// An `unsafe` call wraps an ordinary [`CallExpressionSyntax`], whose own span
/// begins at the callee. Keeping the wrapper's span beside the inner call
/// prevents checked HIR and downstream instruction provenance from silently
/// dropping the authorization marker.
#[derive(Clone, Copy)]
struct DirectCallSyntax<'syntax> {
    expression: &'syntax CallExpressionSyntax,
    span: Span,
    authorization: HIRCallAuthorization,
}

impl<'syntax> DirectCallSyntax<'syntax> {
    fn new(
        expression: &'syntax CallExpressionSyntax,
        span: Span,
        authorization: HIRCallAuthorization,
    ) -> Self {
        debug_assert_eq!(span.source_id(), expression.span().source_id());
        debug_assert!(span.start() <= expression.span().start());
        debug_assert!(span.end() >= expression.span().end());
        Self {
            expression,
            span,
            authorization,
        }
    }
}

/// Candidate and source evidence for one explicit generic direct call.
///
/// The call node itself owns the runtime arguments. This companion keeps the
/// generic application, lookup result, and already-validated argument labels
/// together while prechecking crosses into candidate-specific telescope
/// inference. Complete call extent and authorization remain in the adjacent
/// [`DirectCallSyntax`] record.
struct ExplicitGenericCallSource<'syntax, 'candidate> {
    application: &'syntax GenericApplicationExpressionSyntax,
    spelling: Cow<'syntax, str>,
    source_span: Span,
    candidates: &'candidate [LookupCandidate],
    written_arguments: &'syntax ValidatedWrittenArguments,
}

/// Exact direct module member selected for a type-expression use.
struct QualifiedTypeMemberSelection {
    module: ModuleID,
    module_spelling: String,
    declaration: DeclRef,
}

/// Builds the focused diagnostic shared by every unique callable path.
///
/// Argument matching itself remains pure and diagnostic-free. This translation
/// runs only after call selection proves that one candidate-specific label
/// failure owns the source-level diagnostic.
///
fn focused_argument_label_mismatch_diagnostic(failure: &ArgumentMatchFailure) -> Diagnostic {
    match failure {
        ArgumentMatchFailure::MissingLabel {
            argument_span,
            expected_label,
            ..
        } => Diagnostic::new(
            Severity::Error,
            format!("missing argument label `{expected_label}`"),
            Label::new(
                *argument_span,
                format!("this argument must be labeled `{expected_label}`"),
            ),
        ),
        ArgumentMatchFailure::UnexpectedLabel {
            label_span,
            spelling,
            context,
            ..
        } => Diagnostic::new(
            Severity::Error,
            format!("unexpected argument label `{spelling}`"),
            Label::new(
                *label_span,
                match context {
                    UnexpectedLabelContext::PositionalParameter => {
                        "this parameter is positional".to_owned()
                    }
                    UnexpectedLabelContext::RequiredLabel(expected) => {
                        format!("this argument must use label `{expected}`")
                    }
                    UnexpectedLabelContext::NoRemainingParameter => {
                        "no remaining parameter accepts this label".to_owned()
                    }
                },
            ),
        ),
        ArgumentMatchFailure::OutOfOrderLabel {
            label_span,
            spelling,
            expected_label,
            ..
        } => Diagnostic::new(
            Severity::Error,
            "argument labels are out of declaration order",
            Label::new(
                *label_span,
                expected_label.as_ref().map_or_else(
                    || format!("label `{spelling}` appears after its parameter position"),
                    |expected| {
                        format!("label `{spelling}` appears before required label `{expected}`")
                    },
                ),
            ),
        ),
        ArgumentMatchFailure::MissingInoutMarker { argument_span, .. } => Diagnostic::new(
            Severity::Error,
            "missing `inout` argument marker",
            Label::new(
                *argument_span,
                "this argument must be written with an explicit `inout` marker",
            ),
        ),
        ArgumentMatchFailure::UnexpectedInoutMarker { marker_span, .. } => Diagnostic::new(
            Severity::Error,
            "unexpected `inout` argument marker",
            Label::new(*marker_span, "the selected parameter uses value passing"),
        ),
        ArgumentMatchFailure::TooFewArguments { .. }
        | ArgumentMatchFailure::TooManyArguments { .. } => {
            unreachable!("arity mismatches retain their dedicated call diagnostic")
        }
    }
}

/// Result of interpreting one raw same-name bucket as an overload set.
///
/// Validation can be temporarily deferred while the containing namespace fact
/// is computing callable signatures. Consumers that require one declaration
/// retain their diagnostic in that fact until duplicate-signature validation
/// decides whether the use has independent meaning.
enum OverloadCandidateValidation {
    Valid(Box<[LookupCandidate]>),
    Invalid,
    Deferred,
}

struct DeferredOverloadDiagnostic {
    candidate_contents: Box<[DeclContentID]>,
    diagnostic: Diagnostic,
}

/// Authenticated Core outcome vocabulary used while sealing scalar signatures.
///
/// Exact nominal and case identities survive into HIR through `evidence`.
/// The checked error type and Result template identity are retained here only
/// while comparing source signatures; later phases must consume the captured
/// identities rather than repeating Core lookup.
#[derive(Clone, Copy)]
struct AuthenticatedScalarOutcomeVocabulary {
    evidence: ScalarBoundaryOutcomeEvidence,
    result_enum: EnumID,
    error_type: CheckedTypeTerm,
}

struct ActiveRedeclarationValidation {
    scope: ScopeID,
    deferred_overload_diagnostics: Vec<DeferredOverloadDiagnostic>,
}

/// Structural membership facts for one same-name declaration bucket.
///
/// Ordinary callables may overload one another, while authenticated foreign
/// byte-region operations form one separate compiler-owned bucket whose
/// members are selected by exact source identity. Mixing those categories
/// would make ordinary lookup see privileged non-callable declarations, so it
/// is rejected with the same declaration-site policy as every other
/// structurally invalid same-name group.
#[derive(Default)]
struct RedeclarationGroupShape {
    count: usize,
    has_non_overload_member: bool,
    has_region_operation: bool,
    has_non_region_member: bool,
}

impl RedeclarationGroupShape {
    fn add(&mut self, ordinary_callable: bool, region_operation: bool) {
        self.count += 1;
        self.has_non_overload_member |= !ordinary_callable && !region_operation;
        self.has_region_operation |= region_operation;
        self.has_non_region_member |= !region_operation;
    }

    fn is_structurally_invalid(&self) -> bool {
        self.count > 1
            && (self.has_non_overload_member
                || (self.has_region_operation && self.has_non_region_member))
    }
}

struct SemanticChecker<'syntax> {
    /// Request-wide target evidence used by every target-dependent check.
    target_description: TargetDescription,
    /// Owner shared by every semantic store and identity in this revision.
    program: SemanticProgramID,
    /// Preallocated module identities shared by scopes, provenance, and HIR.
    module_layout: SemanticModuleLayout,
    /// Shared module-level visibility selected from every lexical scope owner.
    module_provider_closures: ModuleProviderClosureStore,
    /// Canonical direct imports resolved before provider closures are sealed.
    module_imports: CheckedModuleImportGraph,
    /// Sole owner of canonical source-facing nominal type names.
    type_presentation: NominalTypePresentation,
    types: TypeStore,
    /// Successful source type resolutions retained for downstream gates.
    ///
    /// The list is append-only during checking. Duplicate occurrences can
    /// arise when a demand-driven query revisits the same source expression;
    /// each consumer chooses the semantic diagnostic unit appropriate to its
    /// boundary rather than changing this lossless source inventory.
    checked_type_expressions: Vec<CheckedTypeExpressionOccurrence>,
    solver: solver::Solver,
    declarations: DeclarationIndex,
    enums: EnumStore,
    structs: StructStore,
    /// Syntax-backed metadata shells consumed by the eager sealing phase.
    operator_metadata_indexer: Option<OperatorMetadataIndexer<'syntax>>,
    /// Validated metadata available to later signature and protocol checks.
    operator_metadata: Option<OperatorMetadataStore>,
    protocols: ProtocolStore,
    semantic_database: SemanticDatabase,
    compile_time_terms: CompileTimeTermStore,
    /// Complete source-backed kernel knowledge established before indexing.
    checked_kernel: Option<CheckedKernel>,
    /// Complete authenticated Core type knowledge bound before ordinary type use.
    checked_core: CheckedCoreRegistry,
    /// Authenticated explicit integer crossings from Core, C, and POSIX.
    scalar_boundary_operations: CheckedScalarBoundaryRegistry,
    /// Complete authenticated observations over the permanent Core String type.
    string_operations: CheckedStringOperationRegistry,
    /// Active trusted-component type signatures that may name Lace `Int` as `builtin(Int)`.
    ///
    /// C's own `Int` shadows the language integer inside the C component. The
    /// compiler-owned scalar contract therefore needs one contextual escape
    /// hatch, including recursively nested occurrences such as
    /// `Core.Result<builtin(Int), Error>`. A depth counter scopes that spelling
    /// to structurally authenticated bodyless claims; ordinary source type
    /// resolution never observes this authority.
    scalar_claim_builtin_type_depth: usize,
    /// Complete target-type knowledge published only after component authentication.
    target_facilities: CheckedTargetFacilityRegistry,
    /// Foreign declarations published only after their whole batch validates.
    foreign_functions: ForeignFunctionStore,
    /// Compiler-bound prelude identities available to source elaboration.
    ///
    /// Role validation precedes implementation and function checking. Keeping
    /// the result on the checker lets coercion use exact declaration identity
    /// without reaching forward to the not-yet-assembled `CheckedPrelude`.
    compiler_prelude_roles: Option<CompilerPreludeRoles>,
    /// Validated concrete conversion knowledge at each demanded provider use site.
    ///
    /// Every conformance-bearing visibility context is built after all
    /// shape-only templates and before any function body. The full context key
    /// prevents equal lexical shapes in sibling modules from sharing graphs.
    implicit_conversion_graphs: HashMap<ProviderVisibilityContext, ImplicitConversionGraph>,
    /// Canonical provider sets whose conversion cycle diagnostic was emitted.
    ///
    /// Several lexical contexts can expose the same module-root or enclosing
    /// cycle. Quarantine remains context-relative, while this set gives the
    /// declaration error exactly one deterministic diagnostic owner.
    diagnosed_implicit_conversion_cycles: HashSet<Box<[DeclRef]>>,
    /// Normalized direct-conversion goals active on the checker call stack.
    ///
    /// The stack is shared across nested conversion work but is restored before
    /// any speculative candidate returns, so re-entry is detected without
    /// leaking candidate-local state into a later probe.
    implicit_conversion_search: ImplicitConversionSearchSession,
    /// Namespace facts whose callable signatures are currently being computed.
    ///
    /// A signature may itself mention a same-name function bucket. Such a use
    /// cannot demand the containing validation fact recursively, so its
    /// diagnostic waits here until that fact has classified canonical
    /// duplicate signatures.
    active_redeclaration_validations: Vec<ActiveRedeclarationValidation>,
    /// Conversion templates whose direct requirement body is being checked.
    ///
    /// Shape-only templates intentionally precede bodies. This stack prevents
    /// a generic conversion member from using that same template as evidence
    /// for its own result before the member has become valid knowledge.
    active_implicit_conversion_providers: Vec<DeclRef>,
    indexed_aliases: Vec<IndexedAlias<'syntax>>,
    indexed_enums: Vec<IndexedEnum<'syntax>>,
    indexed_structs: Vec<IndexedStruct<'syntax>>,
    /// Struct identities whose signature queries are valid semantic roots.
    ///
    /// Structural and redeclaration failures are deliberately absent. The
    /// whole-program closure queries use this list to record exact signature
    /// dependencies without starting new checks for already-invalid structs.
    ///
    struct_signature_roots: Vec<StructID>,
    indexed_functions: Vec<IndexedFunction<'syntax>>,
    indexed_interfaces: Vec<IndexedInterface<'syntax>>,
    indexed_requirements: Vec<IndexedRequirement<'syntax>>,
    indexed_implementations: Vec<IndexedImplementation<'syntax>>,
    indexed_imports: Vec<IndexedImport<'syntax>>,
    /// Module-root foreign occurrences reserved for atomic semantic admission.
    indexed_foreign_functions: Vec<IndexedForeignFunction<'syntax>>,
    /// Whether discovery rejected a foreign occurrence that cannot join the batch.
    ///
    /// Invalid nested or prelude syntax is diagnosed at its actual expansion
    /// site and deliberately not retained as a draft. This poison bit prevents
    /// the healthy occurrences from being committed as a misleading partial
    /// namespace after that rejected occurrence has been discarded.
    invalid_foreign_placement: bool,
    /// Stable syntax identity for each leaf stored-field occurrence.
    ///
    /// One literate definition may be expanded into more than one owner. Its
    /// field syntax is still one source occurrence even though each expansion
    /// receives a distinct owner-qualified [`FieldID`].
    ///
    indexed_stored_field_syntaxes: HashMap<(ModuleID, Span), SyntaxID>,
    /// Stable syntax identity for each enum-case leaf occurrence.
    indexed_enum_case_syntaxes: HashMap<(ModuleID, Span), SyntaxID>,
    /// Source declarations already indexed or rejected during discovery.
    ///
    /// Literate traversal may present the same syntax occurrence through more
    /// than one path. Claiming its span makes indexing and staging diagnostics
    /// both obey a one-occurrence rule.
    claimed_declaration_spans: HashSet<(ModuleID, Span)>,
    diagnostics: Vec<Diagnostic>,
    declaration_scrap_references: &'syntax [ParsedDeclarationScrapReference],
    enum_body_scrap_references: &'syntax [ParsedEnumBodyScrapReference],
    struct_body_scrap_references: &'syntax [ParsedStructBodyScrapReference],
    statement_scrap_references: &'syntax [ParsedStatementScrapReference],
}

/// One source statement withheld from HIR until its root has solved.
enum CheckedStatementDraft {
    Expression {
        owner: solver::InferenceDraftOwner,
        span: Span,
        expression: CheckedExpressionDraft,
    },
    Binding(CheckedBindingStatementDraft),
    Assignment(CheckedAssignmentStatementDraft),
    Conditional {
        owner: solver::InferenceDraftOwner,
        span: Span,
        arms: Vec<CheckedConditionalArmDraft>,
        else_block: Option<HIRBlock>,
    },
    Match(enum_matching::CheckedMatchStatementDraft),
    While(while_checking::CheckedWhileStatementDraft),
    Return {
        owner: solver::InferenceDraftOwner,
        span: Span,
        expression: CheckedExpressionDraft,
        target: HIRControlTransferTargetID,
    },
    ScrapReference {
        owner: solver::InferenceDraftOwner,
        reference: HIRStatementScrapReference,
    },
}

/// One condition-bearing arm retained until its statement inference root solves.
///
/// The nested body contains only durable HIR produced by child statement roots.
/// Its condition remains a draft because contextual conversion to `Bool`
/// belongs to the surrounding conditional statement root.
struct CheckedConditionalArmDraft {
    span: Span,
    condition: CheckedExpressionDraft,
    body: HIRBlock,
}

impl CheckedStatementDraft {
    /// Returns durable typed recovery for named pattern leaves in source order.
    fn named_binding_recovery_types(&self) -> Vec<CheckedTypeTerm> {
        match self {
            Self::Binding(binding) => binding.named_recovery_types(),
            Self::Expression { .. }
            | Self::Assignment(_)
            | Self::Conditional { .. }
            | Self::Match(_)
            | Self::While(_)
            | Self::Return { .. }
            | Self::ScrapReference { .. } => Vec::new(),
        }
    }

    fn zonk(
        self,
        checker: &SemanticChecker<'_>,
        solved: &SolvedInferenceRoot,
    ) -> Result<HIRStatement, solver::SolverError> {
        Ok(match self {
            Self::Expression {
                owner,
                span,
                expression,
            } => {
                checker.solver.validate_draft_owner(solved, owner)?;
                let expression = expression.zonk(checker, solved)?;
                let control_flow_summary = checker.summarize_expression_control_flow(&expression);
                HIRStatement::Expression(HIRExpressionStatement {
                    span,
                    expression,
                    control_flow_summary,
                })
            }
            Self::Binding(binding) => HIRStatement::Binding(binding.zonk(checker, solved)?),
            Self::Assignment(assignment) => {
                HIRStatement::Assignment(assignment.zonk(checker, solved)?)
            }
            Self::Conditional {
                owner,
                span,
                arms,
                else_block,
            } => {
                checker.solver.validate_draft_owner(solved, owner)?;
                let arms = arms
                    .into_iter()
                    .map(|arm| {
                        Ok(HIRConditionalArm {
                            span: arm.span,
                            condition: arm.condition.zonk(checker, solved)?,
                            body: arm.body,
                        })
                    })
                    .collect::<Result<Vec<_>, solver::SolverError>>()?;

                // Fold the false path from right to left. An omitted `else`
                // contributes the source-visible all-false continuation; a
                // written final block contributes its own complete outcomes.
                let control_flow_summary = arms.iter().rev().fold(
                    else_block
                        .as_ref()
                        .map_or_else(HIRControlFlowSummary::normal, |block| {
                            block.control_flow_summary().clone()
                        }),
                    |remaining_false_path, arm| {
                        checker
                            .summarize_expression_control_flow(&arm.condition)
                            .then_alternatives([
                                arm.body.control_flow_summary(),
                                &remaining_false_path,
                            ])
                    },
                );
                HIRStatement::Conditional(HIRConditionalStatement {
                    span,
                    arms,
                    else_block,
                    control_flow_summary,
                })
            }
            Self::Match(statement) => HIRStatement::Match(statement.zonk(checker, solved)?),
            Self::While(loop_statement) => {
                HIRStatement::While(loop_statement.zonk(checker, solved)?)
            }
            Self::Return {
                owner,
                span,
                expression,
                target,
            } => {
                checker.solver.validate_draft_owner(solved, owner)?;
                let expression = expression.zonk(checker, solved)?;
                let control_flow_summary = checker
                    .summarize_expression_control_flow(&expression)
                    .then_transfer(HIRControlTransferKind::Return, target);
                HIRStatement::Return(HIRReturnStatement {
                    span,
                    expression,
                    target,
                    control_flow_summary,
                })
            }
            Self::ScrapReference { owner, reference } => {
                checker.solver.validate_draft_owner(solved, owner)?;
                HIRStatement::ScrapReference(reference)
            }
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SemanticDiagnosticCheckpoint {
    Phase(usize),
    Query {
        query: SemanticQuery,
        diagnostic_count: usize,
    },
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Creates a focused test checker without enum- or struct-body scrap references.
    ///
    #[cfg(test)]
    fn new(
        kernel: KernelSyntaxInput<'_>,
        declaration_scrap_references: &'syntax [ParsedDeclarationScrapReference],
        statement_scrap_references: &'syntax [ParsedStatementScrapReference],
    ) -> Self {
        let validated_kernel = kernel::ValidatedKernelSyntax::validate(kernel)
            .expect("a white-box checker requires an explicitly valid kernel input");
        let mut checker = Self::new_with_components(
            resolve_target(Target::Host),
            ParsedScrapSyntaxInput::new(
                declaration_scrap_references,
                &[],
                statement_scrap_references,
            ),
            false,
            &[],
        );
        checker
            .bootstrap_kernel(validated_kernel)
            .expect("a white-box checker requires valid kernel callable signatures");
        checker
    }

    /// Creates a semantic checker with every parsed literate grammar context.
    ///
    fn new_with_components(
        target_description: TargetDescription,
        scraps: ParsedScrapSyntaxInput<'syntax>,
        has_prelude: bool,
        environment_roles: &[EnvironmentModuleRole],
    ) -> Self {
        let program = SemanticProgramID::fresh();
        let module_layout =
            SemanticModuleLayout::new(program, has_prelude, environment_roles.iter().copied());
        let module_provider_closures = ModuleProviderClosureStore::from_layout(&module_layout);
        let module_imports = CheckedModuleImportGraph::empty(program);
        let type_presentation =
            NominalTypePresentation::new(program, module_layout.primary, module_layout.prelude);
        let types = TypeStore::new(program);
        let solver = solver::Solver::new(&types);
        let declarations = DeclarationIndex::new_with_module_layout(program, &module_layout);
        let enums = EnumStore::new(program);
        let structs = StructStore::new(program);
        let protocols = ProtocolStore::new(program);
        Self {
            target_description,
            program,
            module_layout,
            module_provider_closures,
            module_imports,
            type_presentation,
            types,
            checked_type_expressions: Vec::new(),
            solver,
            declarations,
            enums,
            structs,
            operator_metadata_indexer: Some(OperatorMetadataIndexer::new(program)),
            operator_metadata: None,
            protocols,
            semantic_database: SemanticDatabase::new(),
            compile_time_terms: CompileTimeTermStore::new(),
            checked_kernel: None,
            checked_core: CheckedCoreRegistry::empty(),
            scalar_boundary_operations: CheckedScalarBoundaryRegistry::empty(),
            string_operations: CheckedStringOperationRegistry::empty(),
            scalar_claim_builtin_type_depth: 0,
            target_facilities: CheckedTargetFacilityRegistry::empty(),
            foreign_functions: ForeignFunctionStore::new(program),
            compiler_prelude_roles: None,
            implicit_conversion_graphs: HashMap::new(),
            diagnosed_implicit_conversion_cycles: HashSet::new(),
            implicit_conversion_search: ImplicitConversionSearchSession::new(),
            active_redeclaration_validations: Vec::new(),
            active_implicit_conversion_providers: Vec::new(),
            indexed_aliases: Vec::new(),
            indexed_enums: Vec::new(),
            indexed_structs: Vec::new(),
            struct_signature_roots: Vec::new(),
            indexed_functions: Vec::new(),
            indexed_interfaces: Vec::new(),
            indexed_requirements: Vec::new(),
            indexed_implementations: Vec::new(),
            indexed_imports: Vec::new(),
            indexed_foreign_functions: Vec::new(),
            invalid_foreign_placement: false,
            indexed_stored_field_syntaxes: HashMap::new(),
            indexed_enum_case_syntaxes: HashMap::new(),
            claimed_declaration_spans: HashSet::new(),
            diagnostics: Vec::new(),
            declaration_scrap_references: scraps.declaration_references(),
            enum_body_scrap_references: scraps.enum_body_references(),
            struct_body_scrap_references: scraps.struct_body_references(),
            statement_scrap_references: scraps.statement_references(),
        }
    }

    /// Resolves and publishes a structurally authenticated kernel.
    ///
    /// Bootstrap has three visible phases. Authenticated primitive and
    /// structural declarations first enter checker-local state, giving exact
    /// source identity to every kernel type-level facility. Every intrinsic
    /// signature is then resolved and compared while callable declarations
    /// remain unbound. Only after that diagnostic gate do callable bindings and
    /// `CheckedKernel` become available. A failing checker discards all
    /// provisional bindings, so no partial kernel can escape in a published
    /// `CheckedProgram`.
    fn bootstrap_kernel(
        &mut self,
        validated: kernel::ValidatedKernelSyntax<'_>,
    ) -> Result<(), SemanticError> {
        assert!(
            self.checked_kernel.is_none(),
            "one semantic checker bootstraps its kernel exactly once"
        );
        let primitive_type_declarations = self.provision_kernel_primitive_declarations(&validated);
        let structural_type_declarations =
            self.provision_kernel_structural_type_declarations(&validated);
        let checked_intrinsic_claims = self.check_kernel_intrinsic_claims(&validated)?;
        let intrinsic_declarations =
            self.bind_kernel_intrinsic_declarations(checked_intrinsic_claims);
        self.checked_kernel = Some(CheckedKernel::new(
            self.program,
            validated.component_span(),
            self.declarations.kernel_scope(),
            primitive_type_declarations,
            structural_type_declarations,
            intrinsic_declarations,
        ));

        Ok(())
    }

    /// Provisionally binds canonical primitive types for signature resolution.
    fn provision_kernel_primitive_declarations(
        &mut self,
        validated: &kernel::ValidatedKernelSyntax<'_>,
    ) -> KernelPrimitiveTypeDeclarations {
        let declarations = std::array::from_fn(|index| {
            let role = KernelPrimitiveTypeRole::ALL[index];
            let claim = validated.claim(role);
            self.declarations
                .bind_kernel_primitive_type(claim, &self.types)
        });
        KernelPrimitiveTypeDeclarations::new(self.program, declarations)
    }

    /// Provisionally binds exact declarations for structural kernel families.
    fn provision_kernel_structural_type_declarations(
        &mut self,
        validated: &kernel::ValidatedKernelSyntax<'_>,
    ) -> KernelStructuralTypeDeclarations {
        let declarations = std::array::from_fn(|index| {
            let role = KernelStructuralTypeRole::ALL[index];
            let claim = validated.structural_type_claim(role);
            self.declarations.bind_kernel_structural_type(claim)
        });
        KernelStructuralTypeDeclarations::new(self.program, declarations)
    }

    /// Resolves every source signature before permitting any callable binding.
    fn check_kernel_intrinsic_claims<'kernel>(
        &mut self,
        validated: &kernel::ValidatedKernelSyntax<'kernel>,
    ) -> Result<
        [kernel::CheckedKernelIntrinsicClaim<'kernel>; KernelIntrinsic::ALL.len()],
        SemanticError,
    > {
        let mut checked_signatures = Vec::with_capacity(KernelIntrinsic::ALL.len());
        for intrinsic in KernelIntrinsic::ALL.iter().copied() {
            let claim = validated.intrinsic_claim(intrinsic);
            checked_signatures.push(self.check_kernel_intrinsic_signature(claim));
        }

        if !self.diagnostics.is_empty() {
            return Err(SemanticError {
                diagnostics: std::mem::take(&mut self.diagnostics),
            });
        }
        let checked_signatures: [CheckedKernelIntrinsicSignature; KernelIntrinsic::ALL.len()] =
            checked_signatures
                .try_into()
                .unwrap_or_else(|_| unreachable!("all intrinsic signatures were checked"));
        Ok(std::array::from_fn(|index| {
            let intrinsic = KernelIntrinsic::ALL[index];
            let claim = validated.intrinsic_claim(intrinsic);
            kernel::CheckedKernelIntrinsicClaim::new(
                self.program,
                claim,
                checked_signatures[index].clone(),
                &self.types,
            )
        }))
    }

    /// Binds a complete diagnostic-free callable inventory in role order.
    fn bind_kernel_intrinsic_declarations(
        &mut self,
        claims: [kernel::CheckedKernelIntrinsicClaim<'_>; KernelIntrinsic::ALL.len()],
    ) -> KernelIntrinsicDeclarations {
        let declarations = claims.map(|claim| self.declarations.bind_kernel_intrinsic(claim));
        KernelIntrinsicDeclarations::new(self.program, declarations)
    }

    /// Resolves one source signature and checks its identity-owned contract.
    ///
    /// Each signature owns an inference root so ordinary type-resolution
    /// diagnostics remain attached to its source boundary. Parameters and the
    /// result are resolved into retained source evidence while that root is
    /// active, then the root is closed before the evidence can be published.
    fn check_kernel_intrinsic_signature(
        &mut self,
        claim: kernel::ValidatedKernelIntrinsicClaim<'_>,
    ) -> CheckedKernelIntrinsicSignature {
        let intrinsic = claim.intrinsic();
        let declaration = claim.function_declaration();
        let role_span = claim.declaration().prefix().role().span();
        let signature_span = declaration.signature().span();
        let root = self
            .solver
            .begin_inference_root(
                &self.types,
                None,
                InferenceRootBoundary::Declaration(signature_span),
            )
            .expect("each kernel signature begins one independent inference root");
        let expected = intrinsic.signature();

        // Resolve each written slot through the now-populated kernel scope. A
        // poisoned term represents an ordinary source error such as an unknown
        // type; its helper suppresses the redundant derived role mismatch.
        let parameters = declaration
            .signature()
            .parameters()
            .parameters()
            .iter()
            .zip(expected.parameters())
            .enumerate()
            .map(|(ordinal, (written, expected))| {
                self.check_kernel_intrinsic_parameter(
                    &root, intrinsic, role_span, ordinal, written, *expected,
                )
            })
            .collect::<Vec<_>>();
        let return_type = self.check_kernel_intrinsic_result(
            &root,
            intrinsic,
            role_span,
            declaration.signature().return_type().type_expression(),
            expected.return_type_role(),
        );

        // Build the evidence before closing the root because resolution and
        // diagnostic buffering require its active permission. Closure then
        // proves that no deferred inference escaped. Any error diagnostics keep
        // the surrounding bootstrap from publishing this transient evidence.
        let checked = CheckedKernelIntrinsicSignature::new(parameters, return_type);
        self.close_kernel_intrinsic_signature_root(signature_span, root);
        checked
    }

    /// Resolves and compares one parameter while retaining source labels.
    fn check_kernel_intrinsic_parameter(
        &mut self,
        root: &ActiveInferenceRoot,
        intrinsic: KernelIntrinsic,
        role_span: Span,
        ordinal: usize,
        written: &ParameterSyntax,
        expected: KernelIntrinsicParameterContract,
    ) -> CheckedKernelIntrinsicParameter {
        if let Some(PassingModeSyntax::Inout(marker)) = written.passing_mode() {
            self.emit_inference_diagnostic(
                root,
                Diagnostic::new(
                    Severity::Error,
                    "compiler-kernel functions cannot use `inout` parameters",
                    Label::new(
                        marker.span(),
                        "kernel callable contracts currently require value parameters",
                    ),
                ),
            );
        }
        let type_expression = written
            .type_expression()
            .expect("structural kernel validation requires every parameter annotation");
        let checked_type = self.resolve_rigid_type_expression(
            root,
            type_expression,
            self.declarations.kernel_scope(),
            &[],
        );
        let expected_type = expected.type_role().checked_type(&self.types);

        // The unknown-type diagnostic that created an error term is the useful
        // root cause. Comparing that recovery term with Int32 would only add a
        // consequence of the same defect.
        if !checked_type.contains_error() && checked_type != expected_type {
            self.emit_inference_diagnostic(
                root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler-kernel role `{}` parameter {} must have type `{}`",
                        intrinsic.role_name(),
                        ordinal + 1,
                        expected.type_role().declaration_name()
                    ),
                    Label::new(
                        type_expression.span(),
                        format!(
                            "expected `{}` at this parameter slot",
                            expected.type_role().declaration_name()
                        ),
                    ),
                )
                .with_secondary_label(Label::new(
                    role_span,
                    "this role fixes the intrinsic callable signature",
                )),
            );
        }

        CheckedKernelIntrinsicParameter::new(
            written
                .external_label()
                .map(|label| label.text().to_owned()),
            checked_type,
        )
    }

    /// Resolves and compares the result slot of one intrinsic signature.
    fn check_kernel_intrinsic_result(
        &mut self,
        root: &ActiveInferenceRoot,
        intrinsic: KernelIntrinsic,
        role_span: Span,
        return_expression: &ExpressionSyntax,
        expected_role: KernelPrimitiveTypeRole,
    ) -> CheckedTypeTerm {
        let return_type = self.resolve_rigid_type_expression(
            root,
            return_expression,
            self.declarations.kernel_scope(),
            &[],
        );
        let expected_return = expected_role.checked_type(&self.types);

        // As with parameters, a poisoned result already owns a precise source
        // diagnostic and must not cascade into a static-contract mismatch.
        if !return_type.contains_error() && return_type != expected_return {
            self.emit_inference_diagnostic(
                root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "compiler-kernel role `{}` must return `{}`",
                        intrinsic.role_name(),
                        expected_role.declaration_name()
                    ),
                    Label::new(
                        return_expression.span(),
                        format!(
                            "expected `{}` as this intrinsic result",
                            expected_role.declaration_name()
                        ),
                    ),
                )
                .with_secondary_label(Label::new(
                    role_span,
                    "this role fixes the intrinsic callable signature",
                )),
            );
        }

        return_type
    }

    /// Closes one signature root and routes its buffered diagnostics.
    fn close_kernel_intrinsic_signature_root(
        &mut self,
        signature_span: Span,
        mut root: ActiveInferenceRoot,
    ) {
        match self.solver.solve_inference_root(&self.types, &mut root) {
            Ok(mut solved) => {
                self.solver
                    .validate_solved_root(&solved)
                    .expect("a kernel signature releases only solved checked types");
                let diagnostics = self
                    .solver
                    .finish_inference_root(&mut solved)
                    .expect("a solved kernel signature root finishes exactly once");
                self.route_inference_diagnostics(diagnostics);
            }
            Err(failure) => {
                let failed = self
                    .solver
                    .close_failed_inference_root(&mut root, failure)
                    .expect("a failed kernel signature root restores its exact parent");
                let (diagnostics, reason) = failed.into_parts();
                self.route_inference_diagnostics(diagnostics);
                self.diagnose_inference_root_failure(signature_span, reason);
            }
        }
    }

    fn specialization_context(&self) -> specialization::SpecializationContext<'_> {
        specialization::SpecializationContext::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        )
    }

    /// Constructs provider visibility from a checker-owned lexical scope.
    ///
    /// All semantic use-site scopes belong to an ordinary prelude, environment,
    /// or primary module. Kernel scopes deliberately have no provider closure.
    fn provider_visibility_context(&self, lexical_scope: ScopeID) -> ProviderVisibilityContext {
        self.try_provider_visibility_context(lexical_scope)
            .expect("an ordinary semantic use-site scope owns one provider closure")
    }

    /// Attempts to construct provider visibility while traversing scope parents.
    ///
    /// The compiler kernel is the parent of the prelude in the declaration
    /// graph, but it is not an ordinary provider. Recursive provider-sensitive
    /// analyses use this checked boundary to stop before entering kernel scope.
    fn try_provider_visibility_context(
        &self,
        lexical_scope: ScopeID,
    ) -> Option<ProviderVisibilityContext> {
        self.module_provider_closures
            .visibility_context(&self.declarations, lexical_scope)
    }

    /// Resolves one direct module namespace after same-module lexical shadows.
    ///
    /// Function parameters and other nested declarations belong to the same
    /// logical module and therefore shadow its imported namespace. A namespace
    /// at the module root, however, precedes inherited prelude declarations.
    /// Active sequential locals are checked by expression callers before this
    /// declaration-index boundary.
    pub(crate) fn visible_module_namespace(
        &self,
        starting_scope: ScopeID,
        name: &str,
    ) -> Option<ModuleID> {
        let owner = self.declarations.scope(starting_scope)?.owning_module();
        let imported = self.module_imports.visible_module(owner, name)?;
        let contributing_scope = match self.declarations.lookup(starting_scope, name) {
            NameLookup::NotFound => None,
            NameLookup::Unique(candidate) => Some(candidate.contributing_scope()),
            NameLookup::Overloaded(overloads) => overloads
                .candidates()
                .first()
                .map(|candidate| candidate.contributing_scope()),
        };
        let shadowed_within_owner = contributing_scope.is_some_and(|scope| {
            self.declarations
                .scope(scope)
                .is_some_and(|scope| scope.owning_module() == owner)
        });
        (!shadowed_within_owner).then_some(imported)
    }

    /// Looks up one declaration name in an exact imported module root.
    ///
    /// Callers must first resolve namespace visibility to a [`ModuleID`]. This
    /// operation then consumes that identity directly: it does not repeat name
    /// resolution, walk the target's prelude parent, or follow provider/import
    /// closures. Those restrictions are the semantic boundary between whole-
    /// module qualification and ordinary lexical lookup.
    fn lookup_direct_module_member(&self, module: ModuleID, name: &str) -> NameLookup {
        let scope = self
            .declarations
            .module_scope_for(module)
            .expect("every qualified module target has one declaration root");
        let lookup = self.declarations.lookup_exported_direct(scope, name);
        debug_assert!(match &lookup {
            NameLookup::NotFound => true,
            NameLookup::Unique(candidate) => candidate.contributing_scope() == scope,
            NameLookup::Overloaded(overloads) => overloads
                .candidates()
                .iter()
                .all(|candidate| candidate.contributing_scope() == scope),
        });
        lookup
    }

    fn diagnose_bare_module_namespace(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        identifier: &IdentifierExpressionSyntax,
        position: &str,
    ) {
        let name = identifier.name().text();
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!("module namespace `{name}` is not {position}"),
                Label::new(
                    identifier.span(),
                    "qualify a declaration inside this module namespace",
                ),
            ),
        );
    }

    pub(crate) fn diagnose_unsupported_module_value_member_access(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MemberAccessExpressionSyntax,
    ) {
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "module member values are not implemented yet",
                Label::new(
                    expression.member().span(),
                    "qualified types and direct function calls are supported, but this member is used as a value",
                ),
            ),
        );
    }

    /// Allocates one empty HIR presentation owner for every ordinary module.
    ///
    /// The vector is indexed by dense [`ModuleID`] ordinal. Kernel declarations
    /// deliberately have no ordinary HIR slot; prelude, environment, and primary
    /// modules each receive exactly one owner before any chunk is indexed.
    fn allocate_module_hir_owners(
        &self,
        environment_modules: &[EnvironmentModuleSyntaxInput<'syntax>],
    ) -> Vec<Option<HIRModule>> {
        let mut hir_modules = (0..self.module_layout.module_count())
            .map(|_| None)
            .collect::<Vec<_>>();
        let mut allocate = |module: ModuleID| {
            hir_modules[module.index()] = Some(HIRModule {
                module,
                nominal_enums: Vec::new(),
                nominal_structs: Vec::new(),
                target_carriers: Vec::new(),
                target_pointer_constructors: Vec::new(),
                compiler_operations: Vec::new(),
                foreign_functions: Vec::new(),
                declarations: Vec::new(),
            });
        };
        if let Some(prelude) = self.module_layout.prelude {
            allocate(prelude);
        }
        for (role, module) in &self.module_layout.environment {
            assert!(
                environment_modules
                    .iter()
                    .any(|input| input.role() == *role),
                "every allocated environment identity must retain input syntax",
            );
            allocate(*module);
        }
        allocate(self.module_layout.primary);
        hir_modules
    }

    /// Indexes all physical chunks into one logical module's root namespace.
    ///
    /// Each chunk remains a distinct provenance/provider path, but declarations
    /// share the module-owned scope and placement identity. This is the boundary
    /// that prevents source-file partitioning from changing semantic lookup.
    fn index_logical_module_chunks(
        &mut self,
        module: ModuleID,
        input: &LogicalModuleSyntaxInput<'syntax>,
    ) {
        self.index_module_chunks(module, input.chunks(), None);
    }

    /// Indexes typed physical parts into one shared internal namespace.
    ///
    /// Immediate bindings are marked as one range after a complete chunk has
    /// been indexed. The source-identity map registered first also covers
    /// declarations materialized by deferred validators. Together those paths
    /// avoid threading visibility through every declaration constructor.
    fn index_module_chunks(
        &mut self,
        module: ModuleID,
        chunks: &'syntax [ModuleSyntaxInput<'syntax>],
        environment_part_role: Option<EnvironmentModuleSourcePartRole>,
    ) {
        let declaration_scope = self
            .declarations
            .module_scope_for(module)
            .expect("every ordinary logical module owns one root scope");
        for chunk in chunks {
            if let Some(role) = environment_part_role {
                self.declarations
                    .register_environment_source_part(chunk.module().span().source_id(), role);
            }
            if environment_part_role == Some(EnvironmentModuleSourcePartRole::PrivateImplementation)
            {
                for declaration in chunk.module().declarations().iter().filter(|declaration| {
                    matches!(
                        declaration,
                        DeclarationSyntax::Implementation(_)
                            | DeclarationSyntax::Operator(_)
                            | DeclarationSyntax::PrecedenceGroup(_)
                    )
                }) {
                    self.emit_diagnostic(Diagnostic::new(
                        Severity::Error,
                        "private environment source cannot contribute provider declarations",
                        Label::new(
                            declaration.span(),
                            "move this declaration to the component's public interface",
                        ),
                    ));
                }
            }
            let metadata_provider = self.register_operator_metadata_provider(
                OperatorMetadataProviderSource::ModuleChunk {
                    module,
                    code_block_index: chunk.code_block_index(),
                    span: chunk.module().span(),
                },
            );
            let binding_start = self.declarations.binding_count();
            self.index_declarations_with_provider(
                module,
                declaration_scope,
                metadata_provider,
                chunk.code_block_index(),
                chunk.module().declarations(),
            );
            if let Some(role) = environment_part_role {
                self.declarations
                    .mark_environment_bindings_since(binding_start, role);
            }
        }
    }

    /// Resolves indexed import syntax and automatic policy into exact edges.
    ///
    /// Catalog membership, availability, and activation are tested in that
    /// order so each failed source request identifies the precise environment
    /// boundary. A known but unavailable target-dependent role is first
    /// distinguished from ordinary profile exclusion through this checker's
    /// request-wide target description. Only activated modules have `ModuleID`s
    /// and may contribute a successful edge. The resulting graph is sealed
    /// before any provider-sensitive subsystem, then used once to rebuild all
    /// transitive closures.
    fn resolve_module_imports(
        &mut self,
        known_environment_modules: &[KnownEnvironmentModule],
        available_environment_modules: &[EnvironmentModuleRole],
        automatic_environment_imports: &[EnvironmentModuleRole],
    ) {
        let available = available_environment_modules
            .iter()
            .copied()
            .collect::<HashSet<_>>();
        let mut contributions = Vec::new();
        let mut diagnosed_conflicts = HashSet::<(ModuleID, String)>::new();

        for indexed in self.indexed_imports.clone() {
            if Some(indexed.module) == self.module_layout.prelude {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "the compiler prelude cannot import environment modules",
                    Label::new(
                        indexed.syntax.import_token().span(),
                        "prelude dependencies must remain below optional environment layers",
                    ),
                ));
                continue;
            }

            let written_name = indexed.syntax.module_name().text();
            let Some(known) = known_environment_modules
                .iter()
                .find(|known| known.name().as_str() == written_name)
            else {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!("unknown module `{written_name}`"),
                    Label::new(
                        indexed.syntax.module_name().span(),
                        "no module with this name exists in the selected language environment",
                    ),
                ));
                continue;
            };
            if !available.contains(&known.role()) {
                if let Some(diagnostic) = modules::find_missing_target_capability_diagnostic(
                    self.target_description,
                    known,
                ) {
                    self.emit_diagnostic(Diagnostic::new(
                        Severity::Error,
                        diagnostic.message,
                        Label::new(
                            indexed.syntax.module_name().span(),
                            diagnostic.primary_label,
                        ),
                    ));
                    continue;
                }
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "module `{}` is unavailable in the selected environment",
                        known.name().as_str()
                    ),
                    Label::new(
                        indexed.syntax.module_name().span(),
                        "the environment knows this module, but the selected profile does not provide it",
                    ),
                ));
                continue;
            }
            let Some(imported) = self.module_layout.environment_id(known.role()) else {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "module `{}` is available but its source component is not active",
                        known.name().as_str()
                    ),
                    Label::new(
                        indexed.syntax.module_name().span(),
                        "the compiler environment must load this component before semantic checking",
                    ),
                ));
                continue;
            };
            self.import_namespace_conflicts_with_declaration(
                indexed.module,
                known.name(),
                Some(indexed.syntax.module_name().span()),
                &mut diagnosed_conflicts,
            );

            contributions.push(modules::ResolvedModuleImportContribution {
                importer: indexed.module,
                imported,
                module_name: known.name().clone(),
                provenance: CheckedModuleImportProvenance::Explicit {
                    origin: SourceSyntaxOrigin::new(
                        indexed.code_block_index,
                        indexed.syntax.span(),
                    ),
                    module_name_span: indexed.syntax.module_name().span(),
                },
            });
        }

        // The current compilation model has one primary source module. Profile
        // auto-import policy therefore contributes direct edges only there;
        // compiler-distributed modules state their dependencies explicitly.
        for role in automatic_environment_imports {
            let imported = self
                .module_layout
                .environment_id(*role)
                .expect("validated automatic-import policy targets an activated module");
            let known = known_environment_modules
                .iter()
                .find(|known| known.role() == *role)
                .expect("an activated automatic-import role belongs to the known catalog");
            self.import_namespace_conflicts_with_declaration(
                self.module_layout.primary,
                known.name(),
                None,
                &mut diagnosed_conflicts,
            );
            contributions.push(modules::ResolvedModuleImportContribution {
                importer: self.module_layout.primary,
                imported,
                module_name: known.name().clone(),
                provenance: CheckedModuleImportProvenance::Automatic { role: *role },
            });
        }

        self.module_imports =
            CheckedModuleImportGraph::from_contributions(self.program, contributions);
        self.module_provider_closures =
            ModuleProviderClosureStore::from_imports(&self.module_layout, &self.module_imports);
    }

    /// Diagnoses one same-root declaration competing with a module namespace.
    ///
    /// Repeated imports of the same exact target are provenance, not a second
    /// namespace declaration. The `(owner, name)` set therefore emits one root
    /// conflict while retaining the resolved edge as recovery knowledge.
    fn import_namespace_conflicts_with_declaration(
        &mut self,
        importer: ModuleID,
        module_name: &ModuleName,
        written_name_span: Option<Span>,
        diagnosed: &mut HashSet<(ModuleID, String)>,
    ) {
        let scope = self
            .declarations
            .module_scope_for(importer)
            .expect("every ordinary import owner has one module root scope");
        let candidate = match self.declarations.lookup_direct(scope, module_name.as_str()) {
            NameLookup::NotFound => return,
            NameLookup::Unique(candidate) => candidate,
            NameLookup::Overloaded(overloads) => overloads.candidates()[0],
        };
        let key = (importer, module_name.as_str().to_owned());
        if diagnosed.insert(key) {
            let declaration = self
                .declarations
                .binding_for_reference(candidate.declaration())
                .expect("a namespace collision candidate remains indexed");
            let declaration_id = self
                .declarations
                .content(candidate.declaration().content())
                .expect("a namespace collision candidate retains content")
                .binding();
            let declaration_span = declaration
                .name()
                .written_span()
                .or_else(|| {
                    self.declarations
                        .diagnostic_span_for_binding(declaration_id)
                })
                .expect("a source declaration collision retains an anchor");
            let message = format!(
                "module namespace `{}` conflicts with a declaration of the same name",
                module_name.as_str()
            );
            let diagnostic = if let Some(import_span) = written_name_span {
                Diagnostic::new(
                    Severity::Error,
                    message,
                    Label::new(import_span, "this import introduces the module namespace"),
                )
                .with_secondary_label(Label::new(
                    declaration_span,
                    "same-root declaration is here",
                ))
            } else {
                Diagnostic::new(
                    Severity::Error,
                    message,
                    Label::new(
                        declaration_span,
                        "this declaration conflicts with an automatically imported module",
                    ),
                )
                .with_note("the selected environment automatically imports this module into primary source")
            };
            self.emit_diagnostic(diagnostic);
        }
    }

    /// Seals operator projections and graphs for the shared module closures.
    ///
    /// Every provider has been indexed before this phase, so sealing admits
    /// forward references while diagnosing duplicates, unknown groups, and
    /// cycles before later semantic demand can become source-order dependent.
    fn seal_operator_metadata(&mut self) {
        let metadata_indexer = self
            .operator_metadata_indexer
            .take()
            .expect("operator metadata seals exactly once after indexing");
        match metadata_indexer.seal(&self.module_provider_closures, self.module_layout.primary) {
            Ok(store) => self.operator_metadata = Some(store),
            Err(diagnostics) => self.diagnostics.extend(diagnostics),
        }
    }

    /// Demands namespace validity for every declaration-owning root scope.
    ///
    /// Namespace checking precedes declaration-specific roots. It may demand
    /// canonical signatures and aliases, but a structural collision itself
    /// never depends on either declaration's completed semantic meaning.
    fn validate_declaration_namespaces(
        &mut self,
        has_prelude: bool,
        primary_scope: ScopeID,
    ) -> HashMap<ScopeID, RedeclarationValidation> {
        let mut namespace_scopes = Vec::new();
        if has_prelude {
            namespace_scopes.push(self.declarations.prelude_scope());
        }
        namespace_scopes.extend(self.module_layout.environment.iter().map(|(_, module)| {
            self.declarations
                .module_scope_for(*module)
                .expect("an environment module owns one root scope")
        }));
        namespace_scopes.push(primary_scope);
        for implementation in &self.indexed_implementations {
            if !namespace_scopes.contains(&implementation.member_scope) {
                namespace_scopes.push(implementation.member_scope);
            }
        }

        let mut validations = HashMap::new();
        for scope in namespace_scopes {
            let validation = self.query_redeclaration_validation(None, scope);
            validations.insert(scope, validation);
        }
        validations
    }

    /// Records valid enum definitions in their kind-local HIR inventories.
    fn check_enum_roots(
        &mut self,
        redeclaration_validations: &HashMap<ScopeID, RedeclarationValidation>,
        hir_modules: &mut [Option<HIRModule>],
    ) {
        for indexed in self.indexed_enums.clone() {
            if indexed.has_structural_error
                || self.redeclaration_is_invalid(redeclaration_validations, indexed.content)
            {
                continue;
            }
            let module = match indexed.placement {
                IndexedEnumPlacement::Prelude => self
                    .module_layout
                    .prelude
                    .expect("prelude enum placement requires a module identity"),
                IndexedEnumPlacement::Module(module) => module,
                IndexedEnumPlacement::Implementation => {
                    self.emit_diagnostic(Diagnostic::new(
                        Severity::Error,
                        "enum declarations inside implementations are not checked yet",
                        Label::new(
                            indexed.syntax.enum_token().span(),
                            "move this enum to module scope for the current prototype",
                        ),
                    ));
                    continue;
                }
            };
            self.query_enum_signature(None, indexed.enumeration);
            hir_modules[module.index()]
                .as_mut()
                .expect("enum placement requires one HIR owner")
                .nominal_enums
                .push(indexed.enumeration);
        }
    }

    /// Checks nominal struct roots and records module-owned HIR membership.
    ///
    /// Signatures resolve every field without recursing into layout, so all
    /// signature facts are demanded before runtime-materialization and copying
    /// closures. Unsupported implementation-local structs suppress those
    /// whole-inventory closures instead of publishing incomplete knowledge.
    fn check_struct_roots(
        &mut self,
        redeclaration_validations: &HashMap<ScopeID, RedeclarationValidation>,
        hir_modules: &mut [Option<HIRModule>],
    ) {
        let mut has_checked_struct = false;
        let mut struct_closures_are_available = true;
        for struct_index in 0..self.indexed_structs.len() {
            let indexed = self.indexed_structs[struct_index].clone();
            debug_assert!(self.declarations.binding(indexed.binding).is_some());
            if indexed.has_structural_error
                || self.redeclaration_is_invalid(redeclaration_validations, indexed.content)
            {
                struct_closures_are_available = false;
                continue;
            }
            if indexed.placement == IndexedStructPlacement::Implementation {
                struct_closures_are_available = false;
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "struct declarations inside implementations are not checked yet",
                    Label::new(
                        indexed.syntax.struct_token().span(),
                        "move this struct to module scope for the current prototype",
                    ),
                ));
                continue;
            }

            self.query_struct_signature(None, indexed.structure);
            self.struct_signature_roots.push(indexed.structure);
            match indexed.placement {
                IndexedStructPlacement::Prelude => hir_modules[self
                    .module_layout
                    .prelude
                    .expect("prelude struct placement requires a module identity")
                    .index()]
                .as_mut()
                .expect("prelude struct placement requires a prelude HIR owner")
                .nominal_structs
                .push(indexed.structure),
                IndexedStructPlacement::Module(module) => hir_modules[module.index()]
                    .as_mut()
                    .expect("module struct placement requires a HIR owner")
                    .nominal_structs
                    .push(indexed.structure),
                IndexedStructPlacement::Implementation => {
                    unreachable!("implementation structs stop at the capability boundary")
                }
            }
            has_checked_struct = true;
        }

        if has_checked_struct && struct_closures_are_available {
            self.query_struct_runtime_closure();
            self.query_struct_copyable_closure();
        }
    }

    /// Checks all valid module-level aliases independently of function bodies.
    fn check_alias_roots(
        &mut self,
        redeclaration_validations: &HashMap<ScopeID, RedeclarationValidation>,
    ) {
        for alias_index in 0..self.indexed_aliases.len() {
            let indexed_alias = self.indexed_aliases[alias_index];
            if self.redeclaration_is_invalid(redeclaration_validations, indexed_alias.content) {
                continue;
            }
            if indexed_alias.implementation.is_some() {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "alias declarations inside implementations are not checked yet",
                    Label::new(
                        indexed_alias.syntax.span(),
                        "implementation aliases require their enclosing rigid environment",
                    ),
                ));
                continue;
            }
            let declaration = self
                .declarations
                .reference_to_content(indexed_alias.content);
            self.query_alias_value(None, declaration);
        }
    }

    /// Checks protocol signatures whose namespace entries remain valid.
    fn check_protocol_roots(
        &mut self,
        redeclaration_validations: &HashMap<ScopeID, RedeclarationValidation>,
    ) {
        for interface_index in 0..self.indexed_interfaces.len() {
            let indexed_interface = &self.indexed_interfaces[interface_index];
            if self.redeclaration_is_invalid(
                redeclaration_validations,
                indexed_interface.generic_content,
            ) {
                continue;
            }
            self.query_protocol_signature(None, indexed_interface.constructor);
        }
    }

    /// Checks implementation signatures and conformance templates.
    ///
    /// Compiler-prelude roles have already been validated and installed before
    /// this phase, so conformance checking observes one complete semantic base.
    fn check_implementation_roots(&mut self) {
        for implementation_index in 0..self.indexed_implementations.len() {
            let implementation = self.indexed_implementations[implementation_index];
            let declaration = self
                .declarations
                .reference_to_content(implementation.exposed_content);
            self.query_implementation_signature(None, declaration);
            if implementation.syntax.conformance().is_some() {
                self.query_conformance_template(None, declaration);
            }
        }
    }

    /// Demands implicit-conversion graphs for every provider visibility root.
    ///
    /// Conversion cycles are declaration-graph errors, not discoveries to make
    /// while checking a coercion. Each ordinary module root selects its own
    /// shared provider closure; conformance-bearing nested scopes add the only
    /// permitted lexical overlays. Sibling modules are therefore validated
    /// independently even though all declarations share one checked program.
    fn check_implicit_conversion_roots(&mut self) {
        if self.compiler_prelude_roles.is_none() {
            return;
        }

        let mut scopes = self
            .module_provider_closures
            .iter()
            .map(|closure| {
                self.declarations
                    .module_scope_for(closure.owner())
                    .expect("every provider-closure owner has one module root")
            })
            .collect::<Vec<_>>();
        for implementation in &self.indexed_implementations {
            if implementation.syntax.conformance().is_none() {
                continue;
            }
            let binding = self
                .declarations
                .content(implementation.exposed_content)
                .expect("an indexed implementation retains exposed content")
                .binding();
            let scope = self
                .declarations
                .binding(binding)
                .expect("an indexed implementation retains its binding")
                .containing_scope();
            if !scopes.contains(&scope) {
                scopes.push(scope);
            }
        }
        for scope in scopes {
            self.query_implicit_conversion_graph(self.provider_visibility_context(scope));
        }
    }

    /// Checks function roots and appends each completed declaration to its HIR owner.
    fn check_function_roots(
        &mut self,
        redeclaration_validations: &HashMap<ScopeID, RedeclarationValidation>,
        hir_modules: &mut [Option<HIRModule>],
    ) {
        for function_index in 0..self.indexed_functions.len() {
            let indexed_function = self.indexed_functions[function_index];
            if self.redeclaration_is_invalid(
                redeclaration_validations,
                indexed_function.exposed_content,
            ) {
                continue;
            }
            let generic_signature = indexed_function.generic_content.map(|generic_content| {
                let declaration = self.declarations.reference_to_content(generic_content);
                self.query_generic_signature(None, declaration)
            });
            let Some(function) =
                self.query_checked_function(None, indexed_function.function_content)
            else {
                continue;
            };
            let declaration = if let Some(signature) = generic_signature {
                self.build_generic_hir(indexed_function, signature, function)
            } else {
                HIRDeclaration::Function(function)
            };

            match indexed_function.placement {
                IndexedFunctionPlacement::Prelude => hir_modules[self
                    .module_layout
                    .prelude
                    .expect("prelude function placement requires a module identity")
                    .index()]
                .as_mut()
                .expect("prelude function placement requires a prelude HIR owner")
                .declarations
                .push(declaration),
                IndexedFunctionPlacement::Module(module) => hir_modules[module.index()]
                    .as_mut()
                    .expect("module function placement requires a HIR owner")
                    .declarations
                    .push(declaration),
                IndexedFunctionPlacement::Implementation(_) => {}
            }
        }
    }

    /// Authenticates the classifier on the privileged `C.Ptr` binder.
    ///
    /// An omitted annotation receives ordinary `<T>`-means-`<T: Type>` sugar.
    /// A written annotation must resolve through the already authenticated
    /// kernel scope to the exact source-backed `Type` declaration. Matching the
    /// token text alone would let another declaration impersonate the kernel
    /// classifier before target facilities are published.
    /// Success returns the only capability accepted by pointer declaration
    /// binding. Failure reports the invalid written annotation without
    /// publishing any portion of the target-facility inventory.
    fn authenticate_target_pointer_parameter_classifier(
        &self,
        claim: target_facilities::StructurallyValidatedTargetPointerConstructorClaim<'syntax>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<target_facilities::AuthenticatedTargetPointerConstructorClaim<'syntax>> {
        let parameter = claim.parameter();
        let kernel = self
            .checked_kernel
            .expect("target authentication follows complete kernel bootstrap");
        let kernel_primitives = kernel.primitive_type_declarations();
        let expected = kernel_primitives.declaration(KernelPrimitiveTypeRole::Type);
        let resolved_written_classifier = parameter.annotation().and_then(|annotation| {
            let ExpressionSyntax::Identifier(identifier) =
                annotation.expression().unparenthesized()
            else {
                return None;
            };
            match self
                .declarations
                .lookup(kernel.declaration_scope(), identifier.name().text())
            {
                NameLookup::Unique(candidate) => Some(candidate.declaration()),
                NameLookup::NotFound | NameLookup::Overloaded(_) => None,
            }
        });
        if let Some(authenticated) =
            claim.authenticate_parameter_classifier(resolved_written_classifier, kernel_primitives)
        {
            return Some(authenticated);
        }

        let annotation = parameter
            .annotation()
            .expect("omitted classifier sugar authenticates as kernel Type");
        let diagnostic = Diagnostic::new(
            Severity::Error,
            "target-pointer constructor parameter must be classified by `Type`",
            Label::new(
                annotation.span(),
                "this annotation does not resolve to the authenticated kernel `Type` declaration",
            ),
        );
        let diagnostic = match self.diagnostic_name_span_for_declaration(expected) {
            Some(span) => diagnostic.with_secondary_label(Label::new(
                span,
                "the authenticated kernel classifier is declared here",
            )),
            None => diagnostic,
        };
        diagnostics.push(diagnostic);
        None
    }

    // ## Authenticated C Byte-Region Operations
    //
    // Region constructors are compiler syntax embedded in the C component,
    // not first-class generic functions. They consequently cannot reuse
    // ordinary callable-signature checking without first granting precisely
    // the callable/value semantics that their contract excludes. They also
    // cannot trust source spelling: another declaration named `Array`, `Byte`,
    // or `ReadOnlyByteRegion` must not manufacture compiler authority.
    //
    // The structural target-facility pass therefore reserves each declaration
    // but proves only binder/parameter shape. This post-import gate checks the
    // remaining terms against exact program-owned declarations. Its successful
    // wrapper is the sole input accepted by the declaration binder.

    /// Authenticates one reserved Core-source-to-byte-region operation.
    fn authenticate_foreign_byte_region_operation_signature(
        &mut self,
        claim: target_facilities::StructurallyValidatedForeignByteRegionOperationClaim<'syntax>,
    ) -> Option<target_facilities::AuthenticatedForeignByteRegionOperationClaim<'syntax>> {
        let operation = claim.operation();
        let signature = claim.function_declaration().signature();
        let signature_scope = self
            .declarations
            .module_scope_for(claim.module())
            .expect("an authenticated C module retains its root scope");
        let diagnostic_count = self.diagnostics.len();
        let [source, start, count] = signature.parameters().parameters() else {
            unreachable!("structural authentication fixes byte-region parameter arity")
        };
        let source_type = source
            .type_expression()
            .expect("structural authentication requires the source annotation");
        match operation.source_kind() {
            ForeignByteRegionSourceKind::ByteArray => {
                let generic_parameter = &signature
                    .generic_parameters()
                    .expect("an Array operation retains its count binder")
                    .parameters()[0];
                let count_classifier = generic_parameter
                    .annotation()
                    .expect("structural authentication requires the count classifier");
                if !is_exact_builtin_lace_int_term(count_classifier.expression().unparenthesized())
                {
                    self.emit_diagnostic(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "foreign byte-region operation `{}` has the wrong count classifier",
                            operation.declaration_name(),
                        ),
                        Label::new(
                            count_classifier.span(),
                            "the compiler-owned count binder must be written `N: builtin(Int)`",
                        ),
                    ));
                }

                if !self.is_authenticated_core_byte_array_application(
                    source_type,
                    signature_scope,
                    generic_parameter.name().text(),
                ) {
                    let array = self
                        .checked_core
                        .array_constructor()
                        .expect("byte-region authentication requires activated Core.Array");
                    let byte = self
                        .checked_core
                        .byte_type()
                        .expect("byte-region authentication requires activated Core.Byte");
                    self.emit_diagnostic(
                        Diagnostic::new(
                            Severity::Error,
                            format!(
                                "foreign byte-region operation `{}` has the wrong source type",
                                operation.declaration_name(),
                            ),
                            Label::new(
                                source_type.span(),
                                "this must denote the authenticated `Core.Array<N, Core.Byte>` family",
                            ),
                        )
                        .with_secondary_label(Label::new(
                            array.name_span(),
                            "the authenticated Array family is declared here",
                        ))
                        .with_secondary_label(Label::new(
                            byte.name_span(),
                            "the authenticated Byte type is declared here",
                        )),
                    );
                }
            }
            ForeignByteRegionSourceKind::String => {
                let string = self
                    .checked_core
                    .string_type()
                    .expect("byte-region authentication requires activated Core.String");
                if !self.qualified_type_expression_selects(
                    source_type,
                    signature_scope,
                    string.module(),
                    string.declaration(),
                ) {
                    self.emit_diagnostic(
                        Diagnostic::new(
                            Severity::Error,
                            format!(
                                "foreign byte-region operation `{}` has the wrong source type",
                                operation.declaration_name(),
                            ),
                            Label::new(
                                source_type.span(),
                                "this must denote the authenticated `Core.String` type",
                            ),
                        )
                        .with_secondary_label(Label::new(
                            string.name_span(),
                            "the authenticated String type is declared here",
                        )),
                    );
                }
            }
        }

        for parameter in [start, count] {
            let annotation = parameter
                .type_expression()
                .expect("structural authentication requires each bounds annotation");
            if !is_exact_builtin_lace_int_term(annotation.unparenthesized()) {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "foreign byte-region operation `{}` has the wrong bounds type",
                        operation.declaration_name(),
                    ),
                    Label::new(
                        annotation.span(),
                        "region offsets and counts must use compiler-owned `builtin(Int)`",
                    ),
                ));
            }
        }

        let result_expression = signature.return_type().type_expression();
        let expected_result = self
            .target_facilities
            .byte_region_type(operation.result_kind())
            .expect("an available region operation follows provisional region-type binding")
            .id()
            .declaration();
        let selected_result = match result_expression.unparenthesized() {
            ExpressionSyntax::Identifier(identifier) => {
                match self
                    .declarations
                    .lookup(signature_scope, identifier.name().text())
                {
                    NameLookup::Unique(candidate) => Some(candidate.declaration()),
                    NameLookup::NotFound | NameLookup::Overloaded(_) => None,
                }
            }
            _ => None,
        };
        if selected_result != Some(expected_result) {
            self.emit_diagnostic(
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "foreign byte-region operation `{}` has the wrong result type",
                        operation.declaration_name(),
                    ),
                    Label::new(
                        result_expression.span(),
                        format!(
                            "this must denote the authenticated `{}` capability",
                            operation.result_kind().qualified_name(),
                        ),
                    ),
                )
                .with_secondary_label(Label::new(
                    self.diagnostic_name_span_for_declaration(expected_result)
                        .expect("an authenticated region type retains its name span"),
                    "the authenticated capability type is declared here",
                )),
            );
        }

        (self.diagnostics.len() == diagnostic_count).then(|| claim.authenticate())
    }

    /// Proves the exact Core family, count binder, and Byte argument of a source.
    fn is_authenticated_core_byte_array_application(
        &self,
        expression: &ExpressionSyntax,
        signature_scope: ScopeID,
        count_parameter_name: &str,
    ) -> bool {
        let ExpressionSyntax::GenericApplication(application) = expression.unparenthesized() else {
            return false;
        };
        let [count, element] = application.arguments() else {
            return false;
        };
        let ExpressionSyntax::Identifier(count) = count.unparenthesized() else {
            return false;
        };
        if count.name().text() != count_parameter_name {
            return false;
        }

        let array = self
            .checked_core
            .array_constructor()
            .expect("byte-region authentication requires activated Core.Array");
        let byte = self
            .checked_core
            .byte_type()
            .expect("byte-region authentication requires activated Core.Byte");
        self.qualified_type_expression_selects(
            application.base(),
            signature_scope,
            array.module(),
            array.declaration(),
        ) && self.qualified_type_expression_selects(
            element,
            signature_scope,
            byte.module(),
            byte.declaration(),
        )
    }

    /// Selects an exact direct module member without granting spelling authority.
    fn qualified_type_expression_selects(
        &self,
        expression: &ExpressionSyntax,
        signature_scope: ScopeID,
        expected_module: ModuleID,
        expected_declaration: DeclRef,
    ) -> bool {
        let ExpressionSyntax::MemberAccess(member) = expression.unparenthesized() else {
            return false;
        };
        let ExpressionSyntax::Identifier(base) = member.base().unparenthesized() else {
            return false;
        };
        let Some(module) = self.visible_module_namespace(signature_scope, base.name().text())
        else {
            return false;
        };
        if module != expected_module {
            return false;
        }
        matches!(
            self.lookup_direct_module_member(module, member.member().text()),
            NameLookup::Unique(candidate) if candidate.declaration() == expected_declaration
        )
    }

    /// Resolves and authenticates one source-backed target-operation signature.
    ///
    /// Carrier declarations are already bound when this phase runs, so the
    /// written `Int` annotations resolve through the same ordinary C-module
    /// scope that user declarations observe. The operation itself remains
    /// unpublished until every operation has passed this canonical identity
    /// check, preserving the target-facility transaction boundary.
    fn authenticate_target_operation_signature(
        &mut self,
        claim: target_facilities::StructurallyValidatedTargetOperationClaim<'syntax>,
    ) -> Option<target_facilities::AuthenticatedTargetOperationClaim<'syntax>> {
        let function = claim.function_declaration();
        let syntax = function.signature();
        let signature_scope = self
            .declarations
            .module_scope_for(claim.module())
            .expect("an authenticated target module retains its root scope");
        let diagnostic_count = self.diagnostics.len();
        let root = self
            .solver
            .begin_inference_root(
                &self.types,
                None,
                InferenceRootBoundary::Declaration(syntax.span()),
            )
            .expect("target-operation authentication begins one inference root");

        let parameters = syntax
            .parameters()
            .parameters()
            .iter()
            .map(|parameter| {
                let type_expression = parameter
                    .type_expression()
                    .expect("structural authentication requires explicit parameter types");

                CallableParameterSignature::new(
                    parameter
                        .external_label()
                        .map(|label| label.text().to_owned()),
                    canonical_parameter_passing_mode(parameter.passing_mode()),
                    self.resolve_rigid_type_expression(
                        &root,
                        type_expression,
                        signature_scope,
                        &[],
                    ),
                )
            })
            .collect::<Vec<_>>();
        let return_type = self.resolve_rigid_type_expression(
            &root,
            syntax.return_type().type_expression(),
            signature_scope,
            &[],
        );
        let signature = CallableSignature {
            parameters,
            effects: CallableEffects::SAFE,
            return_type,
            poisoned: false,
        };
        let signature = self.finish_declaration_inference(root, Some(syntax.span()), signature);
        if self.diagnostics.len() != diagnostic_count {
            return None;
        }

        let expected_parameter_type = self
            .target_facilities
            .carrier(TargetCarrier::CInt)
            .expect("C operation authentication follows complete carrier binding")
            .checked_type();
        let kernel_primitives = self
            .checked_kernel
            .expect("target-operation authentication follows complete kernel bootstrap")
            .primitive_type_declarations();
        let expected_return_type =
            kernel_primitives.checked_type(KernelPrimitiveTypeRole::Bool, &self.types);
        for (parameter, checked) in syntax
            .parameters()
            .parameters()
            .iter()
            .zip(signature.parameters())
        {
            if let Some(PassingModeSyntax::Inout(marker)) = parameter.passing_mode() {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "target operations cannot use `inout` parameters",
                    Label::new(
                        marker.span(),
                        "target ABI operations currently require value parameters",
                    ),
                ));
            }
            if checked.checked_type() != expected_parameter_type {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "target operation `C.equal` parameters must have type `C.Int`",
                    Label::new(
                        parameter
                            .type_expression()
                            .expect("structural authentication requires an annotation")
                            .span(),
                        "this annotation does not resolve to the authenticated `C.Int` carrier",
                    ),
                ));
            }
        }
        if signature.return_type() != expected_return_type {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "target operation `C.equal` must return kernel `Bool`",
                Label::new(
                    syntax.return_type().type_expression().span(),
                    "this result does not resolve to the authenticated kernel `Bool` type",
                ),
            ));
        }
        if self.diagnostics.len() != diagnostic_count {
            return None;
        }

        claim.authenticate_signature(
            signature,
            &self.target_facilities,
            kernel_primitives,
            &self.types,
        )
    }

    // ## Authenticated Scalar-Boundary Signatures
    //
    // Core and target components present these operations with different
    // declaration prefixes, but their type contract is one closed compiler
    // vocabulary. Both paths use ordinary callable signatures and type
    // resolution. The sole exception is the exact `builtin(Int)` component
    // term: C's own `Int` deliberately shadows Lace `Int`, so trusted
    // bodyless claims need one non-exported way to identify the latter.
    //
    // Recognizing that term here, after component provenance and structural
    // role validation, keeps it out of the language's general lookup rules.
    // Copied source and even near-miss spellings therefore remain ordinary
    // calls and cannot manufacture compiler authority.

    /// Resolves one trusted scalar-claim type term under the narrow component grammar.
    fn resolve_scalar_claim_type_expression(
        &mut self,
        root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        scope: ScopeID,
    ) -> CheckedTypeTerm {
        self.scalar_claim_builtin_type_depth += 1;
        let checked = self.resolve_rigid_type_expression(root, expression, scope, &[]);
        self.scalar_claim_builtin_type_depth -= 1;
        checked
    }

    /// Resolves and proves one bodyless `Core.String` observation.
    ///
    /// Structural validation has already fixed names, labels, and arity. This
    /// phase deliberately resolves every written type through the ordinary
    /// Core scope, then compares exact authenticated identities. A copied
    /// spelling cannot reach this point, and an alias is accepted only when it
    /// denotes the same canonical type.
    fn authenticate_core_string_operation_signature(
        &mut self,
        claim: string_literals::StructurallyValidatedCoreStringOperationClaim<'syntax>,
    ) -> Option<string_literals::AuthenticatedCoreStringOperationClaim<'syntax>> {
        let syntax = claim.declaration().signature();
        let scope = self
            .declarations
            .module_scope_for(claim.module())
            .expect("an authenticated Core module retains its root scope");
        let diagnostic_count = self.diagnostics.len();
        let root = self
            .solver
            .begin_inference_root(
                &self.types,
                None,
                InferenceRootBoundary::Declaration(syntax.span()),
            )
            .expect("Core String authentication begins one inference root");
        let parameters = syntax
            .parameters()
            .parameters()
            .iter()
            .map(|parameter| {
                let checked_type = self.resolve_scalar_claim_type_expression(
                    &root,
                    parameter
                        .type_expression()
                        .expect("structural authentication requires a type"),
                    scope,
                );
                CallableParameterSignature::new(
                    parameter
                        .external_label()
                        .map(|label| label.text().to_owned()),
                    canonical_parameter_passing_mode(parameter.passing_mode()),
                    checked_type,
                )
            })
            .collect();
        let return_type = self.resolve_scalar_claim_type_expression(
            &root,
            syntax.return_type().type_expression(),
            scope,
        );
        let signature = self.finish_declaration_inference(
            root,
            Some(syntax.span()),
            CallableSignature {
                parameters,
                effects: CallableEffects::SAFE,
                return_type,
                poisoned: false,
            },
        );
        if self.diagnostics.len() != diagnostic_count {
            return None;
        }

        let string = self
            .checked_core
            .string_type()
            .expect("String operation authentication follows Core type binding")
            .checked_type();
        let byte = self
            .checked_core
            .byte_type()
            .expect("String operation authentication follows Core type binding")
            .checked_type();
        let int = self
            .checked_kernel
            .expect("String operation authentication follows kernel bootstrap")
            .primitive_type_declarations()
            .checked_type(KernelPrimitiveTypeRole::Int, &self.types);
        let (expected_parameters, expected_result): (&[CheckedTypeTerm], CheckedTypeTerm) =
            match claim.operation() {
                StringOperation::UTF8CodeUnitCount => (&[string], int),
                StringOperation::UTF8CodeUnitAt => (&[string, int], byte),
            };
        for (parameter, expected) in signature.parameters().iter().zip(expected_parameters) {
            if parameter.passing_mode() != ParameterPassingMode::Value {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "Core String operations require value parameters",
                    Label::new(
                        syntax.parameters().span(),
                        "remove this parameter passing mode",
                    ),
                ));
            }
            if parameter.checked_type() != *expected {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "`{}` has the wrong parameter type",
                        claim.operation().qualified_name()
                    ),
                    Label::new(
                        syntax.parameters().span(),
                        "this type does not match the exact String operation contract",
                    ),
                ));
            }
        }
        if signature.return_type() != expected_result {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                format!(
                    "`{}` has the wrong result type",
                    claim.operation().qualified_name()
                ),
                Label::new(
                    syntax.return_type().type_expression().span(),
                    "this type does not match the exact String operation contract",
                ),
            ));
        }
        (self.diagnostics.len() == diagnostic_count)
            .then(|| claim.authenticate_signature(signature))
    }

    /// Authenticates one required Core enum name without trusting component shape.
    ///
    /// Target scalar claims can demand the outcome vocabulary even when Core's
    /// optional scalar-function family was absent. Missing, overloaded, and
    /// wrong-kind names are therefore component diagnostics, never internal
    /// invariants.
    fn authenticate_required_core_enum(
        &mut self,
        name: &str,
        demand_span: Span,
    ) -> Option<(EnumID, DeclRef)> {
        let module = self
            .module_layout
            .environment_id(EnvironmentModuleRole::Core)
            .expect("target scalar roles require an activated Core component");
        let declaration = match self.lookup_direct_module_member(module, name) {
            NameLookup::Unique(candidate) => candidate.declaration(),
            NameLookup::NotFound => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!("scalar conversions require `Core.{name}`"),
                    Label::new(
                        demand_span,
                        format!(
                            "this boundary family requires one direct Core enum named `{name}`"
                        ),
                    ),
                ));
                return None;
            }
            NameLookup::Overloaded(overloads) => {
                let first = overloads
                    .candidates()
                    .first()
                    .expect("an overload set is nonempty")
                    .declaration();
                let content = self
                    .declarations
                    .content(first.content())
                    .expect("a lookup candidate resolves");
                let span = self
                    .declarations
                    .declaration_span_for_binding(content.binding())
                    .unwrap_or(demand_span);
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!("scalar conversions require a unique `Core.{name}` enum"),
                    Label::new(span, "more than one direct Core declaration has this name"),
                ));
                return None;
            }
        };
        let Some(enumeration) = self.generic_enum_source(declaration).or_else(|| {
            let DeclContentKind::Enum(content) =
                self.declarations.content(declaration.content())?.kind()
            else {
                return None;
            };
            Some(content.enum_id())
        }) else {
            let content = self
                .declarations
                .content(declaration.content())
                .expect("a direct Core lookup candidate resolves");
            let span = self
                .declarations
                .declaration_span_for_binding(content.binding())
                .unwrap_or(demand_span);
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                format!("scalar conversions require `Core.{name}` to be an enum"),
                Label::new(
                    span,
                    "this declaration has the required name but the wrong kind",
                ),
            ));
            return None;
        };
        Some((enumeration, declaration))
    }

    /// Proves one checked result is the exact `Core.Result<Success, Error>` type.
    fn is_exact_scalar_result(
        &self,
        checked: CheckedTypeTerm,
        success: CheckedTypeTerm,
        error: CheckedTypeTerm,
        result_enum: EnumID,
    ) -> bool {
        let Some(TypeData::Enum(application)) = self.types.data(checked.type_id()) else {
            return false;
        };
        if application.enum_id() != result_enum {
            return false;
        }
        let Some(environment) = self
            .declarations
            .substitution_environment(application.declaration().substitutions())
        else {
            return false;
        };
        let [success_argument, error_argument] = environment.arguments() else {
            return false;
        };
        let argument_type = |argument: &CompileTimeNormalForm| match argument {
            CompileTimeNormalForm::Concrete(value) => value.as_type_value(),
            CompileTimeNormalForm::Neutral(_) | CompileTimeNormalForm::Poisoned { .. } => None,
        };
        argument_type(success_argument) == Some(success.type_id())
            && argument_type(error_argument) == Some(error.type_id())
    }

    /// Authenticates and captures Core's exact scalar-conversion outcome cases.
    fn authenticate_scalar_outcome_evidence(
        &mut self,
        demand_span: Span,
    ) -> Option<AuthenticatedScalarOutcomeVocabulary> {
        let result = self.authenticate_required_core_enum("Result", demand_span);
        let error = self.authenticate_required_core_enum("IntegerConversionError", demand_span);
        let (result_enum, result_declaration) = result?;
        let (error_enum, error_declaration) = error?;
        let result_generic = if self.generic_enum_source(result_declaration).is_some() {
            Some(self.query_generic_signature(None, result_declaration))
        } else {
            None
        };
        let error_content = self
            .declarations
            .content(error_declaration.content())
            .expect("an authenticated Core error declaration resolves");
        let direct_error_content = match error_content.kind() {
            DeclContentKind::Enum(content) => Some(*content),
            DeclContentKind::Generic(_) => None,
            _ => unreachable!("required Core enum authentication filters declaration kinds"),
        };
        let result_definition = self
            .enums
            .definition(result_enum)
            .expect("the required Result enum is completely indexed")
            .clone();
        let error_definition = self
            .enums
            .definition(error_enum)
            .expect("the required conversion-error enum is completely indexed")
            .clone();
        let result_signature = self.query_enum_signature(None, result_enum);
        let error_signature = self.query_enum_signature(None, error_enum);

        let case_named = |definition: &EnumDefinition, name: &str| {
            definition
                .cases()
                .iter()
                .find(|case| case.name() == name)
                .map(|case| case.id())
        };
        fn payload_for(
            signature: &EnumSignature,
            case: EnumCaseID,
        ) -> Option<&[EnumCasePayloadSlot]> {
            signature
                .cases()
                .iter()
                .find(|candidate| candidate.case() == case)
                .map(EnumCaseSignature::payload)
        }
        let success = case_named(&result_definition, "Success");
        let failure = case_named(&result_definition, "Failure");
        let below = case_named(&error_definition, "BelowMinimum");
        let above = case_named(&error_definition, "AboveMaximum");
        let result_parameters = result_generic
            .as_ref()
            .filter(|signature| signature.parameters().len() == 2)
            .map(|signature| signature.parameters());
        let expected_success = result_parameters.and_then(|parameters| parameters[0].type_term());
        let expected_failure = result_parameters.and_then(|parameters| parameters[1].type_term());
        let valid_result_inventory = result_definition.cases().len() == 2
            && success.is_some()
            && failure.is_some()
            && success
                .and_then(|case| payload_for(&result_signature, case))
                .is_some_and(|payload| {
                    payload.len() == 1
                        && payload[0].external_label().is_none()
                        && Some(payload[0].checked_type()) == expected_success
                })
            && failure
                .and_then(|case| payload_for(&result_signature, case))
                .is_some_and(|payload| {
                    payload.len() == 1
                        && payload[0].external_label().is_none()
                        && Some(payload[0].checked_type()) == expected_failure
                });
        let valid_error_inventory = direct_error_content.is_some()
            && error_definition.cases().len() == 2
            && below.is_some()
            && above.is_some()
            && below
                .and_then(|case| payload_for(&error_signature, case))
                .is_some_and(<[_]>::is_empty)
            && above
                .and_then(|case| payload_for(&error_signature, case))
                .is_some_and(<[_]>::is_empty);
        if !valid_result_inventory {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "`Core.Result` does not satisfy the scalar-conversion outcome contract",
                Label::new(
                    result_definition.span(),
                    "expected exactly `<Value, Error>` with unlabeled `Success(Value)` and `Failure(Error)` cases",
                ),
            ));
        }
        if !valid_error_inventory {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "`Core.IntegerConversionError` has the wrong case inventory",
                Label::new(
                    error_definition.span(),
                    "expected exactly payload-free `BelowMinimum` and `AboveMaximum` cases",
                ),
            ));
        }
        if !valid_result_inventory || !valid_error_inventory {
            return None;
        }

        let success = success.expect("validated Result retains Success");
        let failure = failure.expect("validated Result retains Failure");
        let below = below.expect("validated conversion error retains BelowMinimum");
        let above = above.expect("validated conversion error retains AboveMaximum");
        let [success_payload] =
            payload_for(&result_signature, success).expect("validated Success resolves")
        else {
            unreachable!("validated Success has exactly one payload")
        };
        let [failure_payload] =
            payload_for(&result_signature, failure).expect("validated Failure resolves")
        else {
            unreachable!("validated Failure has exactly one payload")
        };
        let evidence = ScalarBoundaryOutcomeEvidence::new(
            result_enum,
            success,
            success_payload.id(),
            failure,
            failure_payload.id(),
            error_enum,
            below,
            above,
        );
        let error_type = self
            .types
            .enum_type_for_declaration(error_enum, error_declaration)
            .expect("a validated direct Core error enum retains its canonical type");
        Some(AuthenticatedScalarOutcomeVocabulary {
            evidence,
            result_enum,
            error_type,
        })
    }

    /// Resolves and proves one bodyless Core scalar-boundary declaration.
    fn authenticate_core_scalar_boundary_signature(
        &mut self,
        claim: core::StructurallyValidatedCoreOperationClaim<'syntax>,
        outcome: AuthenticatedScalarOutcomeVocabulary,
    ) -> Option<core::AuthenticatedCoreOperationClaim<'syntax>> {
        let syntax = claim.declaration().signature();
        let scope = self
            .declarations
            .module_scope_for(claim.module())
            .expect("an authenticated Core module retains its root scope");
        let diagnostic_count = self.diagnostics.len();
        let root = self
            .solver
            .begin_inference_root(
                &self.types,
                None,
                InferenceRootBoundary::Declaration(syntax.span()),
            )
            .expect("Core scalar authentication begins one inference root");
        let parameter_syntax = &syntax.parameters().parameters()[0];
        let parameter_type = self.resolve_scalar_claim_type_expression(
            &root,
            parameter_syntax
                .type_expression()
                .expect("structural authentication requires a type"),
            scope,
        );
        let return_type = self.resolve_scalar_claim_type_expression(
            &root,
            syntax.return_type().type_expression(),
            scope,
        );
        let signature = CallableSignature {
            parameters: vec![CallableParameterSignature::new(
                None,
                canonical_parameter_passing_mode(parameter_syntax.passing_mode()),
                parameter_type,
            )],
            effects: CallableEffects::SAFE,
            return_type,
            poisoned: false,
        };
        let signature = self.finish_declaration_inference(root, Some(syntax.span()), signature);
        if self.diagnostics.len() != diagnostic_count {
            return None;
        }

        let kernel = self
            .checked_kernel
            .expect("Core operation authentication follows kernel bootstrap")
            .primitive_type_declarations();
        let byte = self
            .checked_core
            .byte_type()
            .expect("Core operation authentication follows Core type binding")
            .checked_type();
        let int32 = kernel.checked_type(KernelPrimitiveTypeRole::Int32, &self.types);
        let (expected_parameter, expected_success) = match claim.operation() {
            ScalarBoundaryOperation::CoreInt32FromByte => (byte, int32),
            ScalarBoundaryOperation::CoreByteFromInt32 => (int32, byte),
            ScalarBoundaryOperation::CoreInt32FromLaceInt => (
                kernel.checked_type(KernelPrimitiveTypeRole::Int, &self.types),
                int32,
            ),
            _ => unreachable!("Core authentication receives only Core-owned boundaries"),
        };
        let result_is_exact = if claim.operation().is_total() {
            signature.return_type() == expected_success
        } else {
            self.is_exact_scalar_result(
                signature.return_type(),
                expected_success,
                outcome.error_type,
                outcome.result_enum,
            )
        };
        if signature.parameters()[0].passing_mode() != ParameterPassingMode::Value {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "Core scalar-boundary operations require value parameters",
                Label::new(
                    parameter_syntax.span(),
                    "remove this parameter passing mode",
                ),
            ));
        }
        if signature.parameters()[0].checked_type() != expected_parameter {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                format!(
                    "`{}` has the wrong source type",
                    claim.operation().qualified_name()
                ),
                Label::new(
                    parameter_syntax
                        .type_expression()
                        .expect("structural authentication requires a type")
                        .span(),
                    "this type does not match the authenticated boundary source",
                ),
            ));
        }
        if !result_is_exact {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                format!(
                    "`{}` has the wrong result type",
                    claim.operation().qualified_name()
                ),
                Label::new(
                    syntax.return_type().type_expression().span(),
                    "this type does not match the authenticated boundary outcome",
                ),
            ));
        }
        (self.diagnostics.len() == diagnostic_count)
            .then(|| claim.authenticate_signature(signature))
    }

    /// Resolves and proves one C/POSIX scalar-boundary declaration.
    fn authenticate_target_scalar_boundary_signature(
        &mut self,
        claim: target_facilities::StructurallyValidatedTargetScalarBoundaryClaim<'syntax>,
        outcome: AuthenticatedScalarOutcomeVocabulary,
    ) -> Option<target_facilities::AuthenticatedTargetScalarBoundaryClaim<'syntax>> {
        let syntax = claim.function_declaration().signature();
        let scope = self
            .declarations
            .module_scope_for(claim.module())
            .expect("an authenticated target module retains its root scope");
        let diagnostic_count = self.diagnostics.len();
        let root = self
            .solver
            .begin_inference_root(
                &self.types,
                None,
                InferenceRootBoundary::Declaration(syntax.span()),
            )
            .expect("target scalar authentication begins one inference root");
        let parameter_syntax = &syntax.parameters().parameters()[0];
        let parameter_type = self.resolve_scalar_claim_type_expression(
            &root,
            parameter_syntax
                .type_expression()
                .expect("structural authentication requires a type"),
            scope,
        );
        let return_type = self.resolve_scalar_claim_type_expression(
            &root,
            syntax.return_type().type_expression(),
            scope,
        );
        let signature = CallableSignature {
            parameters: vec![CallableParameterSignature::new(
                None,
                canonical_parameter_passing_mode(parameter_syntax.passing_mode()),
                parameter_type,
            )],
            effects: CallableEffects::SAFE,
            return_type,
            poisoned: false,
        };
        let signature = self.finish_declaration_inference(root, Some(syntax.span()), signature);
        if self.diagnostics.len() != diagnostic_count {
            return None;
        }

        let lace_int = self
            .checked_kernel
            .expect("target scalar authentication follows kernel bootstrap")
            .primitive_type_declarations()
            .checked_type(KernelPrimitiveTypeRole::Int, &self.types);
        let carrier = |carrier| {
            self.target_facilities
                .carrier(carrier)
                .expect("target scalar authentication follows carrier binding")
                .checked_type()
        };
        let (expected_parameter, expected_success) = match claim.operation() {
            ScalarBoundaryOperation::CIntFromLaceInt => (lace_int, carrier(TargetCarrier::CInt)),
            ScalarBoundaryOperation::CLaceIntFromCInt => (carrier(TargetCarrier::CInt), lace_int),
            ScalarBoundaryOperation::CSizeFromLaceInt => (lace_int, carrier(TargetCarrier::CSize)),
            ScalarBoundaryOperation::CLaceIntFromCSize => (carrier(TargetCarrier::CSize), lace_int),
            ScalarBoundaryOperation::POSIXSSizeFromLaceInt => {
                (lace_int, carrier(TargetCarrier::POSIXSSize))
            }
            ScalarBoundaryOperation::POSIXLaceIntFromSSize => {
                (carrier(TargetCarrier::POSIXSSize), lace_int)
            }
            ScalarBoundaryOperation::CoreInt32FromByte
            | ScalarBoundaryOperation::CoreByteFromInt32
            | ScalarBoundaryOperation::CoreInt32FromLaceInt => {
                unreachable!("target authentication receives only target-owned boundaries")
            }
        };
        if signature.parameters()[0].passing_mode() != ParameterPassingMode::Value {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "scalar-boundary operations require value parameters",
                Label::new(
                    parameter_syntax.span(),
                    "remove this parameter passing mode",
                ),
            ));
        }
        if signature.parameters()[0].checked_type() != expected_parameter {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                format!(
                    "`{}` has the wrong source type",
                    claim.operation().qualified_name()
                ),
                Label::new(
                    parameter_syntax
                        .type_expression()
                        .expect("structural authentication requires a type")
                        .span(),
                    "this type does not match the authenticated boundary source",
                ),
            ));
        }
        if !self.is_exact_scalar_result(
            signature.return_type(),
            expected_success,
            outcome.error_type,
            outcome.result_enum,
        ) {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                format!(
                    "`{}` has the wrong result type",
                    claim.operation().qualified_name()
                ),
                Label::new(
                    syntax.return_type().type_expression().span(),
                    "this type does not match `Core.Result` with the exact boundary destination",
                ),
            ));
        }
        (self.diagnostics.len() == diagnostic_count)
            .then(|| claim.authenticate_signature(signature))
    }

    /// Reserves source-valid compiler-known Core claims before ordinary indexing.
    ///
    /// Reservation prevents these source-shaped claims from also entering the
    /// ordinary declaration path. It grants no compiler-known meaning yet. The
    /// Array classifier contract still requires the completed Core and kernel
    /// declaration scopes, and Byte is published beside it only after that
    /// shared authentication boundary succeeds.
    fn reserve_core_type_claims(
        &mut self,
        environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    ) -> Result<Option<core::StructurallyValidatedCoreClaims<'syntax>>, SemanticError> {
        let claims = match core::validate_core_type_claims(environment_modules, &self.module_layout)
        {
            Ok(claims) => claims,
            Err(diagnostics) => return Err(SemanticError { diagnostics }),
        };
        if let Some(claims) = &claims {
            for (module, span) in [
                (claims.array().module(), claims.array().declaration().span()),
                (claims.byte().module(), claims.byte().declaration().span()),
                (
                    claims.string().module(),
                    claims.string().declaration().span(),
                ),
            ] {
                let inserted = self.claimed_declaration_spans.insert((module, span));
                assert!(
                    inserted,
                    "each source-valid Core type claim is reserved once"
                );
            }
        }
        Ok(claims)
    }

    /// Authenticates and publishes the complete compiler-known Core type registry.
    ///
    /// Ordinary declaration indexing has made kernel `Int` and `Type` available
    /// by exact identity at this point. Only that evidence can turn the
    /// provenance-and-shape-validated Array claim into its structural identity.
    /// The exact Byte claim then receives its ordinary scalar term at the same
    /// all-or-nothing registry boundary.
    fn authenticate_and_bind_core_types(
        &mut self,
        claims: Option<core::StructurallyValidatedCoreClaims<'syntax>>,
        environment_modules: &[EnvironmentModuleSyntaxInput<'_>],
    ) -> Result<(), SemanticError> {
        if let Some(claims) = claims {
            let claim = claims.array();
            let core_scope = self
                .declarations
                .module_scope_for(claim.module())
                .expect("an activated Core component retains its root scope");
            let resolve_classifier = |parameter: &GenericParameterSyntax| {
                let annotation = parameter.annotation()?;
                let ExpressionSyntax::Identifier(identifier) =
                    annotation.expression().unparenthesized()
                else {
                    return None;
                };
                match self
                    .declarations
                    .lookup(core_scope, identifier.name().text())
                {
                    NameLookup::Unique(candidate) => Some(candidate.declaration()),
                    NameLookup::NotFound | NameLookup::Overloaded(_) => None,
                }
            };
            let parameters = claim.parameters();
            let count_classifier = resolve_classifier(&parameters[0]);
            let element_classifier = resolve_classifier(&parameters[1]);
            let kernel = self
                .checked_kernel
                .as_ref()
                .expect("Core authentication follows kernel bootstrap")
                .primitive_type_declarations();
            let Some(authenticated) =
                claim.authenticate_classifiers(count_classifier, element_classifier, kernel)
            else {
                let mismatched =
                    if count_classifier != Some(kernel.declaration(KernelPrimitiveTypeRole::Int)) {
                        &parameters[0]
                    } else {
                        &parameters[1]
                    };
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "Core.Array parameter classifiers must resolve to kernel `Int` and `Type`",
                    Label::new(
                        mismatched.span(),
                        "this classifier does not select the required kernel declaration",
                    ),
                ));
                return Err(SemanticError {
                    diagnostics: std::mem::take(&mut self.diagnostics),
                });
            };

            let constructor = self.declarations.bind_core_array_constructor(authenticated);
            match self.declarations.lookup_direct(core_scope, "Array") {
                NameLookup::Unique(candidate)
                    if candidate.declaration() == constructor.declaration() => {}
                NameLookup::Overloaded(overloads) => {
                    let conflicting = overloads
                        .candidates()
                        .iter()
                        .find(|candidate| candidate.declaration() != constructor.declaration())
                        .expect("an overloaded Core.Array bucket contains another declaration");
                    let conflict_span = self
                        .diagnostic_name_span_for_declaration(conflicting.declaration())
                        .expect("a conflicting Core declaration retains its name span");
                    self.emit_diagnostic(
                        Diagnostic::new(
                            Severity::Error,
                            "authenticated `Core.Array` conflicts with another Core declaration",
                            Label::new(
                                conflict_span,
                                "no other declaration may use this structural-family name",
                            ),
                        )
                        .with_secondary_label(Label::new(
                            authenticated.declaration().type_claim().name().span(),
                            "the authenticated structural claim is here",
                        )),
                    );
                    return Err(SemanticError {
                        diagnostics: std::mem::take(&mut self.diagnostics),
                    });
                }
                NameLookup::NotFound | NameLookup::Unique(_) => {
                    unreachable!(
                        "binding an authenticated Core.Array claim publishes its exact declaration"
                    )
                }
            }
            self.checked_core
                .insert_array(CheckedCoreArrayConstructor::from_validated(
                    constructor,
                    authenticated,
                ));

            let byte_claim = claims.byte().authenticate();
            let byte_type = self.types.intern_core_byte_type();
            let byte_declaration = self.declarations.bind_core_byte_type(byte_claim, byte_type);
            match self.declarations.lookup_direct(core_scope, "Byte") {
                NameLookup::Unique(candidate) if candidate.declaration() == byte_declaration => {}
                NameLookup::Overloaded(overloads) => {
                    let conflicting = overloads
                        .candidates()
                        .iter()
                        .find(|candidate| candidate.declaration() != byte_declaration)
                        .expect("an overloaded Core.Byte bucket contains another declaration");
                    let conflict_span = self
                        .diagnostic_name_span_for_declaration(conflicting.declaration())
                        .expect("a conflicting Core declaration retains its name span");
                    self.emit_diagnostic(
                        Diagnostic::new(
                            Severity::Error,
                            "authenticated `Core.Byte` conflicts with another Core declaration",
                            Label::new(
                                conflict_span,
                                "no other declaration may use this scalar-type name",
                            ),
                        )
                        .with_secondary_label(Label::new(
                            byte_claim.declaration().type_claim().name().span(),
                            "the authenticated scalar claim is here",
                        )),
                    );
                    return Err(SemanticError {
                        diagnostics: std::mem::take(&mut self.diagnostics),
                    });
                }
                NameLookup::NotFound | NameLookup::Unique(_) => {
                    unreachable!("binding authenticated Core.Byte publishes its exact declaration")
                }
            }
            self.checked_core
                .insert_byte(CheckedCoreByteType::from_validated(
                    byte_declaration,
                    byte_type,
                    byte_claim,
                ));

            let string_claim = claims.string().authenticate();
            let string_type = self.types.intern_core_string_type();
            let string_declaration = self
                .declarations
                .bind_core_string_type(string_claim, string_type);
            match self.declarations.lookup_direct(core_scope, "String") {
                NameLookup::Unique(candidate) if candidate.declaration() == string_declaration => {}
                NameLookup::Overloaded(overloads) => {
                    let conflicting = overloads
                        .candidates()
                        .iter()
                        .find(|candidate| candidate.declaration() != string_declaration)
                        .expect("an overloaded Core.String bucket contains another declaration");
                    let conflict_span = self
                        .diagnostic_name_span_for_declaration(conflicting.declaration())
                        .expect("a conflicting Core declaration retains its name span");
                    self.emit_diagnostic(
                        Diagnostic::new(
                            Severity::Error,
                            "authenticated `Core.String` conflicts with another Core declaration",
                            Label::new(
                                conflict_span,
                                "no other declaration may use this permanent type name",
                            ),
                        )
                        .with_secondary_label(Label::new(
                            string_claim.declaration().type_claim().name().span(),
                            "the authenticated String claim is here",
                        )),
                    );
                    return Err(SemanticError {
                        diagnostics: std::mem::take(&mut self.diagnostics),
                    });
                }
                NameLookup::NotFound | NameLookup::Unique(_) => {
                    unreachable!(
                        "binding authenticated Core.String publishes its exact declaration"
                    )
                }
            }
            self.checked_core
                .insert_string(CheckedCoreStringType::from_validated(
                    string_declaration,
                    string_type,
                    string_claim,
                ));
        }

        self.checked_core.assert_complete_for_activated_roles(
            environment_modules.iter().map(|module| module.role()),
        );
        Ok(())
    }

    /// Projects authenticated bare Core bindings under automatic policy.
    ///
    /// The projection reuses the Core binding in the primary root. A local
    /// collision is rejected before insertion, and no adjacent Core vocabulary
    /// is flattened through this deliberately closed type-projection seam.
    fn project_automatic_core_types(
        &mut self,
        primary_scope: ScopeID,
        automatic_environment_imports: &[EnvironmentModuleRole],
    ) -> Result<(), SemanticError> {
        if !automatic_environment_imports.contains(&EnvironmentModuleRole::Core) {
            return Ok(());
        }

        let array = self
            .checked_core
            .array_constructor()
            .expect("automatic Core policy follows complete Core authentication");
        let byte = self
            .checked_core
            .byte_type()
            .expect("automatic Core policy follows complete Core authentication");
        let string = self
            .checked_core
            .string_type()
            .expect("automatic Core policy follows complete Core authentication");
        let projections = [
            (
                "Array",
                "Core.Array",
                array.declaration(),
                array.name_span(),
                "structural family",
            ),
            (
                "Byte",
                "Core.Byte",
                byte.declaration(),
                byte.name_span(),
                "scalar type",
            ),
            (
                "String",
                "Core.String",
                string.declaration(),
                string.name_span(),
                "permanent value type",
            ),
        ];
        let mut has_collision = false;
        for &(name, qualified_name, _, role_span, role_description) in &projections {
            let existing = match self.declarations.lookup_direct(primary_scope, name) {
                NameLookup::NotFound => None,
                NameLookup::Unique(existing) => Some(existing.declaration()),
                NameLookup::Overloaded(overloads) => overloads
                    .candidates()
                    .first()
                    .map(|candidate| candidate.declaration()),
            };
            if let Some(existing) = existing {
                has_collision = true;
                let existing_span = self
                    .diagnostic_name_span_for_declaration(existing)
                    .expect("a primary source declaration retains a name span");
                self.emit_diagnostic(
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "primary declaration `{name}` conflicts with automatic `{qualified_name}`"
                        ),
                        Label::new(
                            existing_span,
                            format!("this declaration would hide {qualified_name}"),
                        ),
                    )
                    .with_secondary_label(Label::new(
                        role_span,
                        format!("the authenticated {role_description} is declared here"),
                    )),
                );
            }
        }
        if has_collision {
            return Err(SemanticError {
                diagnostics: std::mem::take(&mut self.diagnostics),
            });
        }

        for &(_, _, declaration, _, _) in &projections {
            let binding = self
                .declarations
                .content(declaration.content())
                .expect("an authenticated Core type content resolves")
                .binding();
            self.declarations
                .project_existing_binding(binding, primary_scope);
        }
        Ok(())
    }

    /// Checks all admitted logical modules under one atomic semantic owner.
    ///
    /// The orchestration order is an invariant:
    ///
    /// 1. validate and reserve Core and target claims without granting source
    ///    spellings authority;
    /// 2. allocate one HIR owner per logical module and provisionally bind
    ///    authenticated target types needed by later annotations;
    /// 3. index ordinary declarations, then authenticate and bind the complete
    ///    structural Array and scalar Byte registry;
    /// 4. resolve imports, canonically authenticate byte-region operations, and
    ///    project the existing Array and Byte bindings when automatic Core
    ///    policy requests those narrow unqualified exceptions;
    /// 5. canonically authenticate and bind the remaining compiler operations; and
    /// 6. seal metadata, demand semantic facts, and assemble the checked
    ///    inventory.
    ///
    /// A failed phase may leave checker-local privileged bindings or recovery
    /// state, but can never publish a partial [`CheckedProgram`].
    fn check_modules(
        mut self,
        prelude: Option<PreludeSyntaxInput<'syntax>>,
        environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
        primary: &LogicalModuleSyntaxInput<'syntax>,
        known_environment_modules: &[KnownEnvironmentModule],
        available_environment_modules: &[EnvironmentModuleRole],
        automatic_environment_imports: &[EnvironmentModuleRole],
    ) -> Result<CheckedProgram, SemanticError> {
        assert_eq!(
            prelude.is_some(),
            self.module_layout.prelude.is_some(),
            "checker construction and supplied prelude must agree",
        );
        assert_eq!(
            environment_modules.len(),
            self.module_layout.environment.len(),
            "checker construction and supplied environment inventory must agree",
        );
        // Type presentation needs the same canonical logical names that final
        // module assembly will publish, but nominal types are interned during
        // declaration indexing, before that final inventory exists. Register
        // the complete identity/name relation once at this boundary so every
        // later interning path consumes module facts rather than a use-site
        // qualifier or import alias.
        self.type_presentation
            .register_module(self.module_layout.kernel, ModuleName::new("<kernel>"));
        if let Some(prelude) = self.module_layout.prelude {
            self.type_presentation
                .register_module(prelude, ModuleName::new("Lace"));
        }
        for environment in environment_modules {
            let module = self
                .module_layout
                .environment_id(environment.role())
                .expect("every environment input retains one preallocated module identity");
            self.type_presentation
                .register_module(module, environment.module().name().clone());
        }
        self.type_presentation
            .register_module(self.module_layout.primary, primary.name().clone());

        let validated_core_claims = self.reserve_core_type_claims(environment_modules)?;
        // `core(role) func` first establishes provenance only. Closed facility
        // families then claim their own roles and validate their own shapes.
        // This dispatcher is intentionally the one place where a role becomes
        // either family-owned or genuinely unknown; adding a new Core family
        // does not require weakening an older family's validator.
        let core_functions =
            core::collect_core_function_claims(environment_modules, &self.module_layout);
        let (
            structurally_validated_core_operations,
            unclaimed_core_functions,
            mut core_operation_diagnostics,
        ) = core::validate_core_scalar_boundary_claims(environment_modules, core_functions);
        let (
            structurally_validated_string_operations,
            unclaimed_core_functions,
            string_operation_diagnostics,
        ) = string_literals::validate_core_string_operation_claims(
            environment_modules,
            unclaimed_core_functions,
        );
        core_operation_diagnostics.extend(string_operation_diagnostics);
        for claim in unclaimed_core_functions {
            let declaration = claim.declaration();
            let role = declaration.prefix().role();
            core_operation_diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!("unknown Core operation role `{}`", role.text()),
                Label::new(
                    role.span(),
                    "no compiler-owned Core operation family claims this role",
                ),
            ));
        }
        if !core_operation_diagnostics.is_empty() {
            return Err(SemanticError {
                diagnostics: core_operation_diagnostics,
            });
        }
        for claim in &structurally_validated_core_operations {
            let inserted = self
                .claimed_declaration_spans
                .insert((claim.module(), claim.declaration().span()));
            assert!(
                inserted,
                "one structurally valid Core operation claim is reserved once"
            );
        }
        for claim in &structurally_validated_string_operations {
            let inserted = self
                .claimed_declaration_spans
                .insert((claim.module(), claim.declaration().span()));
            assert!(
                inserted,
                "one structurally valid Core String operation claim is reserved once"
            );
        }

        let structurally_validated_target_facilities =
            match target_facilities::validate_target_facility_claims(
                environment_modules,
                &self.module_layout,
                self.target_description,
            ) {
                Ok(claims) => claims,
                Err(diagnostics) => return Err(SemanticError { diagnostics }),
            };
        let mut authenticated_target_types =
            Vec::with_capacity(structurally_validated_target_facilities.len());
        let mut structurally_validated_compiler_operations = Vec::new();
        let mut structurally_validated_target_scalar_boundaries = Vec::new();
        let mut structurally_validated_byte_region_operations = Vec::new();
        let mut classifier_diagnostics = Vec::new();
        let byte_regions_are_available = self
            .target_description
            .c_abi()
            .and_then(lace_target::CABI::byte_regions)
            .is_some();
        for claim in structurally_validated_target_facilities {
            match claim {
                target_facilities::StructurallyValidatedTargetFacilityClaim::Carrier(claim) => {
                    authenticated_target_types.push(
                        target_facilities::AuthenticatedTargetTypeClaim::Carrier(claim),
                    );
                }
                target_facilities::StructurallyValidatedTargetFacilityClaim::PointerConstructor(
                    claim,
                ) => {
                    if let Some(claim) = self.authenticate_target_pointer_parameter_classifier(
                        claim,
                        &mut classifier_diagnostics,
                    ) {
                        authenticated_target_types.push(
                            target_facilities::AuthenticatedTargetTypeClaim::PointerConstructor(
                                claim,
                            ),
                        );
                    }
                }
                target_facilities::StructurallyValidatedTargetFacilityClaim::Operation(claim) => {
                    let inserted = self
                        .claimed_declaration_spans
                        .insert((claim.module(), claim.declaration().span()));
                    assert!(
                        inserted,
                        "one structurally valid operation claim is reserved once"
                    );
                    structurally_validated_compiler_operations.push(claim);
                }
                target_facilities::StructurallyValidatedTargetFacilityClaim::ScalarBoundary(
                    claim,
                ) => {
                    let inserted = self
                        .claimed_declaration_spans
                        .insert((claim.module(), claim.declaration().span()));
                    assert!(
                        inserted,
                        "one structurally valid target scalar claim is reserved once"
                    );
                    structurally_validated_target_scalar_boundaries.push(claim);
                }
                target_facilities::StructurallyValidatedTargetFacilityClaim::ByteRegionType(
                    claim,
                ) => {
                    if byte_regions_are_available {
                        authenticated_target_types.push(
                            target_facilities::AuthenticatedTargetTypeClaim::ByteRegion(claim),
                        );
                    } else {
                        let inserted = self
                            .claimed_declaration_spans
                            .insert((claim.module(), claim.declaration().span()));
                        assert!(
                            inserted,
                            "one unavailable region-type claim is reserved once"
                        );
                    }
                }
                target_facilities::StructurallyValidatedTargetFacilityClaim::ByteRegionOperation(
                    claim,
                ) => {
                    let inserted = self
                        .claimed_declaration_spans
                        .insert((claim.module(), claim.declaration().span()));
                    assert!(
                        inserted,
                        "one structurally valid region-operation claim is reserved once"
                    );
                    if byte_regions_are_available {
                        structurally_validated_byte_region_operations.push(claim);
                    }
                }
            }
        }
        if !classifier_diagnostics.is_empty() {
            return Err(SemanticError {
                diagnostics: classifier_diagnostics,
            });
        }
        let mut hir_modules = self.allocate_module_hir_owners(environment_modules);

        // Structural and classifier authentication above admits a complete
        // target-type set to this provisional binding phase. These types must
        // enter lookup before operation annotations can resolve aliases and
        // canonical identities. They are visible only inside this checker;
        // operation failure below discards the checker without publishing a
        // carrier-only CheckedProgram.
        for claim in authenticated_target_types {
            match claim {
                target_facilities::AuthenticatedTargetTypeClaim::Carrier(claim) => {
                    let carrier = claim.carrier();
                    let module = claim.module();
                    let checked_type = self.types.intern_target_carrier_type(carrier);
                    let declaration = self.declarations.bind_target_carrier(claim, checked_type);
                    self.target_facilities.insert(CheckedTargetCarrier::new(
                        carrier,
                        declaration,
                        checked_type,
                        module,
                    ));
                    hir_modules[module.index()]
                        .as_mut()
                        .expect("a carrier's environment module retains one HIR owner")
                        .target_carriers
                        .push(declaration);
                    let inserted = self
                        .claimed_declaration_spans
                        .insert((module, claim.declaration().span()));
                    assert!(inserted, "one authenticated carrier claim is bound once");
                }
                target_facilities::AuthenticatedTargetTypeClaim::PointerConstructor(claim) => {
                    let module = claim.module();
                    let parameter = claim.parameter();
                    let constructor = self.declarations.bind_target_pointer_constructor(claim);
                    self.target_facilities.insert_pointer_constructor(
                        CheckedTargetPointerConstructor::new(
                            constructor,
                            module,
                            claim.type_declaration().name().span(),
                            parameter.name().text().to_owned(),
                            parameter.name().span(),
                            parameter.annotation().map(|annotation| annotation.span()),
                            self.types.type_classifier(),
                        ),
                    );
                    hir_modules[module.index()]
                        .as_mut()
                        .expect("the C environment module retains one HIR owner")
                        .target_pointer_constructors
                        .push(constructor);
                    let inserted = self
                        .claimed_declaration_spans
                        .insert((module, claim.declaration().span()));
                    assert!(inserted, "one authenticated pointer claim is bound once");
                }
                target_facilities::AuthenticatedTargetTypeClaim::ByteRegion(claim) => {
                    let kind = claim.kind();
                    let module = claim.module();
                    let checked_type = self.types.intern_foreign_byte_region_type(kind);
                    let id = self
                        .declarations
                        .bind_foreign_byte_region_type(claim, checked_type);
                    self.target_facilities.insert_byte_region_type(
                        CheckedForeignByteRegionType::new(id, checked_type, module),
                    );
                    let inserted = self
                        .claimed_declaration_spans
                        .insert((module, claim.declaration().span()));
                    assert!(inserted, "one authenticated region type is bound once");
                }
            }
        }

        if let Some(prelude) = prelude {
            let metadata_provider = self.register_operator_metadata_provider(
                OperatorMetadataProviderSource::EmbeddedPrelude {
                    module: self
                        .module_layout
                        .prelude
                        .expect("prelude syntax requires a preallocated module identity"),
                    code_block_index: prelude.code_block_index(),
                    span: prelude.module().span(),
                },
            );
            self.index_declarations_in_scope(
                DeclarationIndexingContext {
                    domain: DeclarationSyntaxDomain::Prelude,
                    top_level_placement: IndexedTopLevelPlacement::Prelude,
                    metadata_provider,
                    code_block_index: prelude.code_block_index(),
                    declaration_scope: self.declarations.prelude_scope(),
                    implementation_content: None,
                },
                prelude.module().declarations(),
            );
        }

        for environment in environment_modules {
            let module_id = self
                .module_layout
                .environment_id(environment.role())
                .expect("every environment input has a preallocated module identity");
            self.index_module_chunks(
                module_id,
                environment.module().chunks(),
                Some(EnvironmentModuleSourcePartRole::PublicInterface),
            );
            self.index_module_chunks(
                module_id,
                environment.private_implementation_chunks(),
                Some(EnvironmentModuleSourcePartRole::PrivateImplementation),
            );
        }

        let primary_scope = self.declarations.module_scope();
        self.index_logical_module_chunks(self.module_layout.primary, primary);

        self.authenticate_and_bind_core_types(validated_core_claims, environment_modules)?;

        self.resolve_module_imports(
            known_environment_modules,
            available_environment_modules,
            automatic_environment_imports,
        );

        // Region constructors remain unpublished while ordinary declarations
        // and imports establish the identities named by their annotations.
        // They are still not callable generics: this dedicated gate proves the
        // exact Core family, Byte type, builtin bounds type, and capability
        // result before the non-callable binder accepts them.
        let region_diagnostic_count = self.diagnostics.len();
        let mut authenticated_byte_region_operations =
            Vec::with_capacity(structurally_validated_byte_region_operations.len());
        for claim in structurally_validated_byte_region_operations {
            if let Some(claim) = self.authenticate_foreign_byte_region_operation_signature(claim) {
                authenticated_byte_region_operations.push(claim);
            }
        }
        if self.diagnostics.len() != region_diagnostic_count {
            return Err(SemanticError {
                diagnostics: self.diagnostics,
            });
        }
        for claim in authenticated_byte_region_operations {
            let module = claim.module();
            let declaration_span = claim.declaration().span();
            let name_span = claim.function_declaration().signature().name().span();
            let id = self.declarations.bind_foreign_byte_region_operation(claim);
            self.target_facilities.insert_byte_region_operation(
                CheckedForeignByteRegionOperation::new(id, module, declaration_span, name_span),
            );
        }

        self.project_automatic_core_types(primary_scope, automatic_environment_imports)?;

        // String observations become callable only after both the permanent
        // String type and ordinary Core aliases have canonical meaning. Their
        // specialized HIR is selected later at checked call sites; this phase
        // publishes the exact operation identities those calls may consume.
        let string_diagnostic_count = self.diagnostics.len();
        let mut authenticated_string_operations =
            Vec::with_capacity(structurally_validated_string_operations.len());
        for claim in structurally_validated_string_operations {
            if let Some(claim) = self.authenticate_core_string_operation_signature(claim) {
                authenticated_string_operations.push(claim);
            }
        }
        if self.diagnostics.len() != string_diagnostic_count {
            return Err(SemanticError {
                diagnostics: self.diagnostics,
            });
        }
        for claim in authenticated_string_operations {
            let module = claim.module();
            let declaration_span = claim.declaration().span();
            let syntax = claim.declaration().signature();
            let signature = claim.signature().clone();
            let operation = self.declarations.bind_core_string_operation(claim);
            let queried_signature = self.query_callable_signature(None, operation.declaration());
            assert_eq!(
                queried_signature, signature,
                "Core String queries retain their authenticated signature",
            );
            let checked = CheckedStringOperation::new(
                operation,
                module,
                declaration_span,
                syntax.name().span(),
                syntax.span(),
                signature,
            );
            hir_modules[module.index()]
                .as_mut()
                .expect("the Core environment module retains one HIR owner")
                .compiler_operations
                .push(HIRCompilerOperationDeclaration::from_string_operation(
                    &checked,
                ));
            self.string_operations.insert(checked);
        }

        // Core scalar operations use the completed module graph for ordinary
        // aliases and exact Result application resolution. Their reserved
        // source spans keep ordinary indexing from granting bodyless meaning.
        let scalar_diagnostic_count = self.diagnostics.len();
        let scalar_demand_span = structurally_validated_core_operations
            .first()
            .map(|claim| claim.declaration().span())
            .or_else(|| {
                structurally_validated_target_scalar_boundaries
                    .first()
                    .map(|claim| claim.declaration().span())
            });
        let scalar_outcome =
            scalar_demand_span.and_then(|span| self.authenticate_scalar_outcome_evidence(span));
        if self.diagnostics.len() != scalar_diagnostic_count {
            return Err(SemanticError {
                diagnostics: self.diagnostics,
            });
        }
        let mut authenticated_core_operations =
            Vec::with_capacity(structurally_validated_core_operations.len());
        for claim in structurally_validated_core_operations {
            if let Some(claim) = self.authenticate_core_scalar_boundary_signature(
                claim,
                scalar_outcome.expect(
                    "a demanded diagnostic-free scalar family retains Core outcome vocabulary",
                ),
            ) {
                authenticated_core_operations.push(claim);
            }
        }
        if self.diagnostics.len() != scalar_diagnostic_count {
            return Err(SemanticError {
                diagnostics: self.diagnostics,
            });
        }
        for claim in authenticated_core_operations {
            let module = claim.module();
            let declaration_span = claim.declaration().span();
            let syntax = claim.declaration().signature();
            let signature = claim.signature().clone();
            let operation = self.declarations.bind_core_scalar_boundary_operation(claim);
            let queried_signature = self.query_callable_signature(None, operation.declaration());
            assert_eq!(
                queried_signature, signature,
                "Core scalar queries retain their authenticated signature",
            );
            let checked = CheckedScalarBoundaryOperation::new(
                operation,
                module,
                declaration_span,
                syntax.name().span(),
                syntax.span(),
                signature,
                (!operation.operation().is_total()).then_some(
                    scalar_outcome
                        .expect("a checked boundary family retains exact outcome evidence")
                        .evidence,
                ),
            );
            hir_modules[module.index()]
                .as_mut()
                .expect("the Core environment module retains one HIR owner")
                .compiler_operations
                .push(HIRCompilerOperationDeclaration::from_scalar_boundary(
                    &checked,
                ));
            self.scalar_boundary_operations.insert(checked);
        }

        let target_scalar_diagnostic_count = self.diagnostics.len();
        let mut authenticated_target_scalar_boundaries =
            Vec::with_capacity(structurally_validated_target_scalar_boundaries.len());
        for claim in structurally_validated_target_scalar_boundaries {
            if let Some(claim) = self.authenticate_target_scalar_boundary_signature(
                claim,
                scalar_outcome.expect(
                    "a demanded diagnostic-free scalar family retains Core outcome vocabulary",
                ),
            ) {
                authenticated_target_scalar_boundaries.push(claim);
            }
        }
        if self.diagnostics.len() != target_scalar_diagnostic_count {
            return Err(SemanticError {
                diagnostics: self.diagnostics,
            });
        }
        for claim in authenticated_target_scalar_boundaries {
            let module = claim.module();
            let declaration_span = claim.declaration().span();
            let syntax = claim.function_declaration().signature();
            let signature = claim.signature().clone();
            let operation = self
                .declarations
                .bind_target_scalar_boundary_operation(claim);
            let queried_signature = self.query_callable_signature(None, operation.declaration());
            assert_eq!(
                queried_signature, signature,
                "target scalar queries retain their authenticated signature",
            );
            let checked = CheckedScalarBoundaryOperation::new(
                operation,
                module,
                declaration_span,
                syntax.name().span(),
                syntax.span(),
                signature,
                Some(
                    scalar_outcome
                        .expect("target scalar claims require Core outcome evidence")
                        .evidence,
                ),
            );
            hir_modules[module.index()]
                .as_mut()
                .expect("a target scalar component retains one HIR owner")
                .compiler_operations
                .push(HIRCompilerOperationDeclaration::from_scalar_boundary(
                    &checked,
                ));
            self.scalar_boundary_operations.insert(checked);
        }

        // Operation annotations now see the completed ordinary declaration
        // graph, including transparent aliases. The target-operation spans
        // were reserved above, so ordinary indexing could not publish them;
        // exact canonical authentication remains the sole binding authority.
        let operation_diagnostic_count = self.diagnostics.len();
        let mut authenticated_compiler_operations =
            Vec::with_capacity(structurally_validated_compiler_operations.len());
        for claim in structurally_validated_compiler_operations {
            if let Some(claim) = self.authenticate_target_operation_signature(claim) {
                authenticated_compiler_operations.push(claim);
            }
        }
        if self.diagnostics.len() != operation_diagnostic_count {
            return Err(SemanticError {
                diagnostics: self.diagnostics,
            });
        }
        for claim in authenticated_compiler_operations {
            let module = claim.module();
            let declaration_span = claim.declaration().span();
            let function = claim.function_declaration();
            let signature = claim.checked_signature().clone();
            let operation = self.declarations.bind_target_operation(claim);
            let queried_signature = self.query_callable_signature(None, operation.declaration());
            assert_eq!(
                queried_signature, signature,
                "target-operation queries retain the signature authenticated before binding",
            );
            let checked = CheckedTargetOperation::new(
                operation,
                module,
                declaration_span,
                function.signature().name().span(),
                function.signature().span(),
                signature,
            );
            self.target_facilities.insert_operation(checked.clone());
            hir_modules[module.index()]
                .as_mut()
                .expect("a target operation's environment module retains one HIR owner")
                .compiler_operations
                .push(HIRCompilerOperationDeclaration::from_checked(&checked));
        }
        self.target_facilities.assert_complete_for_activated_roles(
            environment_modules.iter().map(|module| module.role()),
            self.target_description,
        );
        self.scalar_boundary_operations.assert_complete_families();
        self.string_operations.assert_complete(
            environment_modules
                .iter()
                .any(|module| module.role() == EnvironmentModuleRole::Core),
        );

        let foreign_drafts = match self.check_foreign_function_batch() {
            Ok(drafts) => drafts,
            Err(()) => {
                self.diagnostics
                    .extend(self.semantic_database.aggregate_diagnostics());
                return Err(SemanticError {
                    diagnostics: self.diagnostics,
                });
            }
        };
        let committed_foreign_functions = {
            let declarations = &mut self.declarations;
            self.foreign_functions
                .commit_validated_batch(foreign_drafts, |id, draft| {
                    declarations.bind_foreign_function(id, draft)
                })
        };
        for checked in committed_foreign_functions {
            let content = self
                .declarations
                .content(checked.declaration().content())
                .expect("a committed foreign declaration resolves through its index");
            let DeclContentKind::ForeignFunction(link) = content.kind() else {
                unreachable!("the foreign batch binder creates dedicated content")
            };
            assert_eq!(link.foreign_function(), checked.id());
            hir_modules[checked.module().index()]
                .as_mut()
                .expect("a foreign declaration's module retains one HIR owner")
                .foreign_functions
                .push(HIRForeignFunction::from_checked(&checked));
        }

        self.seal_operator_metadata();
        let redeclaration_validations =
            self.validate_declaration_namespaces(prelude.is_some(), primary_scope);

        self.check_enum_roots(&redeclaration_validations, &mut hir_modules);
        self.check_struct_roots(&redeclaration_validations, &mut hir_modules);
        self.check_alias_roots(&redeclaration_validations);
        self.check_protocol_roots(&redeclaration_validations);

        let prelude_roles = prelude
            .and_then(|prelude| self.validate_compiler_prelude_roles(prelude.module().span()));
        self.compiler_prelude_roles = prelude_roles;

        self.check_implementation_roots();
        self.check_implicit_conversion_roots();
        self.check_function_roots(&redeclaration_validations, &mut hir_modules);

        let checked_prelude = match (self.module_layout.prelude, prelude_roles) {
            (Some(module), Some(roles)) => Some(CheckedPrelude::new(
                self.declarations.prelude_scope(),
                module,
                roles,
            )),
            (None, None) | (Some(_), None) => None,
            (None, Some(_)) => {
                unreachable!("prelude roles cannot exist without a parsed dependency")
            }
        };

        let module_inventory = self.assemble_checked_module_inventory(
            prelude,
            environment_modules,
            primary,
            primary_scope,
            hir_modules,
            known_environment_modules,
            available_environment_modules,
            automatic_environment_imports,
        );

        // Foreign contracts belong to the complete admitted artifact input,
        // not to source visibility or executable reachability. Validate the
        // final checked inventory immediately before publication, using the
        // same ordered occurrence seam exposed by `CheckedProgram`.
        let symbol_contract_diagnostics = match validate_foreign_symbol_contracts(
            foreign_symbol_contracts::ordered_foreign_symbol_contract_occurrences(
                &module_inventory,
            ),
        ) {
            Ok(()) => Vec::new(),
            Err(conflicts) => {
                foreign_symbol_contracts::foreign_symbol_contract_diagnostics(&conflicts)
            }
        };
        self.diagnostics.extend(symbol_contract_diagnostics);

        self.finish(checked_prelude, module_inventory)
    }

    /// Seals checked HIR owners, source provenance, scopes, and profile policy.
    ///
    /// This is an assertion boundary, not another semantic pass. Every input has
    /// already been checked; assembly proves that dense role identities resolve
    /// to the matching root scope and HIR owner before publishing an inventory.
    #[allow(
        clippy::too_many_arguments,
        reason = "the arguments are the independently checked module-inventory axes"
    )]
    fn assemble_checked_module_inventory(
        &self,
        prelude: Option<PreludeSyntaxInput<'syntax>>,
        environment_modules: &[EnvironmentModuleSyntaxInput<'syntax>],
        primary: &LogicalModuleSyntaxInput<'syntax>,
        primary_scope: ScopeID,
        mut hir_modules: Vec<Option<HIRModule>>,
        known_environment_modules: &[KnownEnvironmentModule],
        available_environment_modules: &[EnvironmentModuleRole],
        automatic_environment_imports: &[EnvironmentModuleRole],
    ) -> CheckedModuleInventory {
        let checked_kernel = self
            .checked_kernel
            .as_ref()
            .expect("module assembly follows successful kernel bootstrap");
        let mut checked_modules = Vec::with_capacity(self.module_layout.module_count());
        checked_modules.push(CheckedModule::new(
            self.module_layout.kernel,
            ModuleName::new("<kernel>"),
            CheckedModuleProvenance::Kernel,
            self.declarations.kernel_scope(),
            vec![ModuleSourceChunk::new(0, checked_kernel.component_span())].into_boxed_slice(),
            self.declarations
                .exported_declarations_in_scope(self.declarations.kernel_scope()),
            None,
        ));
        if let (Some(prelude_input), Some(prelude_id)) = (prelude, self.module_layout.prelude) {
            checked_modules.push(CheckedModule::new(
                prelude_id,
                ModuleName::new("Lace"),
                CheckedModuleProvenance::Prelude,
                self.declarations.prelude_scope(),
                vec![ModuleSourceChunk::new(
                    prelude_input.code_block_index(),
                    prelude_input.module().span(),
                )]
                .into_boxed_slice(),
                self.declarations
                    .exported_declarations_in_scope(self.declarations.prelude_scope()),
                hir_modules[prelude_id.index()].take(),
            ));
        }

        let mut environment_ids = HashMap::new();
        for environment in environment_modules {
            let module_id = self
                .module_layout
                .environment_id(environment.role())
                .expect("an environment input retains its allocated identity");
            environment_ids.insert(environment.role(), module_id);
            checked_modules.push(CheckedModule::new(
                module_id,
                environment.module().name().clone(),
                CheckedModuleProvenance::Environment(environment.role()),
                self.declarations
                    .module_scope_for(module_id)
                    .expect("an environment module retains its root scope"),
                environment_source_chunks(environment),
                self.declarations.exported_declarations_in_scope(
                    self.declarations
                        .module_scope_for(module_id)
                        .expect("an environment module retains its root scope"),
                ),
                hir_modules[module_id.index()].take(),
            ));
        }

        let primary_id = self.module_layout.primary;
        checked_modules.push(CheckedModule::new(
            primary_id,
            primary.name().clone(),
            CheckedModuleProvenance::PrimarySource,
            primary_scope,
            source_chunks(primary),
            self.declarations
                .exported_declarations_in_scope(primary_scope),
            hir_modules[primary_id.index()].take(),
        ));
        for module in &checked_modules {
            assert_eq!(
                self.declarations
                    .scope(module.declaration_scope())
                    .map(Scope::owning_module),
                Some(module.id()),
                "every checked module root scope must retain its enclosing module owner",
            );
        }

        CheckedModuleInventory::new(
            self.program,
            checked_modules,
            self.module_layout.kernel,
            self.module_layout.prelude,
            environment_ids,
            primary_id,
            self.module_imports.clone(),
            self.module_provider_closures.clone(),
            known_environment_modules.to_vec().into_boxed_slice(),
            available_environment_modules.to_vec().into_boxed_slice(),
            automatic_environment_imports.to_vec().into_boxed_slice(),
        )
    }

    /// Tests one declaration against its precomputed namespace fact.
    fn redeclaration_is_invalid(
        &self,
        validations: &HashMap<ScopeID, RedeclarationValidation>,
        content: DeclContentID,
    ) -> bool {
        let scope = self
            .declarations
            .binding_for_content(content)
            .expect("indexed top-level content retains its binding")
            .containing_scope();
        validations
            .get(&scope)
            .expect("every declaration root belongs to a prevalidated namespace")
            .is_duplicate(content)
    }

    /// Reifies an already-checked generic signature around its one inner body.
    fn build_generic_hir(
        &self,
        indexed: IndexedFunction<'syntax>,
        signature: GenericSignature,
        function: HIRFunction,
    ) -> HIRDeclaration {
        let syntax = indexed.syntax;
        let written_syntax = syntax
            .generic_parameters()
            .map(|parameters| parameters.parameters())
            .unwrap_or_default();
        let opaque_syntax = Self::opaque_function_parameter_syntax(syntax);
        assert_eq!(
            written_syntax.len(),
            signature.written_parameter_count,
            "generic HIR must preserve the written telescope prefix",
        );
        assert_eq!(
            written_syntax.len() + opaque_syntax.len(),
            signature.parameters.len(),
            "generic HIR must preserve every checked telescope binder",
        );
        assert_eq!(
            function.declaration, signature.inner_declaration,
            "the checked body must define the signature's inner declaration content",
        );
        let mut parameters = written_syntax
            .iter()
            .zip(&signature.parameters[..signature.written_parameter_count])
            .map(|(syntax, parameter)| HIRGenericParameter {
                binding: parameter.binding,
                declaration: parameter.declaration,
                presentation: HIRGenericParameterPresentation::Written {
                    span: syntax.span(),
                    name: syntax.name().text().to_owned(),
                    name_span: syntax.name().span(),
                },
                term: parameter.term,
                declared_type: parameter.declared_type,
                type_term: parameter.type_term,
            })
            .collect::<Vec<_>>();
        parameters.extend(
            opaque_syntax
                .iter()
                .zip(&signature.parameters[signature.written_parameter_count..])
                .map(
                    |((parameter_ordinal, syntax), parameter)| HIRGenericParameter {
                        binding: parameter.binding,
                        declaration: parameter.declaration,
                        presentation: HIRGenericParameterPresentation::OpaqueFunctionParameter {
                            span: syntax.span(),
                            parameter_ordinal: *parameter_ordinal,
                        },
                        term: parameter.term,
                        declared_type: parameter.declared_type,
                        type_term: parameter.type_term,
                    },
                ),
        );

        HIRDeclaration::Generic(HIRGenericDeclaration {
            declaration: signature.declaration,
            span: syntax.span(),
            name: syntax.name().text().to_owned(),
            name_span: syntax.name().span(),
            parameters,
            requirements: signature.requirements,
            inner_declaration: Box::new(HIRDeclaration::Function(function)),
        })
    }

    fn register_operator_metadata_provider(
        &mut self,
        source: OperatorMetadataProviderSource,
    ) -> OperatorMetadataProviderID {
        self.operator_metadata_indexer
            .as_mut()
            .expect("metadata providers are registered before sealing")
            .register_provider(source)
    }

    #[cfg(test)]
    fn index_declarations(
        &mut self,
        _output_module_index: usize,
        code_block_index: usize,
        declarations: &'syntax [DeclarationSyntax],
    ) {
        let provider_span = declarations
            .first()
            .map(DeclarationSyntax::span)
            .expect("focused declaration-index tests provide a nonempty module");
        let metadata_provider =
            self.register_operator_metadata_provider(OperatorMetadataProviderSource::ModuleChunk {
                module: self.module_layout.primary,
                code_block_index,
                span: provider_span,
            });
        self.index_declarations_with_provider(
            self.module_layout.primary,
            self.declarations.module_scope(),
            metadata_provider,
            code_block_index,
            declarations,
        );
    }

    fn index_declarations_with_provider(
        &mut self,
        module: ModuleID,
        declaration_scope: ScopeID,
        metadata_provider: OperatorMetadataProviderID,
        code_block_index: usize,
        declarations: &'syntax [DeclarationSyntax],
    ) {
        self.index_declarations_in_scope(
            DeclarationIndexingContext {
                domain: DeclarationSyntaxDomain::Source,
                top_level_placement: IndexedTopLevelPlacement::Module(module),
                metadata_provider,
                code_block_index,
                declaration_scope,
                implementation_content: None,
            },
            declarations,
        );
    }

    /// Indexes one unordered declaration set under its exact lexical owner.
    ///
    /// `implementation_content` distinguishes named declarations written
    /// directly in an implementation body from module declarations. The same
    /// indexers allocate both forms; only placement controls later root
    /// checking and HIR emission.
    fn index_declarations_in_scope(
        &mut self,
        context: DeclarationIndexingContext,
        declarations: &'syntax [DeclarationSyntax],
    ) {
        for declaration in declarations {
            match declaration {
                DeclarationSyntax::Alias(alias) => {
                    self.index_alias(context, alias);
                }
                DeclarationSyntax::Enum(enumeration) => {
                    self.index_enum(context, enumeration);
                }
                DeclarationSyntax::Function(function) => {
                    self.index_function(context, function);
                }
                DeclarationSyntax::Foreign(foreign) => {
                    self.index_foreign_function(context, foreign);
                }
                DeclarationSyntax::Import(import) => {
                    self.index_import_declaration(context, import);
                }
                DeclarationSyntax::Interface(interface) => {
                    self.index_interface(context, interface);
                }
                DeclarationSyntax::Implementation(implementation) => {
                    self.index_implementation(context, implementation);
                }
                DeclarationSyntax::Operator(operator) => {
                    if context.implementation_content.is_some() {
                        if self.claim_declaration_span(context.declaration_scope, operator.span()) {
                            self.diagnose_implementation_local_operator_metadata(
                                operator.infix_token().span(),
                            );
                        }
                        continue;
                    }
                    self.operator_metadata_indexer
                        .as_mut()
                        .expect("metadata shells are indexed before sealing")
                        .index_operator(context.metadata_provider, operator);
                }
                DeclarationSyntax::PrecedenceGroup(precedence) => {
                    if context.implementation_content.is_some() {
                        if self.claim_declaration_span(context.declaration_scope, precedence.span())
                        {
                            self.diagnose_implementation_local_operator_metadata(
                                precedence.precedence_token().span(),
                            );
                        }
                        continue;
                    }
                    self.operator_metadata_indexer
                        .as_mut()
                        .expect("metadata shells are indexed before sealing")
                        .index_precedence_group(context.metadata_provider, precedence);
                }
                DeclarationSyntax::Struct(structure) => {
                    self.index_struct(context, structure);
                }
                DeclarationSyntax::Kernel(kernel) => {
                    self.reject_untrusted_kernel_declaration(context, kernel);
                }
                DeclarationSyntax::CoreType(core_type) => {
                    self.reject_untrusted_core_type_declaration(context, core_type);
                }
                DeclarationSyntax::CoreFunction(core_function) => {
                    self.reject_untrusted_core_function_declaration(context, core_function);
                }
                DeclarationSyntax::TargetFacility(target_facility) => {
                    self.reject_untrusted_target_facility_declaration(context, target_facility);
                }
                DeclarationSyntax::ScrapReference(reference) => {
                    self.index_declaration_scrap_reference(context, reference);
                }
            }
        }
    }

    /// Claims one syntax occurrence within its logical module owner.
    ///
    /// Literate references can expose the same occurrence repeatedly inside a
    /// module, while an identical physical syntax tree may deliberately be
    /// supplied to two sibling modules. The pair, not its span alone, is the
    /// semantic occurrence key.
    fn claim_declaration_span(&mut self, scope: ScopeID, span: Span) -> bool {
        let module = self
            .declarations
            .scope(scope)
            .expect("declaration indexing requires a known lexical scope")
            .owning_module();
        self.claimed_declaration_spans.insert((module, span))
    }

    /// Retains a module-owned import shell for the graph-resolution phase.
    fn index_import_declaration(
        &mut self,
        context: DeclarationIndexingContext,
        syntax: &'syntax ImportDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, syntax.span()) {
            return;
        }
        if context.implementation_content.is_some() {
            self.diagnose_import_declaration_outside_module(syntax);
            return;
        }
        let module = self
            .declarations
            .scope(context.declaration_scope)
            .expect("module import indexing requires its root scope")
            .owning_module();
        self.indexed_imports.push(IndexedImport {
            module,
            code_block_index: context.code_block_index,
            syntax,
        });
    }

    /// Rejects an import contributed to a nested declaration scope by a scrap.
    ///
    /// Direct nested imports never leave parsing, but declaration-scrap bodies
    /// preserve broad declaration syntax without encoding their reference site.
    /// Indexing still carries the enclosing implementation identity, which
    /// supplies the missing placement judgment without weakening source
    /// fidelity in the CST.
    fn diagnose_import_declaration_outside_module(&mut self, syntax: &ImportDeclarationSyntax) {
        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            "`import` declarations are only allowed at module scope",
            Label::new(
                syntax.import_token().span(),
                "move this import to the surrounding module",
            ),
        ));
    }

    /// Rejects a parsed kernel claim before it can allocate semantic identity.
    ///
    /// The ordinary source domain covers user and environment modules; neither
    /// compiler distribution nor a virtual filename grants it privilege. The
    /// embedded prelude is likewise ordinary and must build abstractions over
    /// authenticated primitives rather than declare them. Kernel authority
    /// comes only from the separate [`KernelSyntaxInput`] bootstrap path.
    fn reject_untrusted_kernel_declaration(
        &mut self,
        context: DeclarationIndexingContext,
        syntax: &KernelDeclarationSyntax,
    ) {
        let authority_failure = match context.domain {
            DeclarationSyntaxDomain::Source | DeclarationSyntaxDomain::Prelude => {
                "this source domain cannot grant kernel authority"
            }
        };

        if !self.claim_declaration_span(context.declaration_scope, syntax.span()) {
            return;
        }

        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            "`kernel` declarations require the authenticated kernel input",
            Label::new(syntax.prefix().kernel_token().span(), authority_failure),
        ));
    }

    /// Rejects a target-facility claim that authentication did not consume.
    ///
    /// Parsing only proves that source has the internal `target(role)` shape.
    /// Before ordinary indexing starts, target-facility authentication claims
    /// the exact declarations admitted from compiler-owned C and POSIX modules.
    /// Any occurrence that reaches this fallback therefore lacks the complete
    /// authority tuple: exact environment role and module identity, trusted
    /// provenance, declaration contract, or matching resolved target support.
    fn reject_untrusted_target_facility_declaration(
        &mut self,
        context: DeclarationIndexingContext,
        syntax: &TargetFacilityDeclarationSyntax,
    ) {
        let authority_failure = match context.domain {
            DeclarationSyntaxDomain::Source | DeclarationSyntaxDomain::Prelude => {
                "this source domain cannot grant target-facility authority"
            }
        };

        if !self.claim_declaration_span(context.declaration_scope, syntax.span()) {
            return;
        }

        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            "`target` declarations require authenticated target-facility input",
            Label::new(syntax.prefix().target_token().span(), authority_failure),
        ));
    }

    /// Rejects a Core-role claim not consumed by exact component authentication.
    fn reject_untrusted_core_type_declaration(
        &mut self,
        context: DeclarationIndexingContext,
        syntax: &CoreTypeDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, syntax.span()) {
            return;
        }
        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            "`core` declarations require the authenticated Core component",
            Label::new(
                syntax.prefix().core_token().span(),
                "this source is not the compiler-selected Core component",
            ),
        ));
    }

    /// Rejects a bodyless Core operation not consumed by exact authentication.
    fn reject_untrusted_core_function_declaration(
        &mut self,
        context: DeclarationIndexingContext,
        syntax: &CoreFunctionDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, syntax.span()) {
            return;
        }
        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            "`core` declarations require the authenticated Core component",
            Label::new(
                syntax.prefix().core_token().span(),
                "this source is not the compiler-selected Core component",
            ),
        ));
    }

    fn diagnose_implementation_local_operator_metadata(&mut self, introducer_span: Span) {
        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            "operator metadata must be declared at provider level",
            Label::new(
                introducer_span,
                "move this metadata declaration outside the `implement` body",
            ),
        ));
    }

    /// Indexes one nominal enum template and its flattened case sequence.
    fn index_enum(
        &mut self,
        context: DeclarationIndexingContext,
        syntax: &'syntax EnumDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, syntax.span()) {
            return;
        }
        let enumeration = self.enums.reserve_enum();
        let indexed = self.declarations.index_enum_in_domain(
            context.domain,
            context.code_block_index,
            context.declaration_scope,
            enumeration,
            syntax,
        );
        if indexed.generic_content().is_none() {
            let declaration = self.declarations.reference_to_content(indexed.content());
            let selection = self
                .declarations
                .select_enum_type(enumeration, declaration)
                .expect("a direct indexed enum has one empty-environment selection");
            let canonical_name =
                self.type_presentation
                    .enum_name(&self.types, &self.declarations, &selection);
            self.types
                .intern_enum_type(selection, canonical_name, &mut self.compile_time_terms);
        }
        self.record_direct_implementation_member(context.implementation_content, indexed.binding());

        let module = self
            .declarations
            .scope(context.declaration_scope)
            .expect("an enum declaration retains its lexical scope")
            .owning_module();
        let mut state = EnumCaseIndexingState::new(enumeration);
        self.index_enum_body_elements(
            module,
            context.code_block_index,
            syntax.body().elements(),
            &mut state,
        );
        let (is_structurally_valid, cases, indexed_cases) = state.finish();
        let has_structural_error = !is_structurally_valid;
        if is_structurally_valid {
            self.enums
                .define_enum(EnumDefinition::new(
                    enumeration,
                    indexed.syntax(),
                    syntax.name().text().to_owned(),
                    syntax.span(),
                    syntax.name().span(),
                    cases,
                ))
                .expect("a structurally validated enum must satisfy store invariants");
        }

        self.indexed_enums.push(IndexedEnum {
            enumeration,
            content: indexed.content(),
            generic_content: indexed.generic_content(),
            signature_scope: indexed.signature_scope(),
            cases: indexed_cases,
            has_structural_error,
            placement: match context.implementation_content {
                Some(_) => IndexedEnumPlacement::Implementation,
                None => match context.top_level_placement {
                    IndexedTopLevelPlacement::Prelude => IndexedEnumPlacement::Prelude,
                    IndexedTopLevelPlacement::Module(module) => {
                        IndexedEnumPlacement::Module(module)
                    }
                },
            },
            syntax,
        });
    }

    /// Flattens direct and literate enum cases in resolver definition order.
    fn index_enum_body_elements(
        &mut self,
        module: ModuleID,
        code_block_index: usize,
        elements: &[EnumBodyElementSyntax],
        state: &mut EnumCaseIndexingState,
    ) {
        for element in elements {
            match element {
                EnumBodyElementSyntax::Case(case) => {
                    let id = EnumCaseID::new(state.owner, state.cases.len());
                    let syntax = if let Some(syntax) = self
                        .indexed_enum_case_syntaxes
                        .get(&(module, case.span()))
                        .copied()
                    {
                        let indexed = self
                            .declarations
                            .syntax(syntax)
                            .expect("a remembered enum-case syntax identity resolves");
                        assert_eq!(
                            indexed.origin().code_block_index(),
                            code_block_index,
                            "one enum-case occurrence has one code-block origin"
                        );
                        syntax
                    } else {
                        let syntax = self
                            .declarations
                            .register_enum_case_syntax(code_block_index, case);
                        self.indexed_enum_case_syntaxes
                            .insert((module, case.span()), syntax);
                        syntax
                    };

                    if let Some(first_span) =
                        state.first_name_spans.get(case.name().text()).copied()
                    {
                        state.is_structurally_valid = false;
                        self.emit_diagnostic(
                            Diagnostic::new(
                                Severity::Error,
                                format!("duplicate enum case `{}`", case.name().text()),
                                Label::new(
                                    case.name().span(),
                                    "this case name is already used by the same enum",
                                ),
                            )
                            .with_secondary_label(Label::new(first_span, "first declared here")),
                        );
                    } else {
                        state
                            .first_name_spans
                            .insert(case.name().text().to_owned(), case.name().span());
                    }

                    state.cases.push(EnumCase::new(
                        id,
                        EnumCaseSource::new(syntax, state.expansion_path.clone()),
                        case.name().text().to_owned(),
                        case.span(),
                        case.name().span(),
                    ));
                    state.indexed_cases.push(IndexedEnumCase {
                        id,
                        syntax: case.as_ref().clone(),
                    });
                }
                EnumBodyElementSyntax::ScrapReference(reference) => {
                    let Some(parsed) = self
                        .parsed_enum_body_scrap_reference(module, code_block_index, reference)
                        .cloned()
                    else {
                        state.is_structurally_valid = false;
                        self.emit_diagnostic(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "unresolved enum-body scrap reference `{}`",
                                reference.raw_name()
                            ),
                            Label::new(
                                reference.span(),
                                "semantic analysis needs parsed enum-body definitions",
                            ),
                        ));
                        continue;
                    };

                    for definition in parsed.definition_bodies() {
                        state.expansion_path.push(EnumCaseScrapExpansion::new(
                            EnumCaseScrapReferenceSource::new(
                                code_block_index,
                                reference.span(),
                                reference.token().token_index(),
                                reference.raw_name().to_owned(),
                            ),
                            EnumCaseScrapDefinitionSource::new(
                                definition.code_block_index(),
                                definition.introduction_token_index(),
                                definition.introduction_span(),
                                definition.raw_name().to_owned(),
                                definition.body().span(),
                            ),
                        ));
                        self.index_enum_body_elements(
                            module,
                            definition.code_block_index(),
                            definition.body().elements(),
                            state,
                        );
                        state.expansion_path.pop();
                    }
                }
            }
        }
    }

    /// Indexes one nominal struct and its flattened owner-local field sequence.
    ///
    /// This phase assigns stable identity and provenance only. It does not
    /// interpret field annotation expressions; the post-index capability gate
    /// prevents those unchecked signatures from entering [`CheckedProgram`].
    ///
    fn index_struct(
        &mut self,
        context: DeclarationIndexingContext,
        syntax: &'syntax StructDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, syntax.span()) {
            return;
        }

        // Reserve the nominal owner first. The declaration binding, its type,
        // every field, and the synthesized constructor can then share that one
        // identity even when field annotations refer to later structs.
        //
        let structure = self.structs.reserve_structure();
        let indexed_declaration = self.declarations.index_struct_in_domain(
            context.domain,
            context.code_block_index,
            context.declaration_scope,
            structure,
            syntax,
        );
        if indexed_declaration.generic_content().is_none() {
            let declaration = self
                .declarations
                .reference_to_content(indexed_declaration.content());
            let selection = self
                .declarations
                .select_struct_type(structure, declaration)
                .expect("a direct indexed struct has one empty-environment selection");
            let canonical_name =
                self.type_presentation
                    .struct_name(&self.types, &self.declarations, &selection);
            self.types
                .intern_struct_type(selection, canonical_name, &mut self.compile_time_terms);
        }
        self.record_direct_implementation_member(
            context.implementation_content,
            indexed_declaration.binding(),
        );

        // Flatten the body exactly once into the semantic field order. This
        // single traversal builds both the durable store input and the
        // checker-local syntax inventory used by the next signature phase.
        //
        let mut field_indexing = StructFieldIndexingState::new(structure);
        self.index_struct_body_elements(
            self.declarations
                .scope(context.declaration_scope)
                .expect("a struct declaration retains its lexical scope")
                .owning_module(),
            context.code_block_index,
            syntax.body().elements(),
            &mut field_indexing,
        );
        let (fields_are_structurally_valid, stored_fields, indexed_fields) =
            field_indexing.finish();

        // Publish only a complete, structurally valid definition. The
        // checker-local inventory survives a failure so its diagnostics remain
        // source-exact, but successful checked output never exposes a reserved
        // or partly defined struct.
        //
        if fields_are_structurally_valid {
            let definition = StructDefinition::new(
                structure,
                indexed_declaration.syntax(),
                syntax.name().text().to_owned(),
                syntax.span(),
                syntax.name().span(),
                stored_fields,
            );
            self.structs
                .define_structure(definition)
                .expect("a structurally validated struct definition must satisfy store invariants");
        }

        self.indexed_structs.push(IndexedStruct {
            structure,
            binding: indexed_declaration.binding(),
            content: indexed_declaration.content(),
            generic_content: indexed_declaration.generic_content(),
            signature_scope: indexed_declaration.signature_scope(),
            fields: indexed_fields,
            has_structural_error: !fields_are_structurally_valid,
            placement: match context.implementation_content {
                Some(_) => IndexedStructPlacement::Implementation,
                None => match context.top_level_placement {
                    IndexedTopLevelPlacement::Prelude => IndexedStructPlacement::Prelude,
                    IndexedTopLevelPlacement::Module(output_module_index) => {
                        IndexedStructPlacement::Module(output_module_index)
                    }
                },
            },
            syntax,
        });
    }

    /// Flattens direct and literate fields in resolver definition order.
    ///
    /// `state.expansion_path` is ordered from the owning struct toward the
    /// current definition. Every stored field receives a snapshot, so later
    /// visibility and diagnostics never need to reconstruct how it entered the
    /// owner. The state also records whether the complete sequence is safe to
    /// publish in the struct store.
    ///
    fn index_struct_body_elements(
        &mut self,
        module: ModuleID,
        code_block_index: usize,
        elements: &[StructBodyElementSyntax],
        state: &mut StructFieldIndexingState,
    ) {
        for element in elements {
            match element {
                StructBodyElementSyntax::StoredField(field) => {
                    let ordinal = state.stored_fields.len();
                    let field_id = FieldID::new(state.owner, ordinal);

                    // One definition syntax occurrence may be expanded by
                    // multiple references. Reuse its SyntaxID while giving
                    // every owner-local expansion a distinct FieldID and
                    // provenance path.
                    //
                    let syntax_id = if let Some(syntax_id) = self
                        .indexed_stored_field_syntaxes
                        .get(&(module, field.span()))
                        .copied()
                    {
                        let indexed = self
                            .declarations
                            .syntax(syntax_id)
                            .expect("a remembered stored-field syntax identity resolves");
                        assert_eq!(
                            indexed.origin().code_block_index(),
                            code_block_index,
                            "one stored-field syntax occurrence has one code-block origin"
                        );
                        syntax_id
                    } else {
                        let syntax_id = self
                            .declarations
                            .register_stored_field_syntax(code_block_index, field);
                        self.indexed_stored_field_syntaxes
                            .insert((module, field.span()), syntax_id);
                        syntax_id
                    };
                    let mutability = match field.introducer() {
                        StoredFieldIntroducerSyntax::Let(_) => StoredFieldMutability::Immutable,
                        StoredFieldIntroducerSyntax::Var(_) => StoredFieldMutability::Mutable,
                    };
                    let stored = StoredField::new(
                        field_id,
                        StructFieldSource::new(syntax_id, state.expansion_path.clone()),
                        field.name().text().to_owned(),
                        StoredFieldSyntaxSpans::new(
                            field.span(),
                            field.name().span(),
                            field.annotation().span(),
                            field.annotation().expression().span(),
                        ),
                        mutability,
                    );

                    // Duplicate detection follows the flattened owner-local
                    // sequence, so direct and scrap-contributed fields obey
                    // the same uniqueness rule and cite the first spelling.
                    //
                    if let Some(first_span) =
                        state.first_name_spans.get(field.name().text()).copied()
                    {
                        state.is_structurally_valid = false;
                        self.emit_diagnostic(
                            Diagnostic::new(
                                Severity::Error,
                                format!("duplicate stored field `{}`", field.name().text()),
                                Label::new(
                                    field.name().span(),
                                    "this field name is already used by the same struct",
                                ),
                            )
                            .with_secondary_label(Label::new(first_span, "first declared here")),
                        );
                    } else {
                        state
                            .first_name_spans
                            .insert(field.name().text().to_owned(), field.name().span());
                    }

                    state.stored_fields.push(stored);
                    state.indexed_fields.push(IndexedStoredField {
                        id: field_id,
                        syntax: (**field).clone(),
                    });
                }
                StructBodyElementSyntax::ScrapReference(reference) => {
                    let Some(parsed_reference) = self
                        .parsed_struct_body_scrap_reference(module, code_block_index, reference)
                        .cloned()
                    else {
                        state.is_structurally_valid = false;
                        self.emit_diagnostic(Diagnostic::new(
                            Severity::Error,
                            format!(
                                "unresolved struct-body scrap reference `{}`",
                                reference.raw_name()
                            ),
                            Label::new(
                                reference.span(),
                                "semantic analysis needs parsed struct-body definitions",
                            ),
                        ));
                        continue;
                    };

                    // Push one edge before descending and pop it immediately
                    // afterward. Each leaf snapshots the complete outer-to-
                    // inner expansion path without leaking an edge to its
                    // following sibling.
                    //
                    for definition in parsed_reference.definition_bodies() {
                        state.expansion_path.push(StructFieldScrapExpansion::new(
                            StructFieldScrapReferenceSource::new(
                                code_block_index,
                                reference.span(),
                                reference.token().token_index(),
                                reference.raw_name().to_owned(),
                            ),
                            StructFieldScrapDefinitionSource::new(
                                definition.code_block_index(),
                                definition.introduction_token_index(),
                                definition.introduction_span(),
                                definition.raw_name().to_owned(),
                                definition.body().span(),
                            ),
                        ));
                        self.index_struct_body_elements(
                            module,
                            definition.code_block_index(),
                            definition.body().elements(),
                            state,
                        );
                        state.expansion_path.pop();
                    }
                }
            }
        }
    }

    fn index_alias(
        &mut self,
        context: DeclarationIndexingContext,
        alias: &'syntax AliasDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, alias.span()) {
            return;
        }

        let (_, binding, content) = self.declarations.index_alias_in_domain(
            context.domain,
            context.code_block_index,
            context.declaration_scope,
            alias,
        );
        self.indexed_aliases.push(IndexedAlias {
            content,
            implementation: context.implementation_content,
            syntax: alias,
        });
        self.record_direct_implementation_member(context.implementation_content, binding);
    }

    fn index_function(
        &mut self,
        context: DeclarationIndexingContext,
        function: &'syntax FunctionDeclarationSyntax,
    ) {
        // A declaration scrap definition may be reached through more than one
        // presentation reference.  Its source span identifies the one syntax
        // occurrence within this compiler request, so it receives one semantic
        // binding no matter how many references expose it.
        if !self.claim_declaration_span(context.declaration_scope, function.span()) {
            if function.signature().fixity_modifier().is_some() {
                self.operator_metadata_indexer
                    .as_mut()
                    .expect("operator callables are re-exposed before metadata sealing")
                    .reexpose_callable(context.metadata_provider, function.span());
            }
            return;
        }

        let indexed = self.declarations.index_function_in_domain(
            context.domain,
            context.code_block_index,
            context.declaration_scope,
            function,
        );
        let placement = context.implementation_content.map_or(
            context.top_level_placement.function_placement(),
            IndexedFunctionPlacement::Implementation,
        );
        if function.signature().fixity_modifier().is_some() {
            let role = match placement {
                IndexedFunctionPlacement::Prelude | IndexedFunctionPlacement::Module(_) => {
                    OperatorCallableRole::Function
                }
                IndexedFunctionPlacement::Implementation(_) => {
                    OperatorCallableRole::ImplementationMember
                }
            };
            let exposed_declaration = self
                .declarations
                .reference_to_content(indexed.exposed_content());
            let callable_declaration = self
                .declarations
                .reference_to_content(indexed.function_content());
            self.operator_metadata_indexer
                .as_mut()
                .expect("operator callables are indexed before metadata sealing")
                .index_callable(
                    context.metadata_provider,
                    OperatorCallableSource::new(
                        function.signature(),
                        exposed_declaration,
                        callable_declaration,
                        role,
                        function.span(),
                    ),
                );
        }
        self.indexed_functions.push(IndexedFunction {
            binding: indexed.binding(),
            exposed_content: indexed.exposed_content(),
            function_content: indexed.function_content(),
            generic_content: indexed.generic_content(),
            signature_scope: indexed.signature_scope(),
            code_block_index: context.code_block_index,
            placement,
            syntax: function,
        });
        self.record_direct_implementation_member(context.implementation_content, indexed.binding());
    }

    fn index_interface(
        &mut self,
        context: DeclarationIndexingContext,
        interface: &'syntax InterfaceDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, interface.span()) {
            // A claimed occurrence may have been rejected before it allocated
            // requirement identities. Only successfully indexed interfaces
            // have callable shells that another provider path can re-expose.
            let module = self
                .declarations
                .scope(context.declaration_scope)
                .expect("a repeated interface retains its declaration scope")
                .owning_module();
            let was_indexed = self.indexed_interfaces.iter().any(|indexed| {
                indexed.syntax.span() == interface.span()
                    && self
                        .declarations
                        .binding_for_content(indexed.generic_content)
                        .is_some_and(|binding| binding.module() == module)
            });
            if was_indexed {
                for requirement in interface.body().requirements() {
                    let InterfaceRequirementSyntax::Function(requirement) = requirement;
                    if requirement.signature().fixity_modifier().is_some() {
                        self.operator_metadata_indexer
                            .as_mut()
                            .expect("operator requirements are re-exposed before metadata sealing")
                            .reexpose_callable(context.metadata_provider, requirement.span());
                    }
                }
            }
            return;
        }

        let indexed = match self.declarations.index_interface_in_domain(
            context.domain,
            context.code_block_index,
            context.declaration_scope,
            interface,
        ) {
            Ok(indexed) => indexed,
            Err(error) => {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "interface cannot shadow synthesized `This`",
                    Label::new(
                        error.span(),
                        "this name is reserved for the leading conforming-type parameter",
                    ),
                ));
                return;
            }
        };
        let declaration = self
            .declarations
            .reference_to_content(indexed.generic_content());
        let constructor = self
            .protocols
            .intern_constructor(
                &self.declarations,
                declaration,
                indexed.written_parameters().len() + 1,
                indexed.requirement_contents().to_vec().into_boxed_slice(),
            )
            .expect("a freshly indexed interface forms one valid protocol constructor");
        self.indexed_interfaces.push(IndexedInterface {
            generic_content: indexed.generic_content(),
            protocol_content: indexed.protocol_content(),
            constructor,
            this_parameter: indexed.this_parameter(),
            written_parameters: indexed.written_parameters().to_vec(),
            owning_implementation: context.implementation_content,
            syntax: interface,
        });
        for ((exposed_content, syntax), ordinal) in indexed
            .requirement_contents()
            .iter()
            .copied()
            .zip(interface.body().requirements())
            .zip(0..)
        {
            let InterfaceRequirementSyntax::Function(syntax) = syntax;
            let (generic_content, requirement_content, signature_scope) = match self
                .declarations
                .content(exposed_content)
                .expect("an indexed interface requirement should resolve")
                .kind()
            {
                DeclContentKind::Generic(generic) => (
                    Some(exposed_content),
                    generic.inner_content(),
                    generic.parameter_scope(),
                ),
                DeclContentKind::FunctionRequirement(_) => {
                    (None, exposed_content, indexed.requirement_scope())
                }
                _ => unreachable!("an interface requirement is callable content"),
            };
            let requirement = self
                .declarations
                .content(requirement_content)
                .expect("an indexed function requirement should resolve");
            let DeclContentKind::FunctionRequirement(requirement) = requirement.kind() else {
                unreachable!("generic requirement content wraps one callable requirement");
            };
            assert_eq!(requirement.ordinal(), ordinal);

            self.indexed_requirements.push(IndexedRequirement {
                exposed_content,
                requirement_content,
                generic_content,
                signature_scope,
                protocol_content: indexed.protocol_content(),
                syntax,
            });
            if syntax.signature().fixity_modifier().is_some() {
                let exposed_declaration = self.declarations.reference_to_content(exposed_content);
                let callable_declaration =
                    self.declarations.reference_to_content(requirement_content);
                self.operator_metadata_indexer
                    .as_mut()
                    .expect("operator requirements are indexed before metadata sealing")
                    .index_callable(
                        context.metadata_provider,
                        OperatorCallableSource::new(
                            syntax.signature(),
                            exposed_declaration,
                            callable_declaration,
                            OperatorCallableRole::InterfaceRequirement,
                            syntax.span(),
                        ),
                    );
            }
        }
        self.record_direct_implementation_member(context.implementation_content, indexed.binding());
    }

    fn index_implementation(
        &mut self,
        context: DeclarationIndexingContext,
        implementation: &'syntax ImplementationDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, implementation.span()) {
            let module = self
                .declarations
                .scope(context.declaration_scope)
                .expect("a repeated implementation retains its declaration scope")
                .owning_module();
            let indexed = self
                .indexed_implementations
                .iter()
                .copied()
                .find(|indexed| {
                    indexed.syntax.span() == implementation.span()
                        && self
                            .declarations
                            .binding_for_content(indexed.exposed_content)
                            .is_some_and(|binding| binding.module() == module)
                })
                .expect("a repeated implementation was indexed on its first presentation");
            self.index_declarations_in_scope(
                context.implementation_body(indexed.member_scope, indexed.implementation_content),
                implementation.body().declarations(),
            );
            return;
        }

        let indexed = self.declarations.index_implementation_in_domain(
            context.domain,
            context.code_block_index,
            context.declaration_scope,
            implementation,
        );
        self.indexed_implementations.push(IndexedImplementation {
            exposed_content: indexed.exposed_content(),
            implementation_content: indexed.implementation_content(),
            generic_content: indexed.generic_content(),
            telescope_scope: indexed.telescope_scope(),
            member_scope: indexed.member_scope(),
            owning_implementation: context.implementation_content,
            syntax: implementation,
        });

        self.index_declarations_in_scope(
            context.implementation_body(indexed.member_scope(), indexed.implementation_content()),
            implementation.body().declarations(),
        );
    }

    fn record_direct_implementation_member(
        &mut self,
        implementation_content: Option<DeclContentID>,
        member: DeclBindingID,
    ) {
        let Some(implementation_content) = implementation_content else {
            return;
        };
        self.declarations
            .record_implementation_member(implementation_content, member)
            .expect("a direct named declaration belongs to its indexed implementation scope");
    }

    /// Demands the normalized compile-time value of one transparent alias.
    ///
    /// The complete declaration reference is the key because substitutions
    /// will affect generic alias values. The current evaluator accepts the
    /// empty environment and a narrow type-producing subset: identifiers,
    /// qualified module types, authenticated `C.Ptr<T>` applications, and
    /// function types. Clients already use the durable specialization-shaped
    /// query boundary.
    fn query_alias_value(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        declaration: DeclRef,
    ) -> CompileTimeTerm {
        let query = SemanticQuery::AliasValue(declaration);
        let query_span = self.declaration_query_span(query);

        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::AliasValue(value) = *fact else {
                    panic!("an alias-value query must cache a compile-time term");
                };

                value
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span.expect("an alias query retains its declaration span"),
                        ),
                    )
                    .expect("a cold alias query begins one declaration inference root");
                let value = self.compute_alias_value(&root, declaration);
                let value = self.finish_declaration_inference(root, query_span, value);
                self.semantic_database
                    .finish(query, SemanticFact::AliasValue(value));

                value
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                self.recover_alias_value_cycle(cycle.path())
            }
        }
    }

    fn compute_alias_value(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> CompileTimeTerm {
        let indexed = self
            .indexed_aliases
            .iter()
            .copied()
            .find(|alias| alias.content == declaration.content())
            .expect("alias-value queries must target indexed alias content");

        if let Some(annotation) = indexed.syntax.annotation() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "alias type annotations are not supported by the prototype evaluator",
                    Label::new(
                        annotation.span(),
                        "remove this annotation until contextual compile-time checking is available",
                    ),
                ),
            );

            return CompileTimeTerm::error(self.types.type_classifier());
        }

        let binding = self
            .declarations
            .content(indexed.content)
            .and_then(|content| self.declarations.binding(content.binding()))
            .expect("an indexed alias retains its containing declaration scope");
        let value = self.evaluate_alias_initializer(
            inference_root,
            indexed.syntax,
            binding.containing_scope(),
        );
        if self
            .types
            .project_type_term(value)
            .ok()
            .and_then(|checked_type| {
                self.types
                    .structurally_contained_foreign_byte_region_kind(checked_type)
            })
            .is_some()
        {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "byte-region capabilities cannot be named by aliases",
                    Label::new(
                        indexed.syntax.value().span(),
                        "foreign declarations must name the authenticated capability directly",
                    ),
                ),
            );
            return CompileTimeTerm::error(self.types.type_classifier());
        }
        value
    }

    /// Evaluates the deliberately narrow first alias-initializer subset.
    ///
    /// Parsing accepts every ordinary expression form supported by the CST.
    /// Evaluation accepts an identifier, an exact qualified module type, the
    /// authenticated `C.Ptr<T>` application, or a recursively checked function
    /// or bracket-array type.
    /// Keeping all other rejection here makes the prototype boundary explicit
    /// without redefining Lace's expression grammar around current compiler
    /// capability.
    ///
    fn evaluate_alias_initializer(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        alias: &AliasDeclarationSyntax,
        starting_scope: ScopeID,
    ) -> CompileTimeTerm {
        let identifier = match alias.value().unparenthesized() {
            ExpressionSyntax::FunctionType(_)
            | ExpressionSyntax::ArrayType(_)
            | ExpressionSyntax::MemberAccess(_)
            | ExpressionSyntax::GenericApplication(_) => {
                return self
                    .resolve_rigid_type_expression(
                        inference_root,
                        alias.value(),
                        starting_scope,
                        &[],
                    )
                    .as_compile_time_term();
            }
            ExpressionSyntax::Identifier(identifier) => identifier,
            _ => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "alias `{}` uses a compile-time expression the prototype cannot evaluate yet",
                            alias.name().text()
                        ),
                        Label::new(
                            alias.value().span(),
                            "the alias evaluator accepts identifiers, qualified module types, C.Ptr applications, function types, and bracket-array types",
                        ),
                    ),
                );

                return CompileTimeTerm::error(self.types.type_classifier());
            }
        };
        let name = identifier.name().text();
        let lookup = self.declarations.lookup(starting_scope, name);

        let declaration = match lookup {
            NameLookup::NotFound => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("unknown name `{name}` in alias value"),
                        Label::new(
                            identifier.span(),
                            "this name is not bound in the alias scope",
                        ),
                    ),
                );

                return CompileTimeTerm::error(self.types.type_classifier());
            }
            NameLookup::Overloaded(overloads) => {
                self.report_overload_use_diagnostic(
                    inference_root,
                    &overloads,
                    Diagnostic::new(
                        Severity::Error,
                        format!("ambiguous name `{name}` in alias value"),
                        Label::new(
                            identifier.span(),
                            "more than one declaration has this name in the alias scope",
                        ),
                    ),
                );

                return CompileTimeTerm::error(self.types.type_classifier());
            }
            NameLookup::Unique(candidate) => candidate.declaration(),
        };
        let content_kind = self
            .declarations
            .content(declaration.content())
            .expect("lookup candidates should refer to indexed declaration content")
            .kind()
            .clone();

        match content_kind {
            DeclContentKind::BuiltinType(builtin_type) => {
                builtin_type.checked_type().as_compile_time_term()
            }
            DeclContentKind::CoreScalarType(scalar) => scalar.checked_type().as_compile_time_term(),
            DeclContentKind::CoreStringType(string) => string.checked_type().as_compile_time_term(),
            DeclContentKind::Struct(structure) => self
                .types
                .struct_type_for_declaration(structure.struct_id(), declaration)
                .expect("a selected struct declaration retains its canonical type")
                .as_compile_time_term(),
            DeclContentKind::Enum(enumeration) => self
                .types
                .enum_type_for_declaration(enumeration.enum_id(), declaration)
                .expect("a selected enum declaration retains its canonical type")
                .as_compile_time_term(),
            DeclContentKind::TargetCarrier(carrier) => {
                carrier.checked_type().as_compile_time_term()
            }
            DeclContentKind::ForeignByteRegionType(region) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "`{}` cannot be hidden behind an alias",
                            format_diagnostic_display(&self.types.display(region.checked_type())),
                        ),
                        Label::new(
                            identifier.span(),
                            "foreign declarations must name this capability type directly",
                        ),
                    ),
                );
                CompileTimeTerm::error(self.types.type_classifier())
            }
            DeclContentKind::Alias(_) => self.query_alias_value(Some(inference_root), declaration),
            DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::CompilerOperation(_)
            | DeclContentKind::ForeignByteRegionOperation(_)
            | DeclContentKind::TargetPointerConstructor(_)
            | DeclContentKind::Generic(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("alias value `{name}` does not denote a type"),
                        Label::new(identifier.span(), "this declaration is not a type value"),
                    ),
                );

                CompileTimeTerm::error(self.types.type_classifier())
            }
        }
    }

    /// Applies the rejecting cycle policy for transparent alias evaluation.
    ///
    /// The runtime reports the active dependency path in discovery order.  A
    /// closed cycle has no privileged starting edge, so diagnostics rotate it
    /// to the smallest declaration-content index.  The same source cycle then
    /// has one stable spelling even if a future root schedule discovers a
    /// different member first.
    fn recover_alias_value_cycle(&mut self, cycle: &[SemanticQuery]) -> CompileTimeTerm {
        let mut members = cycle
            .iter()
            .take(cycle.len().saturating_sub(1))
            .map(|query| match query {
                SemanticQuery::AliasValue(declaration) => *declaration,
                _ => panic!("an alias-value provider may depend only on other alias values"),
            })
            .collect::<Vec<_>>();
        assert!(!members.is_empty(), "an alias cycle must contain a query");
        let canonical_start = members
            .iter()
            .enumerate()
            .min_by_key(|(_, declaration)| declaration.content().index())
            .map(|(index, _)| index)
            .expect("the cycle should have a canonical starting member");
        members.rotate_left(canonical_start);

        let names = members
            .iter()
            .map(|declaration| {
                let (_, binding) = self.alias_binding(*declaration);
                binding
                    .name()
                    .text()
                    .unwrap_or("<anonymous alias>")
                    .to_owned()
            })
            .collect::<Vec<_>>();
        let mut closed_names = names.clone();
        closed_names.push(names[0].clone());
        let (primary_binding, _) = self.alias_binding(members[0]);
        let primary_span = self
            .declarations
            .diagnostic_span_for_binding(primary_binding)
            .expect("source aliases should retain a diagnostic span");
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            "recursive alias definition",
            Label::new(primary_span, "this alias participates in its own value"),
        );

        for declaration in members.iter().skip(1) {
            let (binding, _) = self.alias_binding(*declaration);
            let span = self
                .declarations
                .diagnostic_span_for_binding(binding)
                .expect("source aliases should retain a diagnostic span");
            diagnostic = diagnostic.with_secondary_label(Label::new(
                span,
                "this alias is another member of the cycle",
            ));
        }

        self.semantic_database.emit_diagnostic(
            diagnostic.with_note(format!("alias cycle: {}", closed_names.join(" -> "))),
        );

        CompileTimeTerm::error(self.types.type_classifier())
    }

    fn alias_binding(&self, declaration: DeclRef) -> (DeclBindingID, &DeclBinding) {
        let content = self
            .declarations
            .content(declaration.content())
            .expect("an alias cycle should contain indexed declaration content");
        assert!(
            matches!(content.kind(), DeclContentKind::Alias(_)),
            "an alias-value cycle should contain only alias content"
        );

        let binding = content.binding();
        let binding_record = self
            .declarations
            .binding_for_reference(declaration)
            .expect("alias content should retain its logical binding");

        (binding, binding_record)
    }

    fn index_declaration_scrap_reference(
        &mut self,
        context: DeclarationIndexingContext,
        reference: &ScrapReferenceSyntax,
    ) {
        let module = self
            .declarations
            .scope(context.declaration_scope)
            .expect("a declaration scrap reference retains its lexical scope")
            .owning_module();
        let Some(parsed_reference) =
            self.parsed_declaration_scrap_reference(module, context.code_block_index, reference)
        else {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                format!(
                    "unresolved declaration scrap reference `{}`",
                    reference.raw_name()
                ),
                Label::new(
                    reference.span(),
                    "semantic analysis needs parsed declaration definitions",
                ),
            ));

            return;
        };

        // Copy the small slice of references, not the syntax trees themselves,
        // so mutable indexing can proceed without assigning identity from Rust
        // addresses or cloned CST nodes.
        let definition_modules = parsed_reference
            .definition_modules()
            .iter()
            .map(|definition| (definition.code_block_index(), definition.body()))
            .collect::<Vec<_>>();

        for (definition_code_block_index, definition_module) in definition_modules {
            self.index_declarations_in_scope(
                context.scrap_definition(definition_code_block_index),
                definition_module.declarations(),
            );
        }
    }

    /// Demands canonical callable information without forcing a function body.
    ///
    /// The full declaration reference is the query key because generic
    /// substitutions can change every type in a callable signature. A
    /// specialized query combines the generic telescope with the separately
    /// checked unspecialized callable fact; it never rechecks source syntax or
    /// the wrapped function body.
    fn query_callable_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        declaration: DeclRef,
    ) -> CallableSignature {
        let query = SemanticQuery::CallableSignature(declaration);
        let query_span = self.declaration_query_span(query);

        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::CallableSignature(signature) = *fact else {
                    panic!("a callable-signature query must cache a callable signature");
                };

                signature
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        query_span.map_or(
                            InferenceRootBoundary::Synthetic,
                            InferenceRootBoundary::Declaration,
                        ),
                    )
                    .expect("a cold callable-signature query begins one declaration root");
                let signature = self.compute_callable_signature(&root, declaration);
                let signature = self.finish_declaration_inference(root, query_span, signature);
                self.semantic_database
                    .finish(query, SemanticFact::CallableSignature(signature.clone()));

                signature
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                self.recover_callable_signature_cycle(declaration, cycle.path())
            }
        }
    }

    /// Demands the dependent signature of one exposed generic declaration.
    fn query_generic_signature(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        declaration: DeclRef,
    ) -> GenericSignature {
        let query = SemanticQuery::GenericSignature(declaration);
        let query_span = self.declaration_query_span(query);

        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::GenericSignature(signature) = *fact else {
                    panic!("a generic-signature query must cache a generic signature");
                };

                signature
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span.expect("a generic query retains its declaration span"),
                        ),
                    )
                    .expect("a cold generic-signature query begins one declaration root");
                let signature = self.compute_generic_signature(&root, declaration);
                let signature = self.finish_declaration_inference(root, query_span, signature);
                self.semantic_database
                    .finish(query, SemanticFact::GenericSignature(signature.clone()));

                signature
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                panic!(
                    "generic-signature checking must be acyclic, but re-entered through {:?}",
                    cycle.path()
                )
            }
        }
    }

    fn compute_generic_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> GenericSignature {
        let source = self.indexed_generic_signature_source(declaration.content());
        let generic_content = self
            .declarations
            .content(declaration.content())
            .expect("an indexed generic declaration should resolve")
            .kind()
            .clone();
        let DeclContentKind::Generic(generic_content) = generic_content else {
            panic!("a generic-signature query must target generic content");
        };
        assert_eq!(
            generic_content.parameter_scope(),
            source.parameter_scope,
            "an indexed generic source and its content must agree on the completed telescope",
        );
        let ambient =
            self.rigid_environment_for_owner(inference_root, source.owning_implementation);
        let written_parameter_count = source.written_parameters.len();
        let mut telescope = self.check_written_generic_parameters(
            inference_root,
            WrittenGenericTelescopeInput {
                generic_declaration: declaration,
                parameter_syntax: source.written_parameters,
                parameter_bindings: &generic_content.parameters()[..written_parameter_count],
                ambient: &ambient,
                supports_requirements: source.supports_requirements,
            },
        );
        for (opaque_index, opaque) in source.opaque_parameters.iter().enumerate() {
            let complete_ordinal = written_parameter_count + opaque_index;
            assert_eq!(
                generic_content.parameters()[complete_ordinal],
                opaque.binding,
                "indexed hidden binders must form the telescope suffix in parameter order",
            );
            let binding = self
                .declarations
                .binding(opaque.binding)
                .expect("an indexed hidden generic parameter should resolve");
            let parameter_content = binding.outermost_content();
            let parameter_declaration = self
                .declarations
                .content(parameter_content)
                .expect("an indexed hidden generic parameter should retain content");
            let DeclContentKind::GenericParameter(parameter_kind) = parameter_declaration.kind()
            else {
                panic!("a hidden telescope binder must have generic-parameter content");
            };
            assert_eq!(parameter_kind.ordinal(), complete_ordinal);
            let parameter = DeclRef::new(parameter_content, declaration.substitutions());
            let term = CompileTimeTerm::RigidParameter(parameter);
            // Type diagnostics describe the source parameter that introduced
            // this rigid identity. The HIR dumper has its own `<some#N>`
            // presentation for distinguishing hidden binders; leaking that
            // debug spelling into a source error would ask programmers to
            // understand an implementation detail they cannot write.
            let display_name = format!("some type for parameter {}", opaque.parameter_name);
            let type_term = self
                .types
                .rigid_parameter_type(parameter, &display_name)
                .expect("a synthesized binder belongs to the semantic type owner");
            let signature = GenericParameterSignature {
                binding: opaque.binding,
                declaration: parameter,
                term,
                declared_type: self.types.type_classifier(),
                type_term: Some(type_term),
            };
            telescope.parameters.push(signature);

            if source.supports_requirements {
                let mut visible_parameters = ambient.parameters().to_vec();
                visible_parameters.extend_from_slice(&telescope.parameters);
                if let Some(proposition) = self.check_generic_conformance_proposition(
                    inference_root,
                    SpecializationArgument::CompileTime(term),
                    opaque.syntax.operand(),
                    source.parameter_scope,
                    &visible_parameters,
                ) {
                    telescope
                        .requirements
                        .push(GenericConformanceRequirement::new(
                            GenericConformanceRequirementRef::new(
                                declaration,
                                telescope.requirements.len(),
                            ),
                            proposition,
                            opaque.syntax.span(),
                        ));
                } else {
                    telescope.poisoned = true;
                }
            } else {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "argument-position `some` constraints are not checked in this declaration context yet",
                        Label::new(
                            opaque.syntax.span(),
                            "this hidden conformance requirement cannot yet be represented here",
                        ),
                    ),
                );
                telescope.poisoned = true;
            }
        }

        if source.supports_requirements {
            if let Some(where_clause) = source.where_clause {
                let mut complete_parameters = ambient.parameters().to_vec();
                complete_parameters.extend_from_slice(&telescope.parameters);
                let mut available_requirements = ambient.requirements().to_vec();
                available_requirements.extend_from_slice(&telescope.requirements);
                telescope.poisoned |= !self.check_generic_where_clause(
                    inference_root,
                    where_clause,
                    GenericWhereEnvironment {
                        generic_declaration: declaration,
                        scope: source.parameter_scope,
                        parameters: &complete_parameters,
                        available_requirements: &available_requirements,
                    },
                    &mut telescope.requirements,
                );
            }
        } else if let Some(where_clause) = source.where_clause {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "callable `where` constraints are not checked yet",
                    Label::new(
                        where_clause.span(),
                        "this callable constraint cannot yet participate in signature matching",
                    ),
                ),
            );
            telescope.poisoned = true;
        }

        let inner_declaration =
            DeclRef::new(generic_content.inner_content(), declaration.substitutions());

        GenericSignature {
            declaration,
            parameters: telescope.parameters,
            written_parameter_count,
            requirements: telescope.requirements,
            poisoned: telescope.poisoned,
            inner_declaration,
        }
    }

    fn indexed_generic_signature_source(
        &self,
        generic_content: DeclContentID,
    ) -> IndexedGenericSignatureSource<'syntax> {
        if let Some(indexed) = self
            .indexed_structs
            .iter()
            .find(|structure| structure.generic_content == Some(generic_content))
        {
            return IndexedGenericSignatureSource {
                written_parameters: indexed
                    .syntax
                    .generic_parameters()
                    .expect("indexed generic struct content retains written parameters")
                    .parameters(),
                opaque_parameters: Vec::new(),
                where_clause: None,
                parameter_scope: indexed.signature_scope,
                owning_implementation: None,
                supports_requirements: true,
            };
        }

        if let Some(indexed) = self
            .indexed_enums
            .iter()
            .find(|enumeration| enumeration.generic_content == Some(generic_content))
        {
            return IndexedGenericSignatureSource {
                written_parameters: indexed
                    .syntax
                    .generic_parameters()
                    .expect("indexed generic enum content retains written parameters")
                    .parameters(),
                opaque_parameters: Vec::new(),
                where_clause: None,
                parameter_scope: indexed.signature_scope,
                owning_implementation: None,
                supports_requirements: true,
            };
        }

        if let Some(indexed) = self
            .indexed_functions
            .iter()
            .copied()
            .find(|function| function.generic_content == Some(generic_content))
        {
            let owning_implementation = match indexed.placement {
                IndexedFunctionPlacement::Prelude | IndexedFunctionPlacement::Module(_) => None,
                IndexedFunctionPlacement::Implementation(implementation) => Some(implementation),
            };
            return IndexedGenericSignatureSource {
                written_parameters: indexed
                    .syntax
                    .generic_parameters()
                    .map(|parameters| parameters.parameters())
                    .unwrap_or_default(),
                opaque_parameters: self.indexed_opaque_parameter_sources(indexed),
                where_clause: indexed.syntax.where_clause(),
                parameter_scope: indexed.signature_scope,
                owning_implementation,
                supports_requirements: matches!(
                    indexed.placement,
                    IndexedFunctionPlacement::Prelude | IndexedFunctionPlacement::Module(_)
                ),
            };
        }

        let indexed = self
            .indexed_implementations
            .iter()
            .copied()
            .find(|implementation| implementation.generic_content == Some(generic_content))
            .expect(
                "generic-signature queries target indexed nominal types, functions, or implementations",
            );
        IndexedGenericSignatureSource {
            written_parameters: indexed
                .syntax
                .generic_parameters()
                .expect("indexed generic implementation content retains written parameters")
                .parameters(),
            opaque_parameters: Vec::new(),
            where_clause: None,
            parameter_scope: indexed.telescope_scope,
            owning_implementation: indexed.owning_implementation,
            supports_requirements: false,
        }
    }

    fn opaque_function_parameter_syntax(
        function: &'syntax FunctionDeclarationSyntax,
    ) -> Vec<(usize, &'syntax SomeExpressionSyntax)> {
        function
            .parameters()
            .parameters()
            .iter()
            .enumerate()
            .filter_map(|(parameter_ordinal, parameter)| {
                let ExpressionSyntax::Some(syntax) = parameter.type_expression()?.unparenthesized()
                else {
                    return None;
                };
                Some((parameter_ordinal, syntax.as_ref()))
            })
            .collect()
    }

    fn indexed_opaque_parameter_sources(
        &self,
        indexed: IndexedFunction<'syntax>,
    ) -> Vec<IndexedOpaqueParameterSource<'syntax>> {
        let function_content = self
            .declarations
            .content(indexed.function_content)
            .expect("an indexed function should retain function content");
        let DeclContentKind::Function(function) = function_content.kind() else {
            panic!("an indexed function must resolve to function content");
        };

        Self::opaque_function_parameter_syntax(indexed.syntax)
            .into_iter()
            .map(|(parameter_ordinal, syntax)| {
                let runtime_binding = function.parameters()[parameter_ordinal];
                let runtime_content = self
                    .declarations
                    .binding(runtime_binding)
                    .expect("an indexed runtime parameter binding should resolve")
                    .outermost_content();
                let runtime_content = self
                    .declarations
                    .content(runtime_content)
                    .expect("an indexed runtime parameter should retain content");
                let DeclContentKind::FunctionParameter(runtime_parameter) = runtime_content.kind()
                else {
                    panic!("a function parameter binding must expose parameter content");
                };
                let binding = runtime_parameter
                    .opaque_type_parameter()
                    .expect("a `some` annotation should retain its synthesized binder");

                IndexedOpaqueParameterSource {
                    parameter_ordinal,
                    parameter_name: indexed.syntax.parameters().parameters()[parameter_ordinal]
                        .internal_name()
                        .text(),
                    syntax,
                    binding,
                }
            })
            .collect()
    }

    /// Checks one written telescope beneath an explicit outer rigid context.
    ///
    /// The returned signature contains only the binders introduced by
    /// `generic_declaration`; outer parameters remain in `ambient`. Type
    /// annotations nevertheless resolve against the concatenated prefix, so a
    /// nested generic may refer to its enclosing interface or implementation
    /// without flattening the two declaration identities.
    fn check_written_generic_parameters(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        input: WrittenGenericTelescopeInput<'_>,
    ) -> CheckedGenericTelescope {
        let WrittenGenericTelescopeInput {
            generic_declaration,
            parameter_syntax,
            parameter_bindings,
            ambient,
            supports_requirements,
        } = input;
        assert_eq!(
            parameter_bindings.len(),
            parameter_syntax.len(),
            "indexed generic identities must parallel source parameters"
        );
        let duplicate_names =
            self.diagnose_duplicate_generic_parameters(inference_root, parameter_syntax);
        let mut parameters = Vec::with_capacity(parameter_syntax.len());
        let mut requirements = Vec::new();
        let mut poisoned = false;

        for (parameter_index, (syntax, binding)) in parameter_syntax
            .iter()
            .zip(parameter_bindings.iter().copied())
            .enumerate()
        {
            let parameter_content = self
                .declarations
                .binding(binding)
                .expect("an indexed generic parameter binding should resolve")
                .outermost_content();
            let parameter_declaration = self
                .declarations
                .content(parameter_content)
                .expect("an indexed generic parameter content should resolve");
            let DeclContentKind::GenericParameter(parameter_kind) = parameter_declaration.kind()
            else {
                panic!("a generic telescope must contain generic-parameter content");
            };
            let generic_content = self
                .declarations
                .content(generic_declaration.content())
                .expect("the owning generic declaration should resolve");
            let DeclContentKind::Generic(generic_content) = generic_content.kind() else {
                panic!("generic parameter checking requires generic owner content");
            };
            let complete_ordinal = generic_content
                .parameters()
                .iter()
                .position(|candidate| *candidate == binding)
                .expect("the checked binding belongs to its complete telescope");
            assert_eq!(
                parameter_kind.ordinal(),
                complete_ordinal,
                "the indexed parameter ordinal must parallel its complete telescope",
            );
            let parameter = DeclRef::new(parameter_content, generic_declaration.substitutions());
            let mut visible_parameters = ambient.parameters().to_vec();
            visible_parameters.extend_from_slice(&parameters);
            let annotation_environment = GenericTelescopeTypeEnvironment {
                annotation_scope: parameter_kind.annotation_scope(),
                visible_parameter_count: parameter_index,
                parameter_syntax,
                checked_parameters: &visible_parameters,
                duplicate_names: &duplicate_names,
            };
            let classification = if duplicate_names.contains(syntax.name().text()) {
                GenericParameterAnnotationClassification::Poisoned
            } else if let Some(annotation) = syntax.annotation() {
                if supports_requirements {
                    self.classify_generic_parameter_annotation(
                        inference_root,
                        annotation.expression(),
                        annotation_environment,
                    )
                } else {
                    GenericParameterAnnotationClassification::DeclaredType(
                        self.resolve_telescope_type_expression(
                            inference_root,
                            annotation.expression(),
                            annotation_environment,
                        ),
                    )
                }
            } else {
                GenericParameterAnnotationClassification::DeclaredType(self.types.type_classifier())
            };
            let interface_annotation = matches!(
                classification,
                GenericParameterAnnotationClassification::ConformanceShorthand
            );
            let declared_type = match classification {
                GenericParameterAnnotationClassification::DeclaredType(ty) => ty,
                GenericParameterAnnotationClassification::ConformanceShorthand => {
                    self.types.type_classifier()
                }
                GenericParameterAnnotationClassification::Poisoned => {
                    poisoned = true;
                    self.types.error()
                }
            };
            let declared_type = if let Some(kind) = self
                .types
                .structurally_contained_foreign_byte_region_kind(declared_type)
            {
                self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!(
                                "`{}` cannot classify a generic parameter",
                                kind.qualified_name(),
                            ),
                            Label::new(
                                syntax.span(),
                                "byte-region capabilities are not first-class compile-time or runtime values",
                            ),
                        ),
                    );
                self.types.error()
            } else {
                declared_type
            };
            let term = CompileTimeTerm::RigidParameter(parameter);
            let type_term = if self.types.is_builtin(declared_type, BuiltinType::Type) {
                Some(
                    self.types
                        .rigid_parameter_type(parameter, syntax.name().text())
                        .expect("indexed parameter identities belong to the semantic type owner"),
                )
            } else {
                None
            };

            let parameter_signature = GenericParameterSignature {
                binding,
                declaration: parameter,
                term,
                declared_type,
                type_term,
            };
            parameters.push(parameter_signature);

            if interface_annotation {
                let annotation = syntax.annotation().unwrap();
                let mut constraint_parameters = visible_parameters.clone();
                constraint_parameters.push(parameter_signature);
                if let Some(proposition) = self.check_generic_conformance_proposition(
                    inference_root,
                    SpecializationArgument::CompileTime(parameter_signature.term()),
                    annotation.expression(),
                    annotation_environment.annotation_scope,
                    &constraint_parameters,
                ) {
                    requirements.push(GenericConformanceRequirement::new(
                        GenericConformanceRequirementRef::new(
                            generic_declaration,
                            requirements.len(),
                        ),
                        proposition,
                        annotation.span(),
                    ));
                } else {
                    poisoned = true;
                }
            }
        }

        CheckedGenericTelescope {
            parameters,
            requirements,
            poisoned,
        }
    }

    /// Decides the dual-purpose annotation category without preferring either
    /// viable meaning merely because one was tested first.
    fn classify_generic_parameter_annotation(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: GenericTelescopeTypeEnvironment<'_>,
    ) -> GenericParameterAnnotationClassification {
        let (base, is_plain_identifier) = match expression.unparenthesized() {
            ExpressionSyntax::Identifier(identifier) => (identifier, true),
            ExpressionSyntax::GenericApplication(application) => {
                let ExpressionSyntax::Identifier(identifier) = application.base().unparenthesized()
                else {
                    return GenericParameterAnnotationClassification::DeclaredType(
                        self.resolve_telescope_type_expression(
                            inference_root,
                            expression,
                            environment,
                        ),
                    );
                };
                (identifier, false)
            }
            _ => {
                return GenericParameterAnnotationClassification::DeclaredType(
                    self.resolve_telescope_type_expression(inference_root, expression, environment),
                );
            }
        };
        let candidates = match self
            .declarations
            .lookup(environment.annotation_scope, base.name().text())
        {
            NameLookup::NotFound => Vec::new(),
            NameLookup::Unique(candidate) => vec![candidate.declaration()],
            NameLookup::Overloaded(overloads) => {
                match self.validated_overload_candidates(inference_root, &overloads) {
                    OverloadCandidateValidation::Invalid => {
                        return GenericParameterAnnotationClassification::Poisoned;
                    }
                    OverloadCandidateValidation::Valid(candidates) => candidates
                        .iter()
                        .map(|candidate| candidate.declaration())
                        .collect(),
                    OverloadCandidateValidation::Deferred => overloads
                        .candidates()
                        .iter()
                        .map(|candidate| candidate.declaration())
                        .collect(),
                }
            }
        };
        let interface_count = candidates
            .iter()
            .filter(|declaration| {
                self.protocols
                    .constructor_for_declaration(**declaration)
                    .is_some()
            })
            .count();
        let type_count = if is_plain_identifier {
            candidates
                .iter()
                .filter(|declaration| {
                    self.declaration_can_denote_type(**declaration, environment.checked_parameters)
                })
                .count()
        } else {
            0
        };

        match (interface_count, type_count) {
            (1, 0) => GenericParameterAnnotationClassification::ConformanceShorthand,
            (0, 1) => GenericParameterAnnotationClassification::DeclaredType(
                self.resolve_telescope_type_expression(inference_root, expression, environment),
            ),
            (0, 0) => GenericParameterAnnotationClassification::DeclaredType(
                self.resolve_telescope_type_expression(inference_root, expression, environment),
            ),
            _ => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "generic parameter annotation `{}` is ambiguous",
                            base.name().text()
                        ),
                        Label::new(
                            expression.span(),
                            "this annotation does not uniquely select one type or interface meaning",
                        ),
                    ),
                );
                GenericParameterAnnotationClassification::Poisoned
            }
        }
    }

    fn declaration_can_denote_type(
        &self,
        declaration: DeclRef,
        parameters: &[GenericParameterSignature],
    ) -> bool {
        match self
            .declarations
            .content(declaration.content())
            .expect("lookup candidates resolve in the declaration inventory")
            .kind()
        {
            DeclContentKind::BuiltinType(_)
            | DeclContentKind::CoreScalarType(_)
            | DeclContentKind::CoreStringType(_)
            | DeclContentKind::Struct(_)
            | DeclContentKind::Enum(_)
            | DeclContentKind::TargetCarrier(_)
            | DeclContentKind::ForeignByteRegionType(_)
            | DeclContentKind::Alias(_) => true,
            DeclContentKind::GenericParameter(_) => parameters.iter().any(|parameter| {
                parameter.declaration().content() == declaration.content()
                    && parameter.type_term().is_some()
            }),
            DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CompilerOperation(_)
            | DeclContentKind::ForeignByteRegionOperation(_)
            | DeclContentKind::Generic(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::TargetPointerConstructor(_) => false,
        }
    }

    fn check_generic_where_clause(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        where_clause: &WhereClauseSyntax,
        environment: GenericWhereEnvironment<'_>,
        requirements: &mut Vec<GenericConformanceRequirement>,
    ) -> bool {
        let GenericWhereEnvironment {
            generic_declaration,
            scope,
            parameters,
            available_requirements,
        } = environment;
        let mut valid = true;
        for constraint in where_clause.constraints() {
            let WhereConstraintSyntax::Conformance(constraint) = constraint;
            let environment = FunctionBodyEnvironment {
                body_scope: scope,
                exit_target: None,
                generic_parameters: parameters,
                generic_requirements: available_requirements,
                function_parameters: &[],
                local_binding_identities: None,
                match_pattern_bindings: None,
                local_bindings: None,
                current_local_introductions: &[],
            };
            let Some(subject) = self.pre_check_compile_time_argument(
                inference_root,
                constraint.subject(),
                &environment,
                None,
            ) else {
                valid = false;
                continue;
            };
            let Some(proposition) = self.check_generic_conformance_proposition(
                inference_root,
                subject,
                constraint.interface_expression(),
                scope,
                parameters,
            ) else {
                valid = false;
                continue;
            };
            if let Some(previous) = requirements
                .iter()
                .find(|requirement| requirement.proposition() == proposition)
            {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "duplicate generic conformance requirement",
                        Label::new(constraint.span(), "this proposition is already required"),
                    )
                    .with_secondary_label(Label::new(
                        previous.source_span(),
                        "the first equivalent requirement is written here",
                    )),
                );
                valid = false;
                continue;
            }
            requirements.push(GenericConformanceRequirement::new(
                GenericConformanceRequirementRef::new(generic_declaration, requirements.len()),
                proposition,
                constraint.span(),
            ));
        }
        valid
    }

    fn check_generic_callable_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        indexed: IndexedFunction<'syntax>,
        parameters: &[GenericParameterSignature],
        contextual_this_type: Option<CheckedTypeTerm>,
    ) -> CallableSignature {
        let function = indexed.syntax;
        let mut opaque_parameter_types = vec![None; function.parameters().parameters().len()];
        for source in self.indexed_opaque_parameter_sources(indexed) {
            let parameter = parameters
                .iter()
                .find(|parameter| parameter.binding() == source.binding)
                .expect("the complete generic signature should contain each hidden binder");
            opaque_parameter_types[source.parameter_ordinal] = Some(
                parameter
                    .type_term()
                    .expect("an argument-position `some` binder is type-valued"),
            );
        }
        self.check_callable_signature_syntax(
            inference_root,
            function.signature(),
            CallableSignatureCheckingContext {
                inout_surface: match indexed.placement {
                    IndexedFunctionPlacement::Prelude | IndexedFunctionPlacement::Module(_) => {
                        CallableInoutSurface::DirectFunction
                    }
                    IndexedFunctionPlacement::Implementation(_) => {
                        CallableInoutSurface::ImplementationMember
                    }
                },
                signature_scope: indexed.signature_scope,
                generic_parameters: parameters,
                contextual_this_type,
                opaque_parameter_types: &opaque_parameter_types,
            },
        )
    }

    fn diagnose_duplicate_generic_parameters(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        parameters: &[GenericParameterSyntax],
    ) -> HashSet<String> {
        let duplicate_names = Self::duplicate_generic_parameter_names(parameters);
        let mut first_bindings = HashMap::<String, Span>::new();

        for parameter in parameters {
            let name = parameter.name().text();
            if let Some(first_span) = first_bindings.get(name) {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("duplicate generic parameter `{name}`"),
                        Label::new(parameter.name().span(), "this name is repeated"),
                    )
                    .with_secondary_label(Label::new(*first_span, "first declared here")),
                );
            } else {
                first_bindings.insert(name.to_owned(), parameter.name().span());
            }
        }

        duplicate_names
    }

    /// Collects duplicate telescope spellings without producing diagnostics.
    ///
    /// Generic-signature checking owns the one source diagnostic. The separate
    /// callable-signature fact still needs the same recovery classification,
    /// but demanding it must not emit a duplicate error for the same binder.
    fn duplicate_generic_parameter_names(parameters: &[GenericParameterSyntax]) -> HashSet<String> {
        let mut seen = HashSet::new();
        let mut duplicates = HashSet::new();

        for parameter in parameters {
            let name = parameter.name().text();
            if !seen.insert(name) {
                duplicates.insert(name.to_owned());
            }
        }

        duplicates
    }

    fn compute_callable_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> CallableSignature {
        if declaration.substitutions() != self.declarations.empty_substitutions() {
            return self.compute_specialized_callable_signature(inference_root, declaration);
        }

        if let Some(DeclContentKind::ForeignFunction(foreign)) = self
            .declarations
            .content(declaration.content())
            .map(DeclContent::kind)
        {
            return foreign.signature().clone();
        }

        if let Some(DeclContentKind::CompilerOperation(operation)) = self
            .declarations
            .content(declaration.content())
            .map(DeclContent::kind)
        {
            return operation.signature().clone();
        }

        if let Some(DeclContentKind::KernelIntrinsic(intrinsic)) = self
            .declarations
            .content(declaration.content())
            .map(DeclContent::kind)
        {
            let signature = intrinsic.checked_signature();
            return CallableSignature {
                parameters: signature
                    .parameters()
                    .iter()
                    .map(|parameter| {
                        if let Some(label) = parameter.external_label() {
                            CallableParameterSignature::new(
                                Some(label.to_owned()),
                                ParameterPassingMode::Value,
                                parameter.checked_type(),
                            )
                        } else {
                            CallableParameterSignature::unlabeled(parameter.checked_type())
                        }
                    })
                    .collect(),
                effects: CallableEffects::SAFE,
                return_type: signature.return_type(),
                poisoned: false,
            };
        }

        let indexed = self
            .indexed_functions
            .iter()
            .copied()
            .find(|function| function.function_content == declaration.content())
            .expect("callable-signature queries must target indexed function content");

        let Some(generic_content) = indexed.generic_content else {
            // The syntax alone cannot recover which logical module indexed a
            // declaration. That distinction matters when one environment
            // module is assembled from public and private physical parts: a
            // nongeneric signature must resolve through its recorded owning
            // scope just as its body and every generic signature already do.
            return match indexed.placement {
                IndexedFunctionPlacement::Prelude | IndexedFunctionPlacement::Module(_) => {
                    self.check_function_signature(inference_root, indexed)
                }
                IndexedFunctionPlacement::Implementation(implementation) => {
                    let implementation = self
                        .indexed_implementations
                        .iter()
                        .find(|indexed| indexed.implementation_content == implementation)
                        .expect("an implementation member retains its indexed owner")
                        .exposed_content;
                    let declaration = self.declarations.reference_to_content(implementation);
                    let implementation =
                        self.query_implementation_signature(Some(inference_root), declaration);
                    self.check_callable_signature_syntax(
                        inference_root,
                        indexed.syntax.signature(),
                        CallableSignatureCheckingContext {
                            inout_surface: CallableInoutSurface::ImplementationMember,
                            signature_scope: indexed.signature_scope,
                            generic_parameters: implementation.parameters(),
                            contextual_this_type: Some(implementation.target_type()),
                            opaque_parameter_types: &[],
                        },
                    )
                }
            };
        };
        let outer_declaration = self.declarations.reference_to_content(generic_content);
        let generic_signature =
            self.query_generic_signature(Some(inference_root), outer_declaration);
        assert_eq!(
            generic_signature.inner_declaration(),
            declaration,
            "an inner callable signature must be checked beneath its indexed generic",
        );
        let ambient = match indexed.placement {
            IndexedFunctionPlacement::Prelude | IndexedFunctionPlacement::Module(_) => {
                RigidGenericEnvironment::default()
            }
            IndexedFunctionPlacement::Implementation(implementation) => {
                let implementation = self
                    .indexed_implementations
                    .iter()
                    .find(|indexed| indexed.implementation_content == implementation)
                    .expect("an implementation member retains its indexed owner")
                    .exposed_content;
                let declaration = self.declarations.reference_to_content(implementation);
                let signature =
                    self.query_implementation_signature(Some(inference_root), declaration);
                RigidGenericEnvironment::from_parameters(signature.parameters())
            }
        };
        let visible = ambient.extend(
            generic_signature.parameters(),
            generic_signature.requirements(),
        );
        let contextual_this_type = match indexed.placement {
            IndexedFunctionPlacement::Prelude | IndexedFunctionPlacement::Module(_) => None,
            IndexedFunctionPlacement::Implementation(implementation) => {
                let implementation = self
                    .indexed_implementations
                    .iter()
                    .find(|indexed| indexed.implementation_content == implementation)
                    .expect("an implementation member retains its indexed owner")
                    .exposed_content;
                let declaration = self.declarations.reference_to_content(implementation);
                Some(
                    self.query_implementation_signature(Some(inference_root), declaration)
                        .target_type(),
                )
            }
        };

        self.check_generic_callable_signature(
            inference_root,
            indexed,
            visible.parameters(),
            contextual_this_type,
        )
    }

    /// Instantiates a generic callable template under one canonical frame.
    ///
    /// The frame contains normalized arguments, while the template retains the
    /// empty-context identities of its rigid parameters. Overlaying those exact
    /// identities makes nested selection safe: an outer environment may have
    /// recontextualized the applied generic, but cannot change which template
    /// binder each callable type denotes. External labels are invariant source
    /// contract and copy exactly while checked types are instantiated.
    ///
    fn compute_specialized_callable_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> CallableSignature {
        let frame = self
            .declarations
            .substitution_environment(declaration.substitutions())
            .expect("a checked declaration reference should retain a valid environment")
            .clone();
        let generic = frame
            .generic()
            .expect("a non-empty specialization environment should have a generic frame");
        let generic_content = self
            .declarations
            .content(generic.content())
            .expect("a specialization frame should name valid generic content");
        let DeclContentKind::Generic(generic_kind) = generic_content.kind() else {
            panic!("a specialization frame must name generic declaration content");
        };
        assert_eq!(
            generic_kind.inner_content(),
            declaration.content(),
            "a specialized callable frame must apply the generic wrapping its function content",
        );
        let template_declaration =
            DeclRef::new(generic.content(), self.declarations.empty_substitutions());
        let template = self.query_generic_signature(Some(inference_root), template_declaration);
        assert_eq!(
            template.parameters().len(),
            frame.arguments().len(),
            "a canonical specialization frame must parallel its generic telescope",
        );
        let template_callable =
            self.query_callable_signature(Some(inference_root), template.inner_declaration());

        let normalizer = CompileTimeNormalizer::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        );
        let mut environment = normalizer
            .environment_for(declaration.substitutions())
            .expect("a checked specialization frame should normalize");
        for (parameter, argument) in template.parameters().iter().zip(frame.arguments()) {
            environment = environment.with_substitution(parameter.declaration(), argument.clone());
        }
        let instantiate = |checked_type| {
            normalizer
                .normalize_checked_type(checked_type, &environment)
                .expect("a successfully checked generic argument must instantiate callable types")
        };
        let return_type = instantiate(template_callable.return_type());
        let parameters = template_callable
            .parameters()
            .iter()
            .map(|parameter| {
                CallableParameterSignature::new(
                    parameter.external_label().map(str::to_owned),
                    parameter.passing_mode(),
                    instantiate(parameter.checked_type()),
                )
            })
            .collect();

        CallableSignature {
            parameters,
            effects: template_callable.effects(),
            return_type,
            poisoned: template_callable.contains_error(),
        }
    }

    fn check_function_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        indexed: IndexedFunction<'syntax>,
    ) -> CallableSignature {
        self.check_callable_signature_syntax(
            inference_root,
            indexed.syntax.signature(),
            CallableSignatureCheckingContext {
                inout_surface: CallableInoutSurface::DirectFunction,
                signature_scope: indexed.signature_scope,
                generic_parameters: &[],
                contextual_this_type: None,
                opaque_parameter_types: &[],
            },
        )
    }

    /// Checks one definition or requirement signature under explicit context.
    fn check_callable_signature_syntax(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        signature: &FunctionSignatureSyntax,
        context: CallableSignatureCheckingContext<'_>,
    ) -> CallableSignature {
        let CallableSignatureCheckingContext {
            inout_surface,
            signature_scope,
            generic_parameters,
            contextual_this_type,
            opaque_parameter_types,
        } = context;
        let source_parameters = signature.parameters().parameters();
        let parameters_are_unique =
            self.validate_callable_parameter_names(inference_root, source_parameters);
        for parameter in source_parameters {
            let Some(PassingModeSyntax::Inout(marker)) = parameter.passing_mode() else {
                continue;
            };
            let restriction = if !matches!(inout_surface, CallableInoutSurface::DirectFunction) {
                Some(format!(
                    "{} declarations do not support `inout` parameters yet",
                    inout_surface.description(),
                ))
            } else if parameter.internal_name().text() == "this" {
                Some("a `this` parameter cannot use the `inout` mode".to_owned())
            } else if signature.fixity_modifier().is_some() {
                Some("operator functions do not support `inout` parameters yet".to_owned())
            } else {
                None
            };
            if let Some(message) = restriction {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        message,
                        Label::new(
                            marker.span(),
                            "direct `inout` is currently limited to ordinary named functions",
                        ),
                    ),
                );
            }
        }
        let parameters = source_parameters
            .iter()
            .enumerate()
            .map(|(parameter_ordinal, parameter)| {
                let checked_type = if let Some(type_expression) = parameter.type_expression() {
                    if let Some(opaque_type) = opaque_parameter_types
                        .get(parameter_ordinal)
                        .copied()
                        .flatten()
                    {
                        assert!(matches!(
                            type_expression.unparenthesized(),
                            ExpressionSyntax::Some(_)
                        ));
                        opaque_type
                    } else if let ExpressionSyntax::Any(_) = type_expression.unparenthesized() {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "`any` interface types are not implemented yet",
                                Label::new(
                                    type_expression.span(),
                                    "existential interface values are valid Lace syntax but remain outside the prototype's semantic surface",
                                ),
                            ),
                        );
                        self.types.error()
                    } else {
                        self.resolve_rigid_type_expression(
                            inference_root,
                            type_expression,
                            signature_scope,
                            generic_parameters,
                        )
                    }
                } else if parameter.internal_name().text() == "this" {
                    if let Some(contextual_this_type) = contextual_this_type {
                        contextual_this_type
                    } else {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "an elided `this` type requires an interface or implementation context",
                                Label::new(
                                    parameter.span(),
                                    "write an explicit parameter type in this callable declaration",
                                ),
                            ),
                        );
                        self.types.error()
                    }
                } else {
                    let name = parameter.internal_name().text();
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!("parameter `{name}` must declare a type"),
                            Label::new(
                                parameter.span(),
                                "only `this` may use a contextual implementation type",
                            ),
                        ),
                    );
                    self.types.error()
                };

                let checked_type =
                    if let Some(kind) = self
                        .types
                        .structurally_contained_foreign_byte_region_kind(checked_type)
                    {
                        if self.types.foreign_byte_region_kind(checked_type) == Some(kind)
                            && matches!(inout_surface, CallableInoutSurface::ForeignFunction)
                            && parameter.passing_mode().is_none()
                        {
                            checked_type
                        } else {
                            self.emit_inference_diagnostic(
                                inference_root,
                                Diagnostic::new(
                                    Severity::Error,
                                    format!(
                                        "`{}` is only valid as a value-mode foreign parameter",
                                        kind.qualified_name(),
                                    ),
                                    Label::new(
                                        parameter.span(),
                                        "this declaration position cannot contain a byte-region capability",
                                    ),
                                ),
                            );
                            self.types.error()
                        }
                    } else {
                        checked_type
                    };

                CallableParameterSignature::new(
                    parameter
                        .external_label()
                        .map(|label| label.text().to_owned()),
                    canonical_parameter_passing_mode(parameter.passing_mode()),
                    checked_type,
                )
            })
            .collect();
        let return_type = if let Some(return_type_clause) = signature.return_type() {
            let expression = return_type_clause.type_expression();
            match expression.unparenthesized() {
                ExpressionSyntax::Some(_) => {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "`some` result types are not implemented yet",
                            Label::new(
                                expression.span(),
                                "result-position opaque types are valid Lace syntax but lack semantic support",
                            ),
                        ),
                    );
                    self.types.error()
                }
                ExpressionSyntax::Any(_) => {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "`any` interface types are not implemented yet",
                            Label::new(
                                expression.span(),
                                "existential interface values are valid Lace syntax but remain outside the prototype's semantic surface",
                            ),
                        ),
                    );
                    self.types.error()
                }
                _ => self.resolve_rigid_type_expression(
                    inference_root,
                    expression,
                    signature_scope,
                    generic_parameters,
                ),
            }
        } else {
            self.types.unit()
        };
        let return_type = if let Some(kind) = self
            .types
            .structurally_contained_foreign_byte_region_kind(return_type)
        {
            let span = signature
                .return_type()
                .map_or(signature.span(), |result| result.type_expression().span());
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!("`{}` cannot be a function result", kind.qualified_name()),
                    Label::new(
                        span,
                        "byte-region capabilities exist only as direct foreign-call operands",
                    ),
                ),
            );
            self.types.error()
        } else {
            return_type
        };
        // A module-level generic owns its trailing constraints in the outer
        // `GenericSignature`; callable checking therefore has no independent
        // constraint payload to elaborate here.
        let poisoned = !parameters_are_unique;
        let effects = if signature.unsafe_token().is_some() {
            CallableEffects::UNSAFE
        } else {
            CallableEffects::SAFE
        };

        CallableSignature {
            parameters,
            effects,
            return_type,
            poisoned,
        }
    }

    /// Validates the independent internal-name and external-label namespaces.
    ///
    /// Internal names introduce body bindings, whereas present external labels
    /// participate in callable identity. Equal spellings across those two
    /// namespaces are valid; only repetitions within one namespace diagnose.
    ///
    fn validate_callable_parameter_names(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        parameters: &[ParameterSyntax],
    ) -> bool {
        let mut first_internal_names = HashMap::<String, Span>::new();
        let mut first_external_labels = HashMap::<String, Span>::new();
        let mut valid = true;

        for parameter in parameters {
            let internal_name = parameter.internal_name();
            if let Some(first_span) = first_internal_names.get(internal_name.text()) {
                valid = false;
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "duplicate internal parameter name `{}`",
                            internal_name.text()
                        ),
                        Label::new(internal_name.span(), "this internal name is repeated"),
                    )
                    .with_secondary_label(Label::new(*first_span, "first declared here")),
                );
            } else {
                first_internal_names.insert(internal_name.text().to_owned(), internal_name.span());
            }

            let Some(external_label) = parameter.external_label() else {
                continue;
            };
            if let Some(first_span) = first_external_labels.get(external_label.text()) {
                valid = false;
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "duplicate external parameter label `{}`",
                            external_label.text()
                        ),
                        Label::new(external_label.span(), "this external label is repeated"),
                    )
                    .with_secondary_label(Label::new(*first_span, "first declared here")),
                );
            } else {
                first_external_labels
                    .insert(external_label.text().to_owned(), external_label.span());
            }
        }

        valid
    }

    fn resolve_rigid_type_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        starting_scope: ScopeID,
        generic_parameters: &[GenericParameterSignature],
    ) -> CheckedTypeTerm {
        self.resolve_type_expression(
            inference_root,
            expression,
            TypeExpressionResolutionEnvironment::Scoped {
                starting_scope,
                generic_parameters,
            },
        )
    }

    /// Resolves a type expression within one sequential function-body scope.
    ///
    /// Unlike declaration-signature resolution, this entry point retains the
    /// active local prefix. A local value categorically shadows an imported
    /// module namespace throughout a recursive type expression, even though a
    /// local value cannot itself provide type members.
    fn resolve_body_type_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> CheckedTypeTerm {
        self.resolve_type_expression(
            inference_root,
            expression,
            TypeExpressionResolutionEnvironment::Body {
                starting_scope: environment.body_scope,
                generic_parameters: environment.generic_parameters,
                local_bindings: environment.local_bindings,
                match_pattern_bindings: environment.match_pattern_bindings,
            },
        )
    }

    /// Resolves the recursively closed type-expression subset.
    ///
    /// Parentheses, `()`, and nonempty tuple types have their ordinary structural
    /// meanings. Identifiers use the selected lexical environment. A single
    /// member access whose unshadowed head resolves to a module uses exact
    /// direct-member type lookup; other member bases retain their ordinary
    /// value or unsupported type-member meaning. Generic application admits
    /// source nominal struct declarations, the exact authenticated `Tuple` and
    /// `Core.Array` families, and the target-owned `C.Ptr` constructor.
    /// Contextual `Array [N] T` syntax performs the same lexical lookup and
    /// exact Core identity check before folding its dimensions around the
    /// element type; the parser's semi-keyword decision grants no authority.
    /// Qualified source nominal applications follow the same direct-module
    /// selection as their non-generic counterparts; same-spelled declarations
    /// receive no compiler privilege. Function types recursively preserve the
    /// same environment for every parameter and result, including body-local
    /// and telescope shadowing. Other expression categories remain explicit
    /// capability diagnostics rather than being reinterpreted as types.
    ///
    fn resolve_type_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> CheckedTypeTerm {
        let expression = expression.unparenthesized();
        let checked = if self.scalar_claim_builtin_type_depth > 0
            && is_exact_builtin_lace_int_term(expression)
        {
            self.checked_kernel
                .expect("scalar claims authenticate after kernel bootstrap")
                .primitive_type_declarations()
                .checked_type(KernelPrimitiveTypeRole::Int, &self.types)
        } else if matches!(
            expression,
            ExpressionSyntax::Tuple(tuple) if tuple.elements().is_empty()
        ) {
            self.types.unit()
        } else {
            match expression {
                ExpressionSyntax::Tuple(tuple) => {
                    self.resolve_tuple_type_elements(inference_root, tuple.elements(), environment)
                }
                ExpressionSyntax::Identifier(identifier) => {
                    if let Some(local) =
                        environment.active_local_type_shadow(identifier.name().text())
                    {
                        self.diagnose_local_type_shadow(inference_root, identifier, local)
                    } else {
                        self.resolve_type_identifier_in_environment(
                            inference_root,
                            identifier,
                            environment,
                        )
                    }
                }
                ExpressionSyntax::FunctionType(function_type) => self
                    .resolve_function_type_expression(inference_root, function_type, environment),
                ExpressionSyntax::ArrayType(array) => {
                    self.resolve_array_type_expression(inference_root, array, environment)
                }
                ExpressionSyntax::MemberAccess(member) => {
                    match self.select_qualified_type_member(
                        inference_root,
                        member,
                        expression,
                        environment,
                    ) {
                        Some(selection) => self.project_qualified_module_type_member(
                            inference_root,
                            selection,
                            member,
                        ),
                        None => self.types.error(),
                    }
                }
                ExpressionSyntax::GenericApplication(application) => self
                    .resolve_generic_type_application(
                        inference_root,
                        application,
                        expression,
                        environment,
                    ),
                _ => self.diagnose_unsupported_type_expression(inference_root, expression),
            }
        };

        if !checked.contains_error() {
            self.checked_type_expressions
                .push(CheckedTypeExpressionOccurrence {
                    span: expression.span(),
                    checked_type: checked,
                });
        }
        checked
    }

    /// Resolves and canonicalizes one written structural tuple type.
    ///
    /// Element expressions retain their source positions until the type store
    /// has classified every result as a data type. This keeps a user-authored
    /// universe or other non-runtime type from crossing a fallible semantic
    /// boundary through an internal assertion.
    fn resolve_tuple_type_elements(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        elements: &[ExpressionSyntax],
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> CheckedTypeTerm {
        let checked_elements = elements
            .iter()
            .map(|element| self.resolve_type_expression(inference_root, element, environment))
            .collect::<Vec<_>>();
        match self.types.intern_tuple_type(checked_elements) {
            Ok(tuple) => tuple,
            Err(TypeStoreError::TupleElementIsNotDataType {
                ordinal,
                element_type,
            }) => {
                let type_name = format_diagnostic_display(&self.types.display(*element_type));
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "tuple types require data-type elements",
                        Label::new(
                            elements[ordinal].span(),
                            format!("`{type_name}` does not classify runtime data values"),
                        ),
                    ),
                );
                self.types.error()
            }
            Err(error) => {
                panic!("resolved tuple type elements share one semantic owner: {error}")
            }
        }
    }

    /// Diagnoses a sequential local that blocks outer type or module meaning.
    fn diagnose_local_type_shadow(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        identifier: &IdentifierExpressionSyntax,
        local: ActiveLocalTypeShadow,
    ) -> CheckedTypeTerm {
        if local.stored_type.contains_error() {
            return self.types.error();
        }
        let name = identifier.name().text();
        let stored_type = format_diagnostic_display(&self.types.display(local.stored_type));
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!("local binding `{name}` does not denote a type"),
                Label::new(
                    identifier.span(),
                    format!("this name resolves to a local place storing `{stored_type}`"),
                ),
            )
            .with_secondary_label(Label::new(
                local.introduction_span,
                "the local binding is introduced here",
            )),
        );
        self.types.error()
    }

    /// Selects one exact direct module member after preserving shadow precedence.
    fn select_qualified_type_member(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        member: &MemberAccessExpressionSyntax,
        enclosing_expression: &ExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> Option<QualifiedTypeMemberSelection> {
        let ExpressionSyntax::Identifier(base) = member.base().unparenthesized() else {
            self.diagnose_unsupported_type_expression(inference_root, enclosing_expression);
            return None;
        };
        if let Some(local) = environment.active_local_type_shadow(base.name().text()) {
            self.diagnose_local_type_shadow(inference_root, base, local);
            return None;
        }
        if let TypeExpressionResolutionEnvironment::Telescope(telescope) = environment {
            if let Some(parameter) = telescope
                .parameter_syntax
                .iter()
                .find(|parameter| parameter.name().text() == base.name().text())
            {
                let resolved =
                    self.resolve_type_identifier_in_environment(inference_root, base, environment);
                if !resolved.contains_error() {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!(
                                "generic parameter `{}` does not provide type members",
                                base.name().text(),
                            ),
                            Label::new(
                                member.span(),
                                "this base is a type parameter, not a module namespace",
                            ),
                        )
                        .with_secondary_label(Label::new(
                            parameter.name().span(),
                            "parameter declared here",
                        )),
                    );
                }
                return None;
            }
        }
        if let NameLookup::Unique(candidate) = self
            .declarations
            .lookup(environment.starting_scope(), base.name().text())
        {
            let declaration = candidate.declaration();
            let declaration_kind = self
                .declarations
                .content(declaration.content())
                .map(|content| content.kind());
            if matches!(declaration_kind, Some(DeclContentKind::GenericParameter(_))) {
                let diagnostic = Diagnostic::new(
                    Severity::Error,
                    format!(
                        "generic parameter `{}` does not provide type members",
                        base.name().text(),
                    ),
                    Label::new(
                        member.span(),
                        "this base is a type parameter, not a module namespace",
                    ),
                );
                let diagnostic = match self.diagnostic_name_span_for_declaration(declaration) {
                    Some(span) => {
                        diagnostic.with_secondary_label(Label::new(span, "parameter declared here"))
                    }
                    None => diagnostic,
                };
                self.emit_inference_diagnostic(inference_root, diagnostic);
                return None;
            }
            if matches!(
                declaration_kind,
                Some(DeclContentKind::FunctionParameter(_))
            ) {
                let diagnostic = Diagnostic::new(
                    Severity::Error,
                    format!(
                        "function parameter `{}` does not provide type members",
                        base.name().text()
                    ),
                    Label::new(
                        member.span(),
                        "this base is a runtime value, not a module namespace",
                    ),
                );
                let diagnostic = match self.diagnostic_name_span_for_declaration(declaration) {
                    Some(span) => {
                        diagnostic.with_secondary_label(Label::new(span, "parameter declared here"))
                    }
                    None => diagnostic,
                };
                self.emit_inference_diagnostic(inference_root, diagnostic);
                return None;
            }
        }
        let Some(module) =
            self.visible_module_namespace(environment.starting_scope(), base.name().text())
        else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "qualified type base `{}` is not a visible module namespace",
                        base.name().text(),
                    ),
                    Label::new(
                        base.span(),
                        "import the module or choose a visible module namespace",
                    ),
                ),
            );
            return None;
        };

        let module_spelling = base.name().text();
        let member_name = member.member().text();
        let lookup = self.lookup_direct_module_member(module, member_name);
        let declaration = match lookup {
            NameLookup::NotFound => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("module `{module_spelling}` has no direct member `{member_name}`"),
                        Label::new(
                            member.member().span(),
                            "no declaration with this name belongs to the imported module root",
                        ),
                    ),
                );
                return None;
            }
            NameLookup::Unique(candidate) => candidate.declaration(),
            NameLookup::Overloaded(overloads) => {
                let diagnostic = Diagnostic::new(
                    Severity::Error,
                    format!("module member `{module_spelling}.{member_name}` is not a type"),
                    Label::new(
                        member.member().span(),
                        "this direct member is an overload set of functions",
                    ),
                );
                self.report_overload_use_diagnostic(inference_root, &overloads, diagnostic);
                return None;
            }
        };

        Some(QualifiedTypeMemberSelection {
            module,
            module_spelling: module_spelling.to_owned(),
            declaration,
        })
    }

    /// Projects one selected direct module member as an ordinary type value.
    fn project_qualified_module_type_member(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        selection: QualifiedTypeMemberSelection,
        member: &MemberAccessExpressionSyntax,
    ) -> CheckedTypeTerm {
        if self.is_authenticated_array_family_declaration(selection.declaration) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "structural type family `Core.Array` requires count and element arguments",
                    Label::new(member.span(), "write `Core.Array<N, T>`"),
                ),
            );
            return self.types.error();
        }
        if self
            .target_facilities
            .pointer_constructor()
            .is_some_and(|constructor| {
                constructor.module() == selection.module
                    && constructor.declaration() == selection.declaration
            })
        {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "type constructor `C.Ptr` requires one type argument",
                    Label::new(member.span(), "apply this constructor as `C.Ptr<Pointee>`"),
                ),
            );
            return self.types.error();
        }

        if self.generic_struct_source(selection.declaration).is_some() {
            let qualified_name =
                format!("{}.{}", selection.module_spelling, member.member().text());
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!("generic struct `{qualified_name}` requires type arguments"),
                    Label::new(
                        member.span(),
                        format!("write `{qualified_name}<...>` to select an applied type"),
                    ),
                ),
            );
            return self.types.error();
        }
        if self.generic_enum_source(selection.declaration).is_some() {
            let qualified_name =
                format!("{}.{}", selection.module_spelling, member.member().text());
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!("generic enum `{qualified_name}` requires type arguments"),
                    Label::new(
                        member.span(),
                        format!("write `{qualified_name}<...>` to select an applied type"),
                    ),
                ),
            );
            return self.types.error();
        }

        if let Some(checked_type) =
            self.type_term_from_declaration(inference_root, selection.declaration)
        {
            return checked_type;
        }

        let diagnostic = Diagnostic::new(
            Severity::Error,
            format!(
                "module member `{}.{}` is not a type",
                selection.module_spelling,
                member.member().text(),
            ),
            Label::new(
                member.member().span(),
                "this direct member does not denote a type",
            ),
        );
        let diagnostic =
            if let Some(span) = self.diagnostic_name_span_for_declaration(selection.declaration) {
                diagnostic.with_secondary_label(Label::new(span, "member declared here"))
            } else {
                diagnostic
            };
        self.emit_inference_diagnostic(inference_root, diagnostic);
        self.types.error()
    }

    /// Resolves one generic type application without granting call semantics.
    ///
    /// Ordinary lookup first identifies the exact outer generic declaration.
    /// A nominal application reuses the shared generic-specialization checker,
    /// commits its canonical environment, and only then interns the applied
    /// type. Invalid arity or argument categories therefore cannot publish a
    /// partial nominal identity. Target-owned type constructors retain their
    /// separately authenticated member path below.
    fn resolve_generic_type_application(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        application: &GenericApplicationExpressionSyntax,
        enclosing_expression: &ExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> CheckedTypeTerm {
        if let ExpressionSyntax::Identifier(base) = application.base().unparenthesized() {
            if let Some(local) = environment.active_local_type_shadow(base.name().text()) {
                return self.diagnose_local_type_shadow(inference_root, base, local);
            }
            if let NameLookup::Unique(candidate) = self
                .declarations
                .lookup(environment.starting_scope(), base.name().text())
            {
                if self.is_authenticated_tuple_family_declaration(candidate.declaration()) {
                    return self.resolve_tuple_type_elements(
                        inference_root,
                        application.arguments(),
                        environment,
                    );
                }
                if self.is_authenticated_array_family_declaration(candidate.declaration()) {
                    return self.resolve_array_type_application(
                        inference_root,
                        application,
                        environment,
                    );
                }
                if let Some(structure) = self.generic_struct_source(candidate.declaration()) {
                    return self.resolve_nominal_type_application(
                        inference_root,
                        application,
                        base.name().text(),
                        candidate.declaration(),
                        NominalTypeApplicationSource::Struct(structure),
                        environment,
                    );
                }
                if let Some(enumeration) = self.generic_enum_source(candidate.declaration()) {
                    return self.resolve_nominal_type_application(
                        inference_root,
                        application,
                        base.name().text(),
                        candidate.declaration(),
                        NominalTypeApplicationSource::Enum(enumeration),
                        environment,
                    );
                }

                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("`{}` is not a generic type", base.name().text()),
                        Label::new(
                            application.base().span(),
                            "this declaration cannot accept type arguments here",
                        ),
                    ),
                );
                return self.types.error();
            }
            return self.diagnose_unsupported_type_expression(inference_root, enclosing_expression);
        }

        let ExpressionSyntax::MemberAccess(member) = application.base().unparenthesized() else {
            return self.diagnose_unsupported_type_expression(inference_root, enclosing_expression);
        };
        let Some(selection) = self.select_qualified_type_member(
            inference_root,
            member,
            enclosing_expression,
            environment,
        ) else {
            return self.types.error();
        };
        if self.is_authenticated_array_family_declaration(selection.declaration) {
            return self.resolve_array_type_application(inference_root, application, environment);
        }
        if let Some(structure) = self.generic_struct_source(selection.declaration) {
            let spelling = format!("{}.{}", selection.module_spelling, member.member().text());
            return self.resolve_nominal_type_application(
                inference_root,
                application,
                &spelling,
                selection.declaration,
                NominalTypeApplicationSource::Struct(structure),
                environment,
            );
        }
        if let Some(enumeration) = self.generic_enum_source(selection.declaration) {
            let spelling = format!("{}.{}", selection.module_spelling, member.member().text());
            return self.resolve_nominal_type_application(
                inference_root,
                application,
                &spelling,
                selection.declaration,
                NominalTypeApplicationSource::Enum(enumeration),
                environment,
            );
        }
        let Some(constructor) = self.target_facilities.pointer_constructor() else {
            return self.diagnose_unsupported_type_expression(inference_root, enclosing_expression);
        };
        let constructor_id = constructor.id();
        let constructor_module = constructor.module();
        let constructor_declaration = constructor.declaration();
        if selection.module != constructor_module
            || selection.declaration != constructor_declaration
        {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "module member `{}.{}` is not a type constructor",
                        selection.module_spelling,
                        member.member().text(),
                    ),
                    Label::new(
                        member.span(),
                        "this direct member cannot accept type arguments",
                    ),
                ),
            );
            return self.types.error();
        }
        if application.arguments().len() != 1 {
            let angle_span = Span::new(
                application.left_angle().span().source_id(),
                application.left_angle().span().start(),
                application.right_angle().span().end(),
            )
            .expect("a parsed generic application's delimiters are ordered");
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "type constructor `C.Ptr` requires exactly one type argument",
                    Label::new(angle_span, "provide one foreign-object pointee type"),
                ),
            );
            return self.types.error();
        }

        let argument = &application.arguments()[0];
        let pointee = self.resolve_type_expression(inference_root, argument, environment);
        let classification = self
            .types
            .classify_foreign_object_type(pointee)
            .expect("resolved pointee types belong to the active semantic program");
        let witness = match classification {
            ForeignObjectTypeClassification::Proven(witness) => witness,
            ForeignObjectTypeClassification::Poisoned => return self.types.error(),
            ForeignObjectTypeClassification::UnprovenRigidParameter { declaration } => {
                let name = self
                    .declarations
                    .binding_for_reference(declaration)
                    .and_then(|binding| binding.name().text())
                    .unwrap_or("<rigid-type-parameter>");
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "foreign object representation for rigid type parameter `{name}` is unproven"
                        ),
                        Label::new(
                            argument.span(),
                            "this parameter has no foreign-object-representation evidence",
                        ),
                    ),
                );
                return self.types.error();
            }
            ForeignObjectTypeClassification::NotRepresentable => {
                let pointee_name = format_diagnostic_display(&self.types.display(pointee));
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("type `{pointee_name}` does not have a foreign object representation"),
                        Label::new(
                            argument.span(),
                            "only authenticated C/POSIX carriers and validated C.Ptr types are admitted",
                        ),
                    ),
                );
                return self.types.error();
            }
        };
        self.types
            .intern_target_pointer_type(constructor_id, witness)
            .expect("authenticated constructor and pointee evidence share one semantic owner")
    }

    /// Resolves the exact authenticated fixed-array family.
    ///
    /// Array is a compiler-known structural family, not a source generic or a
    /// nominal declaration. Its two arguments therefore cross a deliberately
    /// narrow boundary: the count is either a concrete non-negative `Int` or a
    /// rigid `Int` parameter, and the element must denote runtime data. Both
    /// the projected `Array` spelling and qualified `Core.Array` spelling reach
    /// this operation only after lookup selected the registry's exact
    /// declaration identity.
    fn resolve_array_type_application(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        application: &GenericApplicationExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> CheckedTypeTerm {
        if application.arguments().len() != 2 {
            self.diagnose_wrong_generic_argument_count(
                inference_root,
                application,
                "Core.Array",
                2,
            );
            return self.types.error();
        }

        let count = match self.resolve_array_count_argument(
            inference_root,
            &application.arguments()[0],
            environment,
        ) {
            Some(count) => count,
            None => return self.types.error(),
        };
        let element_syntax = &application.arguments()[1];
        let Some(element) =
            self.resolve_array_element_type(inference_root, element_syntax, environment)
        else {
            return self.types.error();
        };

        self.intern_authenticated_array_type(count, element)
    }

    /// Resolves the contextual bracket spelling through the visible Array name.
    ///
    /// Parsing reserves `Array [` so Python-like subscripting cannot acquire a
    /// type meaning. That syntactic reservation does not grant semantic
    /// authority: ordinary lexical lookup must still select the exact
    /// registry-authenticated Core declaration. A local or same-spelled source
    /// declaration therefore blocks the structural interpretation rather than
    /// impersonating it.
    ///
    /// Counts are checked in reading order before the element type. The
    /// resulting normal forms are then folded right, preserving
    /// `Array [N][M] T` as `Array<N, Array<M, T>>`.
    fn resolve_array_type_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        array: &ArrayTypeExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> CheckedTypeTerm {
        if let Some(local) = environment.active_local_type_shadow("Array") {
            let local_type = format_diagnostic_display(&self.types.display(local.stored_type));
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "bracket array syntax requires the authenticated `Core.Array` family",
                    Label::new(
                        array.array_token().span(),
                        format!("this name resolves to a local place storing `{local_type}`"),
                    ),
                )
                .with_secondary_label(Label::new(
                    local.introduction_span,
                    "the local binding is introduced here",
                )),
            );
            return self.types.error();
        }

        let declaration = match self
            .declarations
            .lookup(environment.starting_scope(), "Array")
        {
            NameLookup::Unique(candidate) => candidate.declaration(),
            NameLookup::NotFound => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "bracket array syntax requires visible `Core.Array`",
                        Label::new(
                            array.array_token().span(),
                            "this scope has no visible declaration named `Array`",
                        ),
                    )
                    .with_note(
                        "activate or import the compiler-distributed Core module before using fixed arrays",
                    ),
                );
                return self.types.error();
            }
            NameLookup::Overloaded(overloads) => {
                let diagnostic = Diagnostic::new(
                    Severity::Error,
                    "bracket array syntax requires the authenticated `Core.Array` family",
                    Label::new(
                        array.array_token().span(),
                        "this name resolves to an overload set, not a structural type family",
                    ),
                );
                self.report_overload_use_diagnostic(inference_root, &overloads, diagnostic);
                return self.types.error();
            }
        };
        if !self.is_authenticated_array_family_declaration(declaration) {
            let diagnostic = Diagnostic::new(
                Severity::Error,
                "bracket array syntax requires the authenticated `Core.Array` family",
                Label::new(
                    array.array_token().span(),
                    "this `Array` name resolves to a different declaration",
                ),
            );
            let diagnostic =
                if let Some(span) = self.diagnostic_name_span_for_declaration(declaration) {
                    diagnostic.with_secondary_label(Label::new(
                        span,
                        "the selected declaration is introduced here",
                    ))
                } else {
                    diagnostic
                };
            self.emit_inference_diagnostic(inference_root, diagnostic);
            return self.types.error();
        }

        let mut counts = Vec::with_capacity(array.dimensions().len());
        for dimension in array.dimensions() {
            let Some(count_syntax) = dimension.count() else {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "unknown-count Array types are not implemented yet",
                        Label::new(
                            dimension.span(),
                            "write a non-negative fixed count inside these brackets",
                        ),
                    )
                    .with_note(
                        "`Array [] T` is reserved for a future form of the same Array abstraction",
                    ),
                );
                return self.types.error();
            };
            let Some(count) =
                self.resolve_array_count_argument(inference_root, count_syntax, environment)
            else {
                return self.types.error();
            };
            counts.push(count);
        }

        let Some(mut element) =
            self.resolve_array_element_type(inference_root, array.element_type(), environment)
        else {
            return self.types.error();
        };
        for count in counts.into_iter().rev() {
            element = self.intern_authenticated_array_type(count, element);
        }
        element
    }

    /// Resolves and validates the data-type slot shared by both Array spellings.
    fn resolve_array_element_type(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        element_syntax: &ExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> Option<CheckedTypeTerm> {
        let element = self.resolve_type_expression(inference_root, element_syntax, environment);
        if element.contains_error() {
            return None;
        }
        if !self.types.is_data_type(element) {
            let element_name = format_diagnostic_display(&self.types.display(element));
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "Core.Array requires a runtime data type as its element",
                    Label::new(
                        element_syntax.span(),
                        format!("`{element_name}` does not classify runtime data values"),
                    ),
                ),
            );
            return None;
        }
        Some(element)
    }

    /// Interns one already validated application of authenticated Core.Array.
    fn intern_authenticated_array_type(
        &mut self,
        count: CompileTimeNormalForm,
        element: CheckedTypeTerm,
    ) -> CheckedTypeTerm {
        let constructor = self
            .checked_core
            .array_constructor()
            .expect("an authenticated Array application retains its Core registry entry")
            .id();
        self.types
            .intern_array_type(constructor, count, element, &mut self.compile_time_terms)
            .expect("authenticated Array arguments share one semantic program")
    }

    /// Normalizes the count slot admitted by the initial fixed-array surface.
    ///
    /// Supporting concrete source integers and exact rigid `Int` parameters is
    /// sufficient for canonical fixed-array identity and generic forwarding.
    /// More general compile-time arithmetic remains an independent expression
    /// elaboration concern; rejecting it here avoids inventing a second,
    /// Array-specific evaluator.
    fn resolve_array_count_argument(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> Option<CompileTimeNormalForm> {
        if matches!(
            expression.unparenthesized(),
            ExpressionSyntax::IntegerLiteral(_) | ExpressionSyntax::PrefixOperator(_)
        ) {
            let value = self.decode_source_signed_integer(inference_root, expression)?;
            if value < 0 {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "Core.Array count must be non-negative",
                        Label::new(expression.span(), "this count is less than zero"),
                    ),
                );
                return None;
            }
            let Some(layout) = self.target_description.lace_data_layout() else {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "Core.Array count requires a target-selected `Int` layout",
                        Label::new(
                            expression.span(),
                            "the active target has no authenticated Lace data layout",
                        ),
                    ),
                );
                return None;
            };
            let Some(value) = self.types.int_value(value, layout.int()) else {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "Core.Array count is outside the target `Int` range",
                        Label::new(
                            expression.span(),
                            "this count cannot be represented by the active target",
                        ),
                    ),
                );
                return None;
            };
            return Some(CompileTimeNormalForm::Concrete(value));
        }

        if let ExpressionSyntax::Identifier(identifier) = expression.unparenthesized() {
            // Array's value argument participates in the same sequential
            // lexical lookup as a type argument. An active body local is a
            // runtime place, not permission to fall through to an outer rigid
            // parameter with the same spelling.
            //
            if let Some(local) = environment.active_local_type_shadow(identifier.name().text()) {
                if !local.stored_type.contains_error() {
                    let name = identifier.name().text();
                    let stored_type =
                        format_diagnostic_display(&self.types.display(local.stored_type));
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!(
                                "local binding `{name}` is not a compile-time Core.Array count"
                            ),
                            Label::new(
                                identifier.span(),
                                format!(
                                    "this name resolves to a local place storing `{stored_type}`"
                                ),
                            ),
                        )
                        .with_secondary_label(Label::new(
                            local.introduction_span,
                            "the local binding is introduced here",
                        )),
                    );
                }
                return None;
            }

            if let NameLookup::Unique(candidate) = self
                .declarations
                .lookup(environment.starting_scope(), identifier.name().text())
            {
                if let Some(parameter) = environment
                    .generic_parameters()
                    .iter()
                    .find(|parameter| {
                        parameter.declaration().content() == candidate.declaration().content()
                    })
                    .copied()
                {
                    if parameter.declared_type() == self.types.int() {
                        let CompileTimeTerm::RigidParameter(declaration) = parameter.term() else {
                            unreachable!(
                                "an unspecialized generic value parameter retains a rigid term"
                            )
                        };
                        self.types
                            .register_rigid_parameter_name(declaration, identifier.name().text())
                            .expect("the visible rigid parameter shares this semantic program");
                        return Some(CompileTimeNormalForm::Neutral(
                            NeutralCompileTimeTerm::RigidParameter(declaration),
                        ));
                    }
                    let actual =
                        format_diagnostic_display(&self.types.display(parameter.declared_type()));
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "Core.Array count must have compile-time type `Int`",
                            Label::new(
                                expression.span(),
                                format!("this rigid parameter has type `{actual}`"),
                            ),
                        ),
                    );
                    return None;
                }
            }
        }

        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "Core.Array count must be a compile-time `Int`",
                Label::new(
                    expression.span(),
                    "use a non-negative integer or a rigid `Int` parameter",
                ),
            ),
        );
        None
    }

    /// Returns whether lookup selected the registry-authenticated Array family.
    fn is_authenticated_array_family_declaration(&self, declaration: DeclRef) -> bool {
        self.checked_core
            .array_constructor()
            .is_some_and(|constructor| constructor.declaration() == declaration)
    }

    /// Applies one source generic whose wrapped content is a nominal type.
    ///
    /// Argument checking and specialization are kind-independent. Only the
    /// declaration selection, presentation, and final interner differ, and all
    /// three consume the same kind-local source identity. This common path
    /// keeps enum and struct applications aligned on arity, diagnostics,
    /// telescope checking, and canonicalization.
    fn resolve_nominal_type_application(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        application: &GenericApplicationExpressionSyntax,
        generic_name: &str,
        generic: DeclRef,
        source: NominalTypeApplicationSource,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> CheckedTypeTerm {
        let signature = self.query_generic_signature(Some(inference_root), generic);
        if signature.contains_error() {
            return self.types.error();
        }
        if application.arguments().len() != signature.parameters().len() {
            self.diagnose_wrong_generic_argument_count(
                inference_root,
                application,
                generic_name,
                signature.parameters().len(),
            );
            return self.types.error();
        }
        if !signature.requirements().is_empty() {
            let nominal_kind = match source {
                NominalTypeApplicationSource::Struct(_) => "struct",
                NominalTypeApplicationSource::Enum(_) => "enum",
            };
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "constrained generic {nominal_kind} `{generic_name}` cannot be applied in this prototype yet"
                    ),
                    Label::new(
                        application.span(),
                        format!(
                            "generic {nominal_kind} conformance evidence is not resolved here yet"
                        ),
                    ),
                ),
            );
            return self.types.error();
        }

        // Source arguments remain candidate-independent until the nominal
        // telescope provides each exact slot. This admits contextual signed
        // integers and rigid value-parameter forwarding without weakening the
        // recursive type-expression path used by type-valued arguments.
        let mut arguments = Vec::with_capacity(application.arguments().len());
        for argument in application.arguments() {
            let Some(argument) =
                self.pre_check_nominal_generic_argument(inference_root, argument, environment)
            else {
                return self.types.error();
            };
            arguments.push(argument);
        }
        let prepared = match specialization::prepare_source_generic_specialization_with_signature(
            self.specialization_context(),
            generic,
            &signature,
            arguments,
        ) {
            Ok(prepared) => prepared,
            Err(error) => {
                self.diagnose_generic_specialization_error(
                    inference_root,
                    application,
                    generic_name,
                    &signature,
                    error,
                );
                return self.types.error();
            }
        };
        let declaration = prepared
            .commit(&mut self.declarations)
            .expect("a checked unconstrained nominal specialization remains committable");
        match source {
            NominalTypeApplicationSource::Struct(structure) => {
                if let Some(existing) = self
                    .types
                    .struct_type_for_declaration(structure, declaration)
                {
                    return existing;
                }
                let selection = self
                    .declarations
                    .select_struct_type(structure, declaration)
                    .expect("specialization selected the generic's exact inner struct");
                let canonical_name =
                    self.type_presentation
                        .struct_name(&self.types, &self.declarations, &selection);
                self.types.intern_struct_type(
                    selection,
                    canonical_name,
                    &mut self.compile_time_terms,
                )
            }
            NominalTypeApplicationSource::Enum(enumeration) => {
                if let Some(existing) = self
                    .types
                    .enum_type_for_declaration(enumeration, declaration)
                {
                    return existing;
                }
                let selection = self
                    .declarations
                    .select_enum_type(enumeration, declaration)
                    .expect("specialization selected the generic's exact inner enum");
                let canonical_name =
                    self.type_presentation
                        .enum_name(&self.types, &self.declarations, &selection);
                self.types
                    .intern_enum_type(selection, canonical_name, &mut self.compile_time_terms)
            }
        }
    }

    /// Crosses one nominal generic argument into contextual source meaning.
    ///
    /// A rigid generic value is already a checked compile-time term even when
    /// it does not denote a type. Other non-integer arguments continue through
    /// recursive type resolution, preserving the type grammar's established
    /// diagnostics and qualified-name behavior.
    fn pre_check_nominal_generic_argument(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> Option<SourceSpecializationArgument> {
        if matches!(
            expression.unparenthesized(),
            ExpressionSyntax::IntegerLiteral(_) | ExpressionSyntax::PrefixOperator(_)
        ) {
            let value = self.decode_source_signed_integer(inference_root, expression)?;
            let int_layout = self
                .target_description
                .lace_data_layout()
                .map(|layout| layout.int());
            return Some(SourceSpecializationArgument::SignedInteger { value, int_layout });
        }

        if let ExpressionSyntax::Identifier(identifier) = expression.unparenthesized() {
            if let NameLookup::Unique(candidate) = self
                .declarations
                .lookup(environment.starting_scope(), identifier.name().text())
            {
                if matches!(
                    self.declarations
                        .content(candidate.declaration().content())
                        .map(DeclContent::kind),
                    Some(DeclContentKind::GenericParameter(_))
                ) {
                    let parameter = environment
                        .generic_parameters()
                        .iter()
                        .find(|parameter| {
                            parameter.declaration().content()
                                == candidate.declaration().content()
                        })
                        .expect(
                            "a visible nominal type argument parameter belongs to its rigid environment",
                        );
                    return Some(SourceSpecializationArgument::Resolved(
                        SpecializationArgument::CompileTime(parameter.term()),
                    ));
                }
            }
        }

        let checked_type = self.resolve_type_expression(inference_root, expression, environment);
        if self
            .types
            .structurally_contained_foreign_byte_region_kind(checked_type)
            .is_some()
        {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "byte-region capabilities cannot be used as generic arguments",
                    Label::new(
                        expression.span(),
                        "a region exists only as one immediate foreign-call operand",
                    ),
                ),
            );
            return None;
        }
        (!checked_type.contains_error()).then(|| {
            SourceSpecializationArgument::Resolved(SpecializationArgument::CompileTime(
                checked_type.as_compile_time_term(),
            ))
        })
    }

    /// Returns the source identity wrapped by one generic declaration, if any.
    fn generic_struct_source(&self, declaration: DeclRef) -> Option<StructID> {
        let DeclContentKind::Generic(generic) =
            self.declarations.content(declaration.content())?.kind()
        else {
            return None;
        };
        let DeclContentKind::Struct(structure) =
            self.declarations.content(generic.inner_content())?.kind()
        else {
            return None;
        };
        Some(structure.struct_id())
    }

    /// Returns the source enum wrapped by one generic declaration, if any.
    fn generic_enum_source(&self, declaration: DeclRef) -> Option<EnumID> {
        let DeclContentKind::Generic(generic) =
            self.declarations.content(declaration.content())?.kind()
        else {
            return None;
        };
        let DeclContentKind::Enum(enumeration) =
            self.declarations.content(generic.inner_content())?.kind()
        else {
            return None;
        };
        Some(enumeration.enum_id())
    }

    /// Projects type meaning from one already-selected declaration.
    ///
    /// `Some(error)` means the declaration has type intent but its defining
    /// semantic query already failed; `None` means the selected declaration is
    /// categorically not a type. Generic parameters are handled by their
    /// telescope-aware caller and never enter direct module roots.
    fn type_term_from_declaration(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
    ) -> Option<CheckedTypeTerm> {
        let content_kind = self
            .declarations
            .content(declaration.content())
            .expect("a selected declaration has indexed content")
            .kind()
            .clone();
        match content_kind {
            DeclContentKind::BuiltinType(builtin_type) => Some(builtin_type.checked_type()),
            DeclContentKind::CoreScalarType(scalar) => Some(scalar.checked_type()),
            DeclContentKind::CoreStringType(string) => Some(string.checked_type()),
            DeclContentKind::Struct(structure) => self
                .types
                .struct_type_for_declaration(structure.struct_id(), declaration),
            DeclContentKind::Enum(enumeration) => self
                .types
                .enum_type_for_declaration(enumeration.enum_id(), declaration),
            DeclContentKind::TargetCarrier(carrier) => Some(carrier.checked_type()),
            DeclContentKind::ForeignByteRegionType(region) => Some(region.checked_type()),
            DeclContentKind::Alias(_) => {
                let value = self.query_alias_value(Some(inference_root), declaration);
                self.types
                    .project_type_term(value)
                    .ok()
                    .or_else(|| value.contains_error().then(|| self.types.error()))
            }
            DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::CompilerOperation(_)
            | DeclContentKind::ForeignByteRegionOperation(_)
            | DeclContentKind::TargetPointerConstructor(_)
            | DeclContentKind::Generic(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_) => None,
        }
    }

    /// Returns the most specific declaration-name anchor available for notes.
    fn diagnostic_name_span_for_declaration(&self, declaration: DeclRef) -> Option<Span> {
        let binding = self.declarations.binding_for_reference(declaration)?;
        binding.name().written_span().or_else(|| {
            let binding_id = self.declarations.content(declaration.content())?.binding();
            self.declarations.diagnostic_span_for_binding(binding_id)
        })
    }

    /// Builds one canonical function type after checking its complete shape.
    ///
    /// Present external labels form a namespace local to this one parameter
    /// list. The checker diagnoses repeats from their exact source spans but
    /// still resolves every child, allowing independent unknown-type errors to
    /// remain visible. Unlabeled slots do not enter the namespace and may occur
    /// any number of times. Byte-region capabilities are rejected at this
    /// recursive boundary: wrapping a region in `Func` cannot turn one
    /// immediate foreign-call operand into a first-class callable value.
    ///
    fn resolve_function_type_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        function_type: &FunctionTypeExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> CheckedTypeTerm {
        let mut first_labels = HashMap::<String, Span>::new();
        let mut has_duplicate_label = false;
        let parameters = function_type
            .parameters()
            .parameters()
            .iter()
            .map(|parameter| {
                if let Some(label) = parameter.external_label() {
                    if let Some(first_span) = first_labels.get(label.text()) {
                        has_duplicate_label = true;
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                format!(
                                    "duplicate function-type parameter label `{}`",
                                    label.text()
                                ),
                                Label::new(label.span(), "this external label is repeated"),
                            )
                            .with_secondary_label(Label::new(*first_span, "first declared here")),
                        );
                    } else {
                        first_labels.insert(label.text().to_owned(), label.span());
                    }
                }

                let checked_type = self.resolve_type_expression(
                    inference_root,
                    parameter.type_expression(),
                    environment,
                );
                let checked_type = if let Some(kind) = self
                    .types
                    .structurally_contained_foreign_byte_region_kind(checked_type)
                {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!(
                                "`{}` cannot be a function-type parameter",
                                kind.qualified_name(),
                            ),
                            Label::new(
                                parameter.type_expression().span(),
                                "a byte-region capability cannot become a first-class function operand",
                            ),
                        ),
                    );
                    self.types.error()
                } else {
                    checked_type
                };

                CallableParameterSignature::new(
                    parameter
                        .external_label()
                        .map(|label| label.text().to_owned()),
                    canonical_parameter_passing_mode(parameter.passing_mode()),
                    checked_type,
                )
            })
            .collect::<Vec<_>>();
        let result_type =
            self.resolve_type_expression(inference_root, function_type.result_type(), environment);
        let result_type = if let Some(kind) = self
            .types
            .structurally_contained_foreign_byte_region_kind(result_type)
        {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "`{}` cannot be a function-type result",
                        kind.qualified_name(),
                    ),
                    Label::new(
                        function_type.result_type().span(),
                        "a byte-region capability cannot escape through a first-class function result",
                    ),
                ),
            );
            self.types.error()
        } else {
            result_type
        };

        if has_duplicate_label {
            return self.types.error();
        }

        let effects = if function_type.unsafe_token().is_some() {
            CallableEffects::UNSAFE
        } else {
            CallableEffects::SAFE
        };
        self.types
            .intern_function_type(parameters, effects, result_type)
            .expect("resolved function-type children belong to the active semantic program")
    }

    /// Resolves one type identifier under the selected lexical policy.
    ///
    fn resolve_type_identifier_in_environment(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        identifier: &IdentifierExpressionSyntax,
        environment: TypeExpressionResolutionEnvironment<'_>,
    ) -> CheckedTypeTerm {
        match environment {
            TypeExpressionResolutionEnvironment::Scoped { .. }
            | TypeExpressionResolutionEnvironment::Body { .. } => self
                .resolve_type_identifier_from_scope(
                    inference_root,
                    identifier,
                    environment.starting_scope(),
                    environment.generic_parameters(),
                ),
            TypeExpressionResolutionEnvironment::Telescope(environment) => {
                self.resolve_telescope_type_identifier(inference_root, identifier, environment)
            }
        }
    }

    /// Validates one declaration namespace and its exact function overloads.
    fn query_redeclaration_validation(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        scope: ScopeID,
    ) -> RedeclarationValidation {
        let query = SemanticQuery::RedeclarationValidation(scope);
        let query_span = self.declaration_query_span(query);

        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::RedeclarationValidation(validation) = *fact else {
                    panic!("a redeclaration query must cache redeclaration validation");
                };

                validation
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Synthetic,
                    )
                    .expect("a cold redeclaration query begins one scope-aggregate root");
                self.active_redeclaration_validations
                    .push(ActiveRedeclarationValidation {
                        scope,
                        deferred_overload_diagnostics: Vec::new(),
                    });
                let validation = self.compute_redeclaration_validation(&root, scope);
                let active = self
                    .active_redeclaration_validations
                    .pop()
                    .expect("a namespace validation should retain its active frame");
                debug_assert_eq!(active.scope, scope);
                for deferred in active.deferred_overload_diagnostics {
                    if deferred
                        .candidate_contents
                        .iter()
                        .any(|content| validation.is_duplicate(*content))
                    {
                        continue;
                    }
                    self.emit_inference_diagnostic(&root, deferred.diagnostic);
                }
                let validation = self.finish_declaration_inference(root, query_span, validation);
                self.semantic_database.finish(
                    query,
                    SemanticFact::RedeclarationValidation(validation.clone()),
                );

                validation
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                panic!(
                    "redeclaration validation must be acyclic, but re-entered through {:?}",
                    cycle.path()
                )
            }
        }
    }

    fn compute_redeclaration_validation(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        scope: ScopeID,
    ) -> RedeclarationValidation {
        let declarations = self
            .declarations
            .named_bindings_in_scope(scope)
            .map(|(binding_id, binding)| {
                let name = binding
                    .name()
                    .text()
                    .expect("the scope iterator returns named bindings")
                    .to_owned();
                let name_span = binding
                    .name()
                    .written_span()
                    .or_else(|| self.declarations.diagnostic_span_for_binding(binding_id))
                    .expect("source declaration validation retains a diagnostic anchor");
                let function = self
                    .indexed_functions
                    .iter()
                    .copied()
                    .find(|function| function.binding == binding_id);
                let direct_nongeneric_callable = matches!(
                    self.declarations
                        .content(binding.outermost_content())
                        .map(DeclContent::kind),
                    Some(
                        DeclContentKind::CompilerOperation(_) | DeclContentKind::ForeignFunction(_),
                    )
                );
                let authenticated_region_operation = matches!(
                    self.declarations
                        .content(binding.outermost_content())
                        .map(DeclContent::kind),
                    Some(DeclContentKind::ForeignByteRegionOperation(_))
                );

                (
                    name,
                    name_span,
                    binding.outermost_content(),
                    function,
                    direct_nongeneric_callable,
                    authenticated_region_operation,
                )
            })
            .collect::<Vec<_>>();
        let mut group_shapes = HashMap::<String, RedeclarationGroupShape>::new();
        for (name, _, _, function, direct_nongeneric_callable, authenticated_region_operation) in
            &declarations
        {
            group_shapes.entry(name.clone()).or_default().add(
                function.is_some() || *direct_nongeneric_callable,
                *authenticated_region_operation,
            );
        }
        let structurally_invalid_names = group_shapes
            .into_iter()
            .filter_map(|(name, shape)| shape.is_structurally_invalid().then_some(name))
            .collect::<HashSet<_>>();
        let mut first_structural_declarations = HashMap::<String, Span>::new();
        let mut prior_functions = HashMap::<String, Vec<(DeclarationSignature, Span)>>::new();
        let mut duplicate_contents = Vec::new();

        for (
            name,
            name_span,
            content,
            function,
            direct_nongeneric_callable,
            authenticated_region_operation,
        ) in declarations
        {
            if structurally_invalid_names.contains(&name) {
                duplicate_contents.push(content);
                if let Some(first_span) = first_structural_declarations.get(&name) {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!("duplicate declaration `{name}`"),
                            Label::new(name_span, "this name is already declared in this scope"),
                        )
                        .with_secondary_label(Label::new(*first_span, "first declared here")),
                    );
                } else {
                    first_structural_declarations.insert(name, name_span);
                }
                continue;
            }

            // Region operations are deliberately non-callable, so they have
            // no ordinary callable signature to compare here. Authentication
            // already proves each closed role unique. Their shared source name
            // is an intentional overload bucket whose exact source identity is
            // selected only by the foreign-argument checker.
            if authenticated_region_operation {
                continue;
            }

            let signature = if let Some(function) = function {
                self.query_declaration_signature(inference_root, function)
            } else if direct_nongeneric_callable {
                let declaration = self.declarations.reference_to_content(content);
                DeclarationSignature::Ordinary(
                    self.query_callable_signature(Some(inference_root), declaration),
                )
            } else {
                continue;
            };

            if signature.contains_error() {
                continue;
            }

            let same_name = prior_functions.entry(name.clone()).or_default();

            if let Some((_, previous_span)) = same_name.iter().find(|(previous_signature, _)| {
                previous_signature.equivalent_to(&signature, &self.types, &self.protocols)
            }) {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("duplicate declaration `{name}`"),
                        Label::new(
                            name_span,
                            "callable signature is already declared in this scope",
                        ),
                    )
                    .with_secondary_label(Label::new(*previous_span, "first declared here")),
                );
                duplicate_contents.push(content);
            } else {
                same_name.push((signature, name_span));
            }
        }

        RedeclarationValidation::new(duplicate_contents)
    }

    /// Demands the canonical overload signature for one indexed function.
    fn query_declaration_signature(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        function: IndexedFunction<'syntax>,
    ) -> DeclarationSignature {
        let declaration = self
            .declarations
            .reference_to_content(function.exposed_content);
        if function.generic_content.is_some() {
            let generic = self.query_generic_signature(Some(inference_root), declaration);
            let callable =
                self.query_callable_signature(Some(inference_root), generic.inner_declaration());
            DeclarationSignature::Generic { generic, callable }
        } else {
            let function_declaration = self
                .declarations
                .reference_to_content(function.function_content);
            DeclarationSignature::Ordinary(
                self.query_callable_signature(Some(inference_root), function_declaration),
            )
        }
    }

    fn recover_callable_signature_cycle(
        &mut self,
        declaration: DeclRef,
        cycle: &[SemanticQuery],
    ) -> CallableSignature {
        let content = self
            .declarations
            .content(declaration.content())
            .expect("a queried declaration should belong to this semantic program");
        let binding = self
            .declarations
            .binding_for_reference(declaration)
            .expect("declaration content should retain its logical binding");
        let span = self
            .declarations
            .diagnostic_span_for_binding(content.binding())
            .expect("source function declarations should retain a diagnostic span");
        let name = binding.name().text().unwrap_or("<anonymous function>");

        self.semantic_database.emit_diagnostic(
            Diagnostic::new(
                Severity::Error,
                format!("cyclic dependency while computing signature of `{name}`"),
                Label::new(span, "signature depends on itself"),
            )
            .with_note(format!(
                "semantic query cycle contains {} dependency edges",
                cycle.len().saturating_sub(1)
            )),
        );

        CallableSignature {
            parameters: Vec::new(),
            effects: CallableEffects::SAFE,
            return_type: self.types.error(),
            poisoned: true,
        }
    }

    /// Routes a semantic diagnostic to the fact currently being computed.
    ///
    /// Some focused white-box tests invoke expression helpers outside a query;
    /// those diagnostics remain in the checker's phase-level sink.  Production
    /// body checking runs under `CheckedFunction`, so its diagnostics become
    /// immutable provenance on that query's memo.
    fn emit_diagnostic(&mut self, diagnostic: Diagnostic) {
        if self.semantic_database.diagnostic_checkpoint().is_some() {
            self.semantic_database.emit_diagnostic(diagnostic);
        } else {
            self.diagnostics.push(diagnostic);
        }
    }

    /// Buffers a diagnostic in the source boundary currently being inferred.
    fn emit_inference_diagnostic(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        diagnostic: Diagnostic,
    ) {
        self.solver
            .emit_diagnostic(inference_root, diagnostic)
            .expect("an inference diagnostic must belong to the active source boundary");
    }

    /// Routes extracted root diagnostics while their semantic query is active.
    fn route_inference_diagnostics(&mut self, diagnostics: Vec<Diagnostic>) {
        for diagnostic in diagnostics {
            self.emit_diagnostic(diagnostic);
        }
    }

    fn diagnose_inference_root_failure(&mut self, span: Span, reason: InferenceRootClosureReason) {
        let (message, label) = match reason {
            InferenceRootClosureReason::Unsolved { .. } => (
                "cannot infer all values required by this source construct",
                "add enough type or value context to determine every inferred value",
            ),
            InferenceRootClosureReason::Contradictory => (
                "inference requirements for this source construct are contradictory",
                "no value satisfies all requirements imposed here",
            ),
            InferenceRootClosureReason::Poisoned => return,
            InferenceRootClosureReason::InvalidState => {
                panic!("semantic inference violated a compiler-side solver invariant")
            }
        };
        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            message,
            Label::new(span, label),
        ));
    }

    fn diagnose_missing_empty_array_context(&mut self, span: Span) {
        self.emit_diagnostic(
            Diagnostic::new(
                Severity::Error,
                "cannot infer the element type of an empty array literal",
                Label::new(
                    span,
                    "empty array literal has no elements from which to infer a type",
                ),
            )
            .with_note(
                "add a type annotation that provides the array element type, such as `let _: Array<0, Int> = []`",
            ),
        );
    }

    /// Solves and closes one cold declaration-query root before memoization.
    fn finish_declaration_inference<T>(
        &mut self,
        mut root: ActiveInferenceRoot,
        query_span: Option<Span>,
        value: T,
    ) -> T {
        let mut solved = match self.solver.solve_inference_root(&self.types, &mut root) {
            Ok(solved) => solved,
            Err(failure) => {
                let failed = self
                    .solver
                    .close_failed_inference_root(&mut root, failure)
                    .expect("a failed declaration root must restore its exact parent");
                let (diagnostics, reason) = failed.into_parts();
                self.route_inference_diagnostics(diagnostics);
                let span = query_span
                    .or_else(|| reason.first_origin_span())
                    .expect("an expected declaration inference failure retains source context");
                self.diagnose_inference_root_failure(span, reason);
                return value;
            }
        };

        // Query values currently contain only durable semantic types and HIR.
        // This solved-capability handoff is the point where future private
        // query drafts must zonk before `SemanticDatabase::finish` can see them.
        self.solver
            .validate_solved_root(&solved)
            .expect("a declaration fact is released only from its solved root");
        let diagnostics = self
            .solver
            .finish_inference_root(&mut solved)
            .expect("a solved declaration root must finish exactly once");
        self.route_inference_diagnostics(diagnostics);
        value
    }

    fn declaration_query_span(&self, query: SemanticQuery) -> Option<Span> {
        let content = match query {
            SemanticQuery::AliasValue(declaration)
            | SemanticQuery::CallableSignature(declaration)
            | SemanticQuery::GenericSignature(declaration)
            | SemanticQuery::ImplementationSignature(declaration)
            | SemanticQuery::ConformanceTemplate(declaration) => Some(declaration.content()),
            SemanticQuery::ProtocolSignature(constructor) => self
                .protocols
                .constructor(constructor)
                .map(|constructor| constructor.declaration().content()),
            SemanticQuery::SpecializedProtocolSignature(proposition) => self
                .protocols
                .proposition(proposition)
                .map(|proposition| proposition.declaration().content()),
            SemanticQuery::CheckedFunction(content) => Some(content),
            SemanticQuery::EnumSignature(enumeration) => self
                .indexed_enums
                .iter()
                .find(|indexed| indexed.enumeration == enumeration)
                .map(|indexed| indexed.content),
            SemanticQuery::StructSignature(structure) => self
                .indexed_structs
                .iter()
                .find(|indexed| indexed.structure == structure)
                .map(|indexed| indexed.content),
            SemanticQuery::RedeclarationValidation(_)
            | SemanticQuery::StructRuntimeClosure
            | SemanticQuery::StructCopyableClosure => None,
        }?;
        let content = self
            .declarations
            .content(content)
            .expect("a semantic query targets indexed declaration content");
        self.declarations
            .declaration_span_for_binding(content.binding())
    }

    fn diagnostic_checkpoint(&self) -> SemanticDiagnosticCheckpoint {
        if let Some((query, diagnostic_count)) = self.semantic_database.diagnostic_checkpoint() {
            SemanticDiagnosticCheckpoint::Query {
                query,
                diagnostic_count,
            }
        } else {
            SemanticDiagnosticCheckpoint::Phase(self.diagnostics.len())
        }
    }

    fn diagnostics_changed_since(&self, checkpoint: SemanticDiagnosticCheckpoint) -> bool {
        match checkpoint {
            SemanticDiagnosticCheckpoint::Phase(diagnostic_count) => {
                assert!(
                    self.semantic_database.diagnostic_checkpoint().is_none(),
                    "a phase diagnostic checkpoint cannot be tested inside a query"
                );

                self.diagnostics.len() != diagnostic_count
            }
            SemanticDiagnosticCheckpoint::Query {
                query,
                diagnostic_count,
            } => self
                .semantic_database
                .diagnostics_changed_since(query, diagnostic_count),
        }
    }

    fn finish(
        mut self,
        prelude: Option<CheckedPrelude>,
        module_inventory: CheckedModuleInventory,
    ) -> Result<CheckedProgram, SemanticError> {
        assert!(
            self.solver.is_quiescent(),
            "semantic checking cannot finish with an active or suspended inference root"
        );
        self.diagnostics
            .extend(self.semantic_database.aggregate_diagnostics());

        if self.diagnostics.is_empty() {
            assert!(
                self.enums.all_reserved_enums_are_defined(),
                "successful semantic output cannot retain a partly indexed enum"
            );
            assert!(
                self.structs.all_reserved_structures_are_defined(),
                "successful semantic output cannot retain a partly indexed struct"
            );
            Ok(CheckedProgram {
                target_description: self.target_description,
                types: self.types,
                checked_type_expressions: self.checked_type_expressions,
                type_presentation: self.type_presentation,
                declarations: self.declarations,
                enums: self.enums,
                structs: self.structs,
                operator_metadata: self
                    .operator_metadata
                    .expect("a successful check must retain sealed operator metadata"),
                protocols: self.protocols,
                semantic_database: self.semantic_database,
                compile_time_terms: self.compile_time_terms,
                kernel: self
                    .checked_kernel
                    .expect("a successful semantic check requires a complete kernel"),
                core: self.checked_core,
                scalar_boundary_operations: self.scalar_boundary_operations,
                string_operations: self.string_operations,
                target_facilities: self.target_facilities,
                foreign_functions: self.foreign_functions,
                prelude,
                module_inventory,
            })
        } else {
            Err(SemanticError {
                diagnostics: self.diagnostics,
            })
        }
    }

    /// Builds the empty primary presentation used by checker white-box tests.
    #[cfg(test)]
    fn empty_test_module_inventory(&self) -> CheckedModuleInventory {
        assert!(
            self.module_layout.prelude.is_none() && self.module_layout.environment.is_empty(),
            "the focused empty inventory supports kernel-only checker tests",
        );
        let kernel_span = self
            .checked_kernel
            .as_ref()
            .expect("a test checker bootstraps its kernel")
            .component_span();
        let modules = vec![
            CheckedModule::new(
                self.module_layout.kernel,
                ModuleName::new("<kernel>"),
                CheckedModuleProvenance::Kernel,
                self.declarations.kernel_scope(),
                vec![ModuleSourceChunk::new(0, kernel_span)].into_boxed_slice(),
                self.declarations
                    .exported_declarations_in_scope(self.declarations.kernel_scope()),
                None,
            ),
            CheckedModule::new(
                self.module_layout.primary,
                ModuleName::new("<test-primary>"),
                CheckedModuleProvenance::PrimarySource,
                self.declarations.module_scope(),
                Box::new([]),
                self.declarations
                    .exported_declarations_in_scope(self.declarations.module_scope()),
                Some(HIRModule {
                    module: self.module_layout.primary,
                    nominal_enums: Vec::new(),
                    nominal_structs: Vec::new(),
                    target_carriers: Vec::new(),
                    target_pointer_constructors: Vec::new(),
                    compiler_operations: Vec::new(),
                    foreign_functions: Vec::new(),
                    declarations: Vec::new(),
                }),
            ),
        ];
        CheckedModuleInventory::new(
            self.program,
            modules,
            self.module_layout.kernel,
            None,
            HashMap::new(),
            self.module_layout.primary,
            CheckedModuleImportGraph::empty(self.program),
            self.module_provider_closures.clone(),
            Box::new([]),
            Box::new([]),
            Box::new([]),
        )
    }

    /// Demands one checked function without allowing calls to force other bodies.
    fn query_checked_function(
        &mut self,
        parent_root: Option<&ActiveInferenceRoot>,
        content: DeclContentID,
    ) -> Option<HIRFunction> {
        let query = SemanticQuery::CheckedFunction(content);
        let query_span = self.declaration_query_span(query);

        match self.semantic_database.begin(query) {
            semantic_database::SemanticQueryEvaluation::Cached(fact) => {
                let SemanticFact::CheckedFunction(function) = *fact else {
                    panic!("a checked-function query must cache checked function HIR");
                };

                function
            }
            semantic_database::SemanticQueryEvaluation::Start => {
                let root = self
                    .solver
                    .begin_inference_root(
                        &self.types,
                        parent_root,
                        InferenceRootBoundary::Declaration(
                            query_span
                                .expect("a checked-function query retains its declaration span"),
                        ),
                    )
                    .expect("a cold checked-function query begins one declaration root");
                let function = self.compute_checked_function(&root, content);
                let function = self.finish_declaration_inference(root, query_span, function);
                self.semantic_database
                    .finish(query, SemanticFact::CheckedFunction(function.clone()));

                function
            }
            semantic_database::SemanticQueryEvaluation::Cycle(cycle) => {
                panic!(
                    "checked-function queries must be acyclic, but re-entered through {:?}",
                    cycle.path()
                )
            }
        }
    }

    fn compute_checked_function(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        content: DeclContentID,
    ) -> Option<HIRFunction> {
        let indexed = self
            .indexed_functions
            .iter()
            .copied()
            .find(|function| function.function_content == content)
            .expect("checked-function queries must target indexed function content");
        let binding = self
            .declarations
            .binding_for_content(content)
            .expect("indexed function content should retain its logical binding");
        let redeclarations =
            self.query_redeclaration_validation(Some(inference_root), binding.containing_scope());
        let outer_generic_parameters = match indexed.placement {
            IndexedFunctionPlacement::Prelude | IndexedFunctionPlacement::Module(_) => Vec::new(),
            IndexedFunctionPlacement::Implementation(implementation) => {
                let implementation = self
                    .indexed_implementations
                    .iter()
                    .find(|indexed| indexed.implementation_content == implementation)
                    .expect("an implementation member retains its indexed owner")
                    .exposed_content;
                let declaration = self.declarations.reference_to_content(implementation);
                self.query_implementation_signature(Some(inference_root), declaration)
                    .parameters()
                    .to_vec()
            }
        };
        let outer_generic_requirements = Vec::new();
        let (
            declaration,
            signature,
            generic_parameters,
            generic_requirements,
            signature_contains_error,
        ) = if let Some(generic_content) = indexed.generic_content {
            let outer_declaration = self.declarations.reference_to_content(generic_content);
            let generic_signature =
                self.query_generic_signature(Some(inference_root), outer_declaration);
            let declaration = generic_signature.inner_declaration();
            let signature = self.query_callable_signature(Some(inference_root), declaration);
            let signature_contains_error =
                generic_signature.contains_error() || signature.contains_error();

            let mut complete_parameters = outer_generic_parameters;
            complete_parameters.extend(generic_signature.parameters.iter().copied());
            let mut complete_requirements = outer_generic_requirements;
            complete_requirements.extend(generic_signature.requirements.iter().cloned());
            (
                declaration,
                signature,
                complete_parameters,
                complete_requirements,
                signature_contains_error,
            )
        } else {
            let declaration = self.declarations.reference_to_content(content);
            let signature = self.query_callable_signature(Some(inference_root), declaration);
            let signature_contains_error = signature.contains_error();

            (
                declaration,
                signature,
                outer_generic_parameters,
                outer_generic_requirements,
                signature_contains_error,
            )
        };

        if redeclarations.is_duplicate(indexed.exposed_content) {
            return None;
        }

        // An invalid signature cannot contribute HIR to a successful program,
        // but its body may contain independent errors that remain useful to the
        // author. Preserve every surviving parameter and result type during
        // body checking; an individually invalid type is already represented by
        // the error type. Withhold the function fact afterward regardless of
        // whether the body itself recovered cleanly.
        //
        let function = self.check_function_hir(
            inference_root,
            indexed,
            declaration,
            signature,
            &generic_parameters,
            &generic_requirements,
        );

        if signature_contains_error {
            None
        } else {
            function
        }
    }

    fn check_function_hir(
        &mut self,
        declaration_root: &ActiveInferenceRoot,
        indexed: IndexedFunction<'syntax>,
        declaration: DeclRef,
        signature: CallableSignature,
        generic_parameters: &[GenericParameterSignature],
        generic_requirements: &[GenericConformanceRequirement],
    ) -> Option<HIRFunction> {
        let function = indexed.syntax;
        let function_content = self
            .declarations
            .content(indexed.function_content)
            .expect("indexed function content should resolve");
        let DeclContentKind::Function(function_kind) = function_content.kind().clone() else {
            panic!("an indexed function must retain function content");
        };
        assert_eq!(
            function_kind.parameters().len(),
            function.parameters().parameters().len(),
            "indexed runtime parameters must parallel source parameters",
        );
        let diagnostics_before = self.diagnostic_checkpoint();
        let parameters = function
            .parameters()
            .parameters()
            .iter()
            .zip(function_kind.parameters())
            .zip(signature.parameters.iter())
            .map(|((parameter, parameter_binding), checked_parameter)| {
                let parameter_content = self
                    .declarations
                    .binding(*parameter_binding)
                    .expect("an indexed function parameter binding should resolve")
                    .outermost_content();
                HIRParameter {
                    declaration: DeclRef::new(parameter_content, declaration.substitutions()),
                    span: parameter.span(),
                    external_label: parameter.external_label().map(|label| {
                        HIRExternalParameterLabel {
                            spelling: label.text().to_owned(),
                            span: label.span(),
                        }
                    }),
                    internal_name: parameter.internal_name().text().to_owned(),
                    internal_name_span: parameter.internal_name().span(),
                    passing_mode: checked_parameter.passing_mode(),
                    checked_type: checked_parameter.checked_type(),
                }
            })
            .collect::<Vec<_>>();
        let exit_target = HIRControlTransferTargetID::function_exit(declaration);
        let local_binding_identities = LocalBindingIdentityAllocator::new(declaration);
        let environment = FunctionBodyEnvironment {
            body_scope: function_kind.body_scope(),
            exit_target: Some(exit_target),
            generic_parameters,
            generic_requirements,
            function_parameters: &parameters,
            local_binding_identities: Some(&local_binding_identities),
            match_pattern_bindings: None,
            local_bindings: None,
            current_local_introductions: &[],
        };
        let body_module = self
            .declarations
            .scope(environment.body_scope)
            .expect("a function body scope retains its logical module")
            .owning_module();
        let future_local_bindings = self.future_local_bindings_for_block(
            body_module,
            indexed.code_block_index,
            function.body(),
        );
        let mut statement_sequence =
            EffectiveStatementSequence::new(declaration, future_local_bindings);
        let active_conversion_providers = self.implicit_conversion_providers_for_function(indexed);
        let active_conversion_depth = self.active_implicit_conversion_providers.len();
        self.active_implicit_conversion_providers
            .extend(active_conversion_providers.iter().copied());
        let body = self.check_block(
            declaration_root,
            indexed.code_block_index,
            function.body(),
            signature.return_type,
            &environment,
            &mut statement_sequence,
        );
        statement_sequence
            .local_bindings
            .assert_function_scope_complete();
        assert_eq!(
            &self.active_implicit_conversion_providers[active_conversion_depth..],
            active_conversion_providers,
            "conversion provider scopes preserve their complete nested set",
        );
        self.active_implicit_conversion_providers
            .truncate(active_conversion_depth);
        let body = body?;

        if self.diagnostics_changed_since(diagnostics_before) {
            return None;
        }

        // An invalid result type has already emitted its defining diagnostic.
        // The body was still checked above for independent failures, but no
        // completion judgment can be meaningful without a valid result type.
        //
        if signature.return_type.contains_error() {
            return None;
        }

        let completion = if body.control_flow_summary().has_normal_continuation() {
            if !self
                .types
                .is_builtin(signature.return_type, BuiltinType::Unit)
            {
                let return_type =
                    format_diagnostic_display(&self.types.display(signature.return_type));
                self.emit_inference_diagnostic(
                    declaration_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "function body may reach its closing brace without producing `{return_type}`"
                        ),
                        Label::new(
                            function.body().right_brace().span(),
                            "this closing brace is reachable",
                        ),
                    )
                    .with_note(
                        "only a result definitionally equal to `Unit` receives implicit closing-brace completion",
                    ),
                );
                return None;
            }

            let span = function.body().right_brace().span();
            HIRFunctionCompletion::ImplicitUnitReturn(Box::new(HIRImplicitFunctionCompletion {
                span,
                expression: self.checked_unit_expression(span),
                target: exit_target,
                control_flow_summary: HIRControlFlowSummary::transfer(
                    HIRControlTransferKind::Return,
                    exit_target,
                ),
            }))
        } else {
            HIRFunctionCompletion::ClosingBraceUnreachable
        };

        Some(HIRFunction {
            declaration,
            span: function.span(),
            name: function.name().text().to_owned(),
            name_span: function.name().span(),
            parameters,
            effects: signature.effects(),
            return_type: signature.return_type,
            body: Box::new(body),
            exit_target,
            completion,
        })
    }

    /// Resolves an identifier through one frozen lexical scope chain.
    ///
    /// `generic_parameters` supplies checked meaning for parameter bindings
    /// that can occur in a telescope scope. All other declarations are handled
    /// through the same module/prelude lookup used by ordinary annotations.
    fn resolve_type_identifier_from_scope(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        identifier: &IdentifierExpressionSyntax,
        starting_scope: ScopeID,
        generic_parameters: &[GenericParameterSignature],
    ) -> CheckedTypeTerm {
        let type_name = identifier.name().text();

        if self
            .visible_module_namespace(starting_scope, type_name)
            .is_some()
        {
            self.diagnose_bare_module_namespace(inference_root, identifier, "a type");
            return self.types.error();
        }

        let declaration = match self.declarations.lookup(starting_scope, type_name) {
            NameLookup::Unique(candidate) => candidate.declaration(),
            NameLookup::Overloaded(overloads) => {
                self.report_overload_use_diagnostic(
                    inference_root,
                    &overloads,
                    Diagnostic::new(
                        Severity::Error,
                        format!("ambiguous type `{type_name}`"),
                        Label::new(
                            identifier.span(),
                            "more than one valid declaration has this name in the current scope",
                        ),
                    ),
                );

                return self.types.error();
            }
            NameLookup::NotFound => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("unknown type `{type_name}`"),
                        Label::new(
                            identifier.span(),
                            "this name does not resolve to a type in the current scope",
                        ),
                    ),
                );

                return self.types.error();
            }
        };
        let content_kind = self
            .declarations
            .content(declaration.content())
            .expect("lookup candidates should refer to indexed declaration content")
            .kind()
            .clone();

        if self.is_authenticated_tuple_family_declaration(declaration) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "structural type family `Tuple` requires a type argument list",
                    Label::new(
                        identifier.span(),
                        "write `Tuple<>` for Unit or supply one type per tuple element",
                    ),
                ),
            );
            return self.types.error();
        }
        if self.is_authenticated_array_family_declaration(declaration) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "structural type family `Core.Array` requires count and element arguments",
                    Label::new(
                        identifier.span(),
                        "write `Array<N, T>` or `Core.Array<N, T>`",
                    ),
                ),
            );
            return self.types.error();
        }

        if let DeclContentKind::Generic(generic) = &content_kind {
            match self
                .declarations
                .content(generic.inner_content())
                .map(DeclContent::kind)
            {
                Some(DeclContentKind::Struct(_)) => {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!("generic struct `{type_name}` requires type arguments"),
                            Label::new(
                                identifier.span(),
                                format!("write `{type_name}<...>` to select an applied type"),
                            ),
                        ),
                    );
                    return self.types.error();
                }
                Some(DeclContentKind::Enum(_)) => {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!("generic enum `{type_name}` requires type arguments"),
                            Label::new(
                                identifier.span(),
                                format!("write `{type_name}<...>` to select an applied type"),
                            ),
                        ),
                    );
                    return self.types.error();
                }
                _ => {}
            }
        }

        if matches!(content_kind, DeclContentKind::GenericParameter(_)) {
            let parameter = generic_parameters
                .iter()
                .find(|parameter| parameter.declaration.content() == declaration.content())
                .copied()
                .expect("a parameter visible in a telescope scope must already be checked");
            if parameter.declared_type.contains_error() {
                return self.types.error();
            }
            if let Some(type_term) = parameter.type_term {
                return type_term;
            }

            let binding = self
                .declarations
                .binding(parameter.binding)
                .expect("a checked generic parameter binding should resolve");
            let declared_type =
                format_diagnostic_display(&self.types.display(parameter.declared_type));
            let diagnostic = Diagnostic::new(
                Severity::Error,
                format!("generic parameter `{type_name}` does not denote a type"),
                Label::new(
                    identifier.span(),
                    format!("this parameter denotes a value of type `{declared_type}`"),
                ),
            );
            let diagnostic = if let Some(name_span) = binding.name().written_span() {
                diagnostic.with_secondary_label(Label::new(
                    name_span,
                    "the value parameter is declared here",
                ))
            } else {
                diagnostic
            };
            self.emit_inference_diagnostic(inference_root, diagnostic);

            return self.types.error();
        }

        if let Some(checked_type) = self.type_term_from_declaration(inference_root, declaration) {
            return checked_type;
        }

        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!("unknown type `{type_name}`"),
                Label::new(
                    identifier.span(),
                    "this name does not resolve to a type in the current scope",
                ),
            ),
        );

        self.types.error()
    }

    fn diagnose_unsupported_type_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
    ) -> CheckedTypeTerm {
        let (message, label) = match expression {
            ExpressionSyntax::Parenthesized(_) => {
                unreachable!("type-expression resolution removes grouping before diagnosis")
            }
            ExpressionSyntax::Tuple(_) => (
                "non-empty tuple expressions in type annotations are not implemented yet",
                "only the zero-element Unit type is part of the current semantic subset",
            ),
            ExpressionSyntax::ArrayLiteral(_) => (
                "array literals in type annotations are not implemented yet",
                "the syntax is valid, but this collection literal does not denote a type here",
            ),
            ExpressionSyntax::RepeatedArray(_) => (
                "repeated arrays in type annotations are not implemented yet",
                "this value construction does not denote a type here",
            ),
            ExpressionSyntax::IntegerLiteral(_) | ExpressionSyntax::PrefixOperator(_) => (
                "expected a type, found an integer literal",
                "this concrete value does not denote a type",
            ),
            ExpressionSyntax::BooleanLiteral(_) => (
                "expected a type, found a Boolean literal",
                "this concrete value does not denote a type",
            ),
            ExpressionSyntax::StringLiteral(_) => (
                "expected a type, found a string literal",
                "this concrete value does not denote a type",
            ),
            ExpressionSyntax::Call(_)
            | ExpressionSyntax::SubscriptAccess(_)
            | ExpressionSyntax::UnsafeCall(_) => (
                "compile-time calls in type annotations are not implemented yet",
                "the syntax is valid, but the prototype cannot evaluate this type expression",
            ),
            ExpressionSyntax::Match(_) => (
                "match expressions in type annotations are not implemented yet",
                "this value-producing match does not denote a type",
            ),
            ExpressionSyntax::FunctionType(_) => {
                unreachable!("function types are handled by recursive type resolution")
            }
            ExpressionSyntax::ArrayType(_) => {
                unreachable!("array types are handled by recursive type resolution")
            }
            ExpressionSyntax::GenericApplication(_) => (
                "generic applications in type annotations are not implemented yet",
                "generic applications in type annotations remain a later capability",
            ),
            ExpressionSyntax::MemberAccess(_) => (
                "member access in type annotations is not implemented yet",
                "the syntax is valid, but compile-time member lookup is not checked yet",
            ),
            ExpressionSyntax::Some(_) => (
                "`some` interface types are not implemented yet",
                "the syntax is valid, but constrained opaque types are not checked yet",
            ),
            ExpressionSyntax::Any(_) => (
                "`any` interface types are not implemented yet",
                "the syntax is valid, but existential interface values are not checked yet",
            ),
            ExpressionSyntax::TypeAscription(_) => (
                "a type ascription cannot itself be used as a type expression",
                "use the destination type written after `as`",
            ),
            ExpressionSyntax::InfixOperatorSequence(_) => (
                "operator expressions in type annotations are not implemented yet",
                "the syntax is valid, but compile-time operator resolution is not available here yet",
            ),
            ExpressionSyntax::Identifier(_) => unreachable!("identifier resolution is separate"),
        };
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                message,
                Label::new(expression.span(), label),
            ),
        );

        self.types.error()
    }

    /// Resolves a type expression at one cut through an ordered telescope.
    ///
    /// All parameter identities already exist, but only the prefix recorded by
    /// the environment is semantically visible. Inspecting the complete syntax
    /// list before outer lookup prevents a self or later reference from
    /// accidentally resolving to a same-named module entity.
    ///
    fn resolve_telescope_type_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: GenericTelescopeTypeEnvironment<'_>,
    ) -> CheckedTypeTerm {
        self.resolve_type_expression(
            inference_root,
            expression,
            TypeExpressionResolutionEnvironment::Telescope(environment),
        )
    }

    /// Resolves an identifier at one cut through an ordered telescope.
    ///
    /// The complete source list remains visible only for rejecting self and
    /// forward references; successful lookup sees the already-checked prefix.
    ///
    fn resolve_telescope_type_identifier(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        identifier: &IdentifierExpressionSyntax,
        environment: GenericTelescopeTypeEnvironment<'_>,
    ) -> CheckedTypeTerm {
        let name = identifier.name().text();
        let matching_indices = environment
            .parameter_syntax
            .iter()
            .enumerate()
            .filter_map(|(index, parameter)| (parameter.name().text() == name).then_some(index))
            .collect::<Vec<_>>();

        if environment.duplicate_names.contains(name) {
            // The duplicate-name pre-scan owns the useful source diagnostic.
            // Returning poison here prevents dependent annotations or the
            // callable signature from multiplying that one root cause.
            return self.types.error();
        }

        let referenced_index = matching_indices.first().copied();
        if referenced_index == Some(environment.visible_parameter_count) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!("generic parameter `{name}` cannot use itself in its declared type"),
                    Label::new(identifier.span(), "this parameter is not visible here"),
                )
                .with_secondary_label(Label::new(
                    environment.parameter_syntax[environment.visible_parameter_count]
                        .name()
                        .span(),
                    "the parameter is introduced only after its declared type is checked",
                )),
            );

            return self.types.error();
        }
        if let Some(referenced_index) =
            referenced_index.filter(|index| *index > environment.visible_parameter_count)
        {
            let current_name = environment.parameter_syntax[environment.visible_parameter_count]
                .name()
                .text();
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "generic parameter `{current_name}` cannot refer to later parameter `{name}` in its declared type"
                    ),
                    Label::new(identifier.span(), "this later parameter is not visible yet"),
                )
                .with_secondary_label(Label::new(
                    environment.parameter_syntax[referenced_index].name().span(),
                    "the referenced parameter is introduced here",
                )),
            );

            return self.types.error();
        }

        self.resolve_type_identifier_from_scope(
            inference_root,
            identifier,
            environment.annotation_scope,
            environment.checked_parameters,
        )
    }

    fn check_block(
        &mut self,
        declaration_root: &ActiveInferenceRoot,
        code_block_index: usize,
        block: &BlockSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<HIRBlock> {
        self.check_statement_slice(
            declaration_root,
            StatementSliceInput {
                code_block_index,
                span: block.span(),
                statements: block.statements(),
            },
            return_type,
            environment,
            sequence,
        )
    }

    /// Precomputes named introductions in one function's effective sequence.
    ///
    /// The checker needs this owned lookahead before it starts mutating lexical
    /// state.  Traversal mirrors semantic scrap expansion exactly: direct
    /// statements retain source order, and every referenced definition is
    /// recursively spliced at the reference site in resolved definition order.
    fn future_local_bindings_for_block(
        &self,
        module: ModuleID,
        code_block_index: usize,
        block: &BlockSyntax,
    ) -> Vec<FutureLocalBinding> {
        let mut bindings = Vec::new();
        self.collect_future_local_bindings(
            module,
            code_block_index,
            block.statements(),
            &mut bindings,
        );
        bindings
    }

    /// Appends one syntax slice's recursively expanded named binders.
    fn collect_future_local_bindings(
        &self,
        module: ModuleID,
        code_block_index: usize,
        statements: &[StatementSyntax],
        bindings: &mut Vec<FutureLocalBinding>,
    ) {
        for statement in statements {
            match statement {
                StatementSyntax::Binding(binding) => {
                    for (name, name_span) in named_binding_pattern_leaves(binding.pattern()) {
                        bindings.push(FutureLocalBinding::new(name, name_span));
                    }
                }
                StatementSyntax::ScrapReference(reference) => {
                    let Some(parsed) =
                        self.parsed_statement_scrap_reference(module, code_block_index, reference)
                    else {
                        // Ordinary checking owns the unresolved-reference
                        // diagnostic.  Omitting its unavailable expansion keeps
                        // precomputation diagnostic-free.
                        continue;
                    };
                    for definition in parsed.definition_bodies() {
                        self.collect_future_local_bindings(
                            module,
                            definition.code_block_index(),
                            definition.body().statements(),
                            bindings,
                        );
                    }
                }
                // Each conditional arm owns a nested sequential-local frame.
                // Its binders are planned when that frame is entered and must
                // never enter the enclosing sequence's future suffix.
                StatementSyntax::If(_)
                | StatementSyntax::Match(_)
                | StatementSyntax::While(_)
                | StatementSyntax::Assignment(_)
                | StatementSyntax::Expression(_)
                | StatementSyntax::Return(_) => {}
            }
        }
    }

    fn check_statement_sequence(
        &mut self,
        parent_statement_root: &ActiveInferenceRoot,
        code_block_index: usize,
        sequence: &StatementSequenceSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        effective_sequence: &mut EffectiveStatementSequence,
    ) -> Option<HIRBlock> {
        self.check_statement_slice(
            parent_statement_root,
            StatementSliceInput {
                code_block_index,
                span: sequence.span(),
                statements: sequence.statements(),
            },
            return_type,
            environment,
            effective_sequence,
        )
    }

    fn check_statement_slice(
        &mut self,
        parent_root: &ActiveInferenceRoot,
        input: StatementSliceInput<'_>,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<HIRBlock> {
        let diagnostics_before = self.diagnostic_checkpoint();
        let mut statements = Vec::new();
        let mut every_statement_is_valid = true;
        let mut control_flow_summary = HIRControlFlowSummary::normal();

        for statement in input.statements {
            if let Some(statement) = self.check_statement(
                parent_root,
                input.code_block_index,
                statement,
                return_type,
                environment,
                sequence,
            ) {
                if statement.contains_error() {
                    every_statement_is_valid = false;
                } else {
                    control_flow_summary =
                        control_flow_summary.then(statement.control_flow_summary());
                    statements.push(statement);
                }
            } else {
                every_statement_is_valid = false;
            }
        }

        if !every_statement_is_valid || self.diagnostics_changed_since(diagnostics_before) {
            None
        } else {
            Some(HIRBlock {
                span: input.span,
                statements,
                control_flow_summary,
            })
        }
    }

    fn check_statement(
        &mut self,
        parent_root: &ActiveInferenceRoot,
        code_block_index: usize,
        statement: &StatementSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<HIRStatement> {
        let mut statement_root = self
            .solver
            .begin_inference_root(
                &self.types,
                Some(parent_root),
                InferenceRootBoundary::Statement(statement.span()),
            )
            .expect("a source statement must nest under its enclosing inference root");
        if sequence.reachability.claim_unreachable_suffix_diagnostic() {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "statement is unreachable",
                Label::new(statement.span(), "control cannot reach this statement"),
            ));
        }
        // Claiming every leaf before initializer checking removes the complete
        // group from the future suffix while retaining it for possible
        // self-use diagnostics. Bulk reservation also detects duplicates
        // within one pattern without publishing any leaf prematurely.
        let (local_introductions, named_binding_mutability) = match statement {
            StatementSyntax::Binding(binding) => {
                let leaves = named_binding_pattern_leaves(binding.pattern());
                let mutability =
                    (!leaves.is_empty()).then(|| local_binding_mutability(binding.introducer()));
                (
                    sequence.local_bindings.begin_introductions(
                        leaves,
                        environment
                            .local_binding_identities
                            .expect("a function statement owns one local identity stream"),
                    ),
                    mutability,
                )
            }
            StatementSyntax::Expression(_)
            | StatementSyntax::Assignment(_)
            | StatementSyntax::If(_)
            | StatementSyntax::Match(_)
            | StatementSyntax::While(_)
            | StatementSyntax::Return(_)
            | StatementSyntax::ScrapReference(_) => (Vec::new(), None),
        };
        for introduction in &local_introductions {
            if let Some(earlier_name_span) = introduction.duplicate_name_span() {
                let name = introduction.future_binding().name();
                self.emit_inference_diagnostic(
                    &statement_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("duplicate local binding `{name}`"),
                        Label::new(
                            introduction.future_binding().name_span(),
                            "this name is already bound in this sequential statement scope",
                        ),
                    )
                    .with_secondary_label(Label::new(earlier_name_span, "first bound here")),
                );
            }
        }
        let draft = self.check_statement_draft(
            &statement_root,
            StatementInput {
                code_block_index,
                syntax: statement,
            },
            return_type,
            environment,
            sequence,
            &local_introductions,
        );
        // Checked pattern structure is already canonical meaning, unlike the
        // initializer draft that remains owned by this root. Preserve its leaf
        // types before either root-closing path consumes the draft.
        let named_binding_recovery_types = draft
            .as_ref()
            .map(CheckedStatementDraft::named_binding_recovery_types)
            .unwrap_or_default();

        let mut solved = match self
            .solver
            .solve_inference_root(&self.types, &mut statement_root)
        {
            Ok(solved) => solved,
            Err(failure) => {
                let failed = self
                    .solver
                    .close_failed_inference_root(&mut statement_root, failure)
                    .expect("a failed statement root must restore its exact parent");
                let (diagnostics, reason) = failed.into_parts();
                self.route_inference_diagnostics(diagnostics);
                if let Some(span) = reason.unsolved_empty_array_span() {
                    self.diagnose_missing_empty_array_context(span);
                } else {
                    self.diagnose_inference_root_failure(statement.span(), reason);
                }
                if !local_introductions.is_empty() {
                    self.publish_failed_local_introductions(
                        sequence,
                        &local_introductions,
                        &named_binding_recovery_types,
                        named_binding_mutability
                            .expect("every reserved named binding has source mutability recovery"),
                    );
                }
                return None;
            }
        };

        // Publication is deliberately a statement-commit operation. First
        // solve and zonk every draft-owned type, then finish the root so its
        // diagnostics are routed, and only then expose a durable binding to
        // later lexical lookup. Reachability is not a publication condition:
        // unreachable source still participates in sequential name recovery.
        let statement = draft.map(|draft| {
            draft
                .zonk(self, &solved)
                .expect("a solved statement draft must contain only durable HIR")
        });
        let diagnostics = self
            .solver
            .finish_inference_root(&mut solved)
            .expect("a zonked statement root must finish exactly once");
        self.route_inference_diagnostics(diagnostics);
        if !local_introductions.is_empty() {
            if let Some(HIRStatement::Binding(binding)) = statement
                .as_ref()
                .filter(|statement| !statement.contains_error())
            {
                let introduced_locals = binding.pattern().introduced_locals();
                assert_eq!(
                    introduced_locals.len(),
                    local_introductions.len(),
                    "checked pattern leaves preserve reserved introduction order"
                );
                for (introduction, introduced_local) in
                    local_introductions.iter().zip(introduced_locals)
                {
                    if introduction.is_unique() {
                        sequence
                            .local_bindings
                            .publish_checked(introduction, introduced_local.clone());
                    }
                }
            } else {
                // Failed or poisoned statement meaning remains lexical only.
                // No successful HIR declaration is manufactured, but later
                // uses see error meaning instead of an unknown-name cascade.
                self.publish_failed_local_introductions(
                    sequence,
                    &local_introductions,
                    &named_binding_recovery_types,
                    named_binding_mutability
                        .expect("every reserved named binding has source mutability recovery"),
                );
            }
        }
        if let Some(statement) = &statement {
            // A scrap definition has already advanced this shared effective-
            // sequence cursor while it was checked. Advancing by the wrapper's
            // aggregate summary would replay the same flow. The wrapper still
            // retains that summary in HIR for consumers that inspect it outside
            // this source-sequence walk.
            if !statement.contains_error() && !matches!(statement, HIRStatement::ScrapReference(_))
            {
                sequence
                    .reachability
                    .advance(statement.control_flow_summary());
            }
        }
        statement
    }

    /// Publishes durable type and mutability facts retained from a failed binding.
    ///
    /// Both inference-root failure and solved error HIR use this boundary. A
    /// valid written ascription has already resolved to a canonical data type
    /// and survives either failure; every other failure publishes the error
    /// type solely to suppress later name-resolution cascades. The source
    /// introducer independently survives as mutability so later recovery never
    /// misdiagnoses a failed `var` as an immutable place.
    fn publish_failed_local_introductions(
        &mut self,
        sequence: &mut EffectiveStatementSequence,
        introductions: &[LocalBindingIntroduction],
        recovery_types: &[CheckedTypeTerm],
        mutability: LocalBindingMutability,
    ) {
        for (index, introduction) in introductions.iter().enumerate() {
            if introduction.is_unique() {
                sequence.local_bindings.publish_poisoned(
                    introduction,
                    recovery_types
                        .get(index)
                        .copied()
                        .unwrap_or_else(|| self.types.error()),
                    mutability,
                );
            }
        }
    }

    fn check_statement_draft(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        statement: StatementInput<'_>,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
        local_introductions: &[LocalBindingIntroduction],
    ) -> Option<CheckedStatementDraft> {
        match statement.syntax {
            StatementSyntax::Expression(statement) => {
                let environment = environment.with_local_bindings(&sequence.local_bindings);
                self.check_expression_statement(statement_root, statement, &environment)
            }
            StatementSyntax::Binding(statement) => self.check_binding_statement(
                statement_root,
                statement,
                environment,
                &sequence.local_bindings,
                local_introductions,
            ),
            StatementSyntax::Assignment(statement) => {
                let environment = environment.with_local_bindings(&sequence.local_bindings);
                self.check_assignment_statement(statement_root, statement, &environment)
                    .map(CheckedStatementDraft::Assignment)
            }
            StatementSyntax::If(conditional) => self.check_conditional_statement(
                statement_root,
                statement.code_block_index,
                conditional,
                return_type,
                environment,
                sequence,
            ),
            StatementSyntax::Match(match_statement) => self
                .check_match_statement(
                    statement_root,
                    statement.code_block_index,
                    match_statement,
                    return_type,
                    environment,
                    sequence,
                )
                .map(CheckedStatementDraft::Match),
            StatementSyntax::While(loop_statement) => self
                .check_while_statement(
                    statement_root,
                    statement.code_block_index,
                    loop_statement,
                    return_type,
                    environment,
                    sequence,
                )
                .map(CheckedStatementDraft::While),
            StatementSyntax::Return(statement) => {
                let environment = environment.with_local_bindings(&sequence.local_bindings);
                Some(self.check_return_statement(
                    statement_root,
                    statement,
                    return_type,
                    &environment,
                ))
            }
            StatementSyntax::ScrapReference(reference) => self
                .check_statement_scrap_reference(
                    statement_root,
                    statement.code_block_index,
                    reference,
                    return_type,
                    environment,
                    sequence,
                )
                .map(|reference| {
                    let owner = self
                        .solver
                        .draft_owner(statement_root)
                        .expect("a scrap-reference draft belongs to its statement root");
                    CheckedStatementDraft::ScrapReference { owner, reference }
                }),
        }
    }

    /// Checks one source-ordered statement conditional without choosing a CFG.
    ///
    /// Every condition belongs to the surrounding statement inference root and
    /// passes through ordinary contextual conversion to canonical `Bool`.
    /// Every body instead receives a fresh nested sequential-local frame and a
    /// fresh reachability cursor while retaining the function-wide local-ID
    /// allocator. Visiting every arm even after an independent failure keeps
    /// diagnostics useful without allowing failed partial HIR to escape.
    fn check_conditional_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        code_block_index: usize,
        statement: &IfStatementSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<CheckedStatementDraft> {
        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("a conditional draft belongs to its statement root");
        let mut arms = Vec::with_capacity(1 + statement.else_if_clauses().len());
        let mut every_nested_block_is_valid = true;

        let leading_span = Span::new(
            statement.if_token().span().source_id(),
            statement.if_token().span().start(),
            statement.then_block().span().end(),
        )
        .expect("one conditional arm lies within one source buffer");
        if let Some(arm) = self.check_conditional_arm(
            statement_root,
            ConditionalArmInput {
                code_block_index,
                span: leading_span,
                condition: statement.condition(),
                body: statement.then_block(),
            },
            return_type,
            environment,
            sequence,
        ) {
            arms.push(arm);
        } else {
            every_nested_block_is_valid = false;
        }

        for clause in statement.else_if_clauses() {
            if let Some(arm) = self.check_conditional_arm(
                statement_root,
                ConditionalArmInput {
                    code_block_index,
                    span: clause.span(),
                    condition: clause.condition(),
                    body: clause.body(),
                },
                return_type,
                environment,
                sequence,
            ) {
                arms.push(arm);
            } else {
                every_nested_block_is_valid = false;
            }
        }

        let else_block = if let Some(clause) = statement.else_clause() {
            let checked = self.check_nested_statement_block(
                statement_root,
                code_block_index,
                clause.body(),
                return_type,
                environment,
                sequence,
            );
            if checked.is_none() {
                every_nested_block_is_valid = false;
            }
            checked
        } else {
            None
        };

        every_nested_block_is_valid.then_some(CheckedStatementDraft::Conditional {
            owner,
            span: statement.span(),
            arms,
            else_block,
        })
    }

    /// Checks one condition-bearing arm under its two distinct ownership scopes.
    ///
    /// The condition uses the outer local prefix and remains owned by the
    /// conditional statement root. The body then checks in a fresh nested
    /// statement scope. Returning `None` withholds only this arm draft; the
    /// caller continues through every written sibling for diagnostic recovery.
    fn check_conditional_arm(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        arm: ConditionalArmInput<'_>,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<CheckedConditionalArmDraft> {
        let condition_environment = environment.with_local_bindings(&sequence.local_bindings);
        let condition = self.fully_check_expression(
            statement_root,
            arm.condition,
            self.types.bool_type(),
            &condition_environment,
        );
        let body = self.check_nested_statement_block(
            statement_root,
            arm.code_block_index,
            arm.body,
            return_type,
            environment,
            sequence,
        )?;

        Some(CheckedConditionalArmDraft {
            span: arm.span,
            condition,
            body,
        })
    }

    /// Checks one structured-statement body in an isolated nested scope.
    ///
    /// Scope teardown is unconditional: even a diagnosed body must consume its
    /// precomputed future plan, discard every branch-local active binding, and
    /// restore the enclosing sequence's reachability cursor before a sibling is
    /// visited.
    fn check_nested_statement_block(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        code_block_index: usize,
        block: &BlockSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<HIRBlock> {
        let module = self
            .declarations
            .scope(environment.body_scope)
            .expect("a nested statement block retains its logical module")
            .owning_module();
        let future_local_bindings =
            self.future_local_bindings_for_block(module, code_block_index, block);
        sequence.local_bindings.enter_scope(future_local_bindings);
        let outer_reachability = std::mem::replace(
            &mut sequence.reachability,
            SequenceReachability::reachable_entry(),
        );
        let checked = self.check_block(
            statement_root,
            code_block_index,
            block,
            return_type,
            environment,
            sequence,
        );
        sequence.local_bindings.leave_scope();
        sequence.reachability = outer_reachability;
        checked
    }

    /// Checks one match-arm statement sequence in an isolated nested scope.
    ///
    /// Match arms omit braces in concrete syntax but own exactly the same
    /// sequential-local and reachability boundaries as structured blocks.
    fn check_nested_statement_sequence(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        arm: MatchArmStatementInput<'_>,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<HIRBlock> {
        let MatchArmStatementInput {
            code_block_index,
            body,
            pattern,
        } = arm;
        let module = self
            .declarations
            .scope(environment.body_scope)
            .expect("a nested statement sequence retains its logical module")
            .owning_module();
        let mut future_local_bindings = Vec::new();
        self.collect_future_local_bindings(
            module,
            code_block_index,
            body.statements(),
            &mut future_local_bindings,
        );
        sequence.local_bindings.enter_scope(future_local_bindings);
        for binding in pattern.introduced_locals() {
            sequence
                .local_bindings
                .publish_match_pattern_binding(binding.clone());
        }
        let outer_reachability = std::mem::replace(
            &mut sequence.reachability,
            SequenceReachability::reachable_entry(),
        );
        let checked = self.check_statement_sequence(
            statement_root,
            code_block_index,
            body,
            return_type,
            environment,
            sequence,
        );
        sequence.local_bindings.leave_scope();
        sequence.reachability = outer_reachability;
        checked
    }

    /// Checks an ordinary expression statement without supplying result context.
    ///
    /// Synthesis must complete before semantic policy inspects the source type:
    /// using `Unit` as an expected destination would incorrectly select
    /// overloads and authorize user-defined conversions. A source type that is
    /// still deferred remains the inference root's responsibility, while an
    /// earlier error type suppresses a redundant value-handling diagnostic.
    /// The source-type decision delegates noncontinuation to the expression-flow
    /// summary. Its result-type predicate already admits supported non-generic
    /// enum types with no finite value. It remains the seam through which
    /// `Never` and later LIR work can admit broader uninhabited types without
    /// converting them to Unit or restoring continuation.
    fn check_expression_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        statement: &ExpressionStatementSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<CheckedStatementDraft> {
        let expression =
            self.precheck_expression(statement_root, statement.expression(), environment);
        let expression = self.synthesize_expression(statement_root, expression);

        if let Some(source_expression) = expression.known_expression() {
            let source_type = source_expression.checked_type();
            if !self.expression_statement_source_is_admissible(source_expression) {
                let source_type = format_diagnostic_display(&self.types.display(source_type));
                self.emit_inference_diagnostic(
                    statement_root,
                    Diagnostic::new(
                        Severity::Error,
                        "expression statement must have type `Unit`",
                        Label::new(
                            statement.expression().span(),
                            format!("this expression has type `{source_type}`"),
                        ),
                    )
                    .with_note("write `let _ = ...` when discarding the result is intentional"),
                );

                return None;
            }
        }

        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("an expression-statement draft belongs to its statement root");
        Some(CheckedStatementDraft::Expression {
            owner,
            span: statement.span(),
            expression,
        })
    }

    /// Classifies source types that may complete an ordinary expression statement.
    ///
    /// Error recovery is already diagnosed and Unit resumes normally without a
    /// value to discard. A supported non-generic enum with no finite value ends
    /// the current continuation and therefore needs no discard. Generic enum
    /// applications and non-enum product types may also be statically
    /// uninhabited, but remain inadmissible until executable LIR can authenticate
    /// their exact noncontinuation evidence.
    fn expression_statement_source_is_admissible(&self, expression: &HIRExpression) -> bool {
        let source_type = expression.checked_type();
        self.types.is_error(source_type)
            || self.types.is_builtin(source_type, BuiltinType::Unit)
            || !self
                .summarize_expression_control_flow(expression)
                .has_normal_continuation()
    }

    /// Computes source-order flow without committing HIR to a CFG shape.
    ///
    /// Calls evaluate arguments from left to right, and coercions cannot
    /// restore continuation lost while evaluating their operand. Invalid HIR
    /// deliberately continues normally so error recovery cannot manufacture
    /// an unreachable suffix. The result-type predicate recognizes lowerable
    /// non-generic uninhabited enums while deliberately withholding
    /// generic-application and product-type evidence from today's executable
    /// pipeline.
    fn summarize_expression_control_flow(
        &self,
        expression: &HIRExpression,
    ) -> HIRControlFlowSummary {
        summarize_hir_expression_control_flow(
            &self.types,
            &self.enums,
            &self.structs,
            &self.declarations,
            &self.semantic_database,
            expression,
        )
    }

    /// Computes source-order flow while designating a projected place.
    ///
    /// Roots and field/tuple edges do not evaluate values. Each fixed-Array
    /// edge owns an index expression, and those expressions execute in
    /// root-to-leaf order before a terminal read, borrow, or assignment value.
    pub(crate) fn summarize_place_preparation_control_flow(
        &self,
        place: &HIRPlace,
    ) -> HIRControlFlowSummary {
        summarize_hir_place_preparation_control_flow(
            &self.types,
            &self.enums,
            &self.structs,
            &self.declarations,
            &self.semantic_database,
            place,
        )
    }

    /// Supplies the lexical view appropriate to one binding pattern.
    ///
    /// Every named leaf is held outside the active prefix while the complete
    /// annotation and initializer are checked, so no leaf can observe itself
    /// or a sibling. A pattern containing only wildcards sees the ordinary
    /// active prefix.
    fn check_binding_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        statement: &BindingStatementSyntax,
        environment: &FunctionBodyEnvironment<'_>,
        local_bindings: &LocalBindingEnvironment,
        local_introductions: &[LocalBindingIntroduction],
    ) -> Option<CheckedStatementDraft> {
        let environment = if local_introductions.is_empty() {
            environment.with_local_bindings(local_bindings)
        } else {
            environment.with_local_introductions(local_bindings, local_introductions)
        };
        let reserved_bindings = local_introductions
            .iter()
            .map(LocalBindingIntroduction::reserved_binding)
            .collect::<Vec<_>>();
        self.check_binding_statement_pattern(
            statement_root,
            statement,
            &reserved_bindings,
            &environment,
        )
        .map(CheckedStatementDraft::Binding)
    }

    fn check_statement_scrap_reference(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        code_block_index: usize,
        reference: &ScrapReferenceStatementSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut EffectiveStatementSequence,
    ) -> Option<HIRStatementScrapReference> {
        let module = self
            .declarations
            .scope(environment.body_scope)
            .expect("a statement scrap reference retains its logical module")
            .owning_module();
        let Some(parsed_reference) =
            self.parsed_statement_scrap_reference(module, code_block_index, reference)
        else {
            self.emit_inference_diagnostic(
                statement_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "unresolved statement scrap reference `{}`",
                        reference.reference().raw_name()
                    ),
                    Label::new(
                        reference.span(),
                        "semantic analysis needs parsed statement definitions",
                    ),
                ),
            );

            return None;
        };
        let diagnostics_before = self.diagnostic_checkpoint();
        let definition_bodies = parsed_reference.definition_bodies().to_vec();
        let mut checked_bodies = Vec::with_capacity(definition_bodies.len());
        let mut every_definition_is_valid = true;

        for definition in definition_bodies {
            if let Some(body) = self.check_statement_sequence(
                statement_root,
                definition.code_block_index(),
                definition.body(),
                return_type,
                environment,
                sequence,
            ) {
                checked_bodies.push(body);
            } else {
                every_definition_is_valid = false;
            }
        }

        if !every_definition_is_valid || self.diagnostics_changed_since(diagnostics_before) {
            None
        } else {
            // Checking each definition body has already advanced the caller's
            // shared effective-sequence cursor. This aggregate is retained on
            // the scrap-reference HIR for lowering and other structural clients;
            // the surrounding source walk must not apply it a second time.
            let control_flow_summary = checked_bodies
                .iter()
                .fold(HIRControlFlowSummary::normal(), |summary, body| {
                    summary.then(body.control_flow_summary())
                });
            Some(HIRStatementScrapReference {
                span: reference.span(),
                raw_name: reference.reference().raw_name().to_owned(),
                definition_bodies: checked_bodies,
                control_flow_summary,
            })
        }
    }

    fn parsed_declaration_scrap_reference(
        &self,
        module: ModuleID,
        code_block_index: usize,
        reference: &ScrapReferenceSyntax,
    ) -> Option<&'syntax ParsedDeclarationScrapReference> {
        if module != self.module_layout.primary {
            return None;
        }
        ParsedScrapSyntaxInput::new(
            self.declaration_scrap_references,
            self.struct_body_scrap_references,
            self.statement_scrap_references,
        )
        .with_enum_body_references(self.enum_body_scrap_references)
        .declaration_reference(code_block_index, reference)
    }

    fn parsed_statement_scrap_reference(
        &self,
        module: ModuleID,
        code_block_index: usize,
        reference: &ScrapReferenceStatementSyntax,
    ) -> Option<&'syntax ParsedStatementScrapReference> {
        if module != self.module_layout.primary {
            return None;
        }
        self.statement_scrap_references
            .iter()
            .find(|parsed_reference| {
                parsed_reference.reference_code_block_index() == code_block_index
                    && parsed_reference
                        .reference()
                        .reference()
                        .token()
                        .token_index()
                        == reference.reference().token().token_index()
                    && parsed_reference
                        .reference()
                        .reference()
                        .token()
                        .span()
                        .source_id()
                        == reference.reference().token().span().source_id()
            })
    }

    /// Finds the parsed definitions selected for one field-position reference.
    ///
    /// Code-block, token, and source identity together form the same exact
    /// coordinate used by declaration and statement scrap inventories.
    ///
    fn parsed_struct_body_scrap_reference(
        &self,
        module: ModuleID,
        code_block_index: usize,
        reference: &ScrapReferenceSyntax,
    ) -> Option<&'syntax ParsedStructBodyScrapReference> {
        if module != self.module_layout.primary {
            return None;
        }
        self.struct_body_scrap_references
            .iter()
            .find(|parsed_reference| {
                parsed_reference.reference_code_block_index() == code_block_index
                    && parsed_reference.reference().token().token_index()
                        == reference.token().token_index()
                    && parsed_reference.reference().token().span().source_id()
                        == reference.token().span().source_id()
            })
    }

    /// Finds parsed definitions selected for one enum-case-position reference.
    fn parsed_enum_body_scrap_reference(
        &self,
        module: ModuleID,
        code_block_index: usize,
        reference: &ScrapReferenceSyntax,
    ) -> Option<&'syntax ParsedEnumBodyScrapReference> {
        if module != self.module_layout.primary {
            return None;
        }
        self.enum_body_scrap_references
            .iter()
            .find(|parsed_reference| {
                parsed_reference.reference_code_block_index() == code_block_index
                    && parsed_reference.reference().token().token_index()
                        == reference.token().token_index()
                    && parsed_reference.reference().token().span().source_id()
                        == reference.token().span().source_id()
            })
    }

    fn check_return_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        statement: &ReturnStatementSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> CheckedStatementDraft {
        let expression = if let Some(expression) = statement.expression() {
            self.fully_check_expression(statement_root, expression, return_type, environment)
        } else {
            let unit = self.prechecked_unit_expression(statement.return_token().span());
            self.coerce_expression(
                statement_root,
                unit,
                return_type,
                self.provider_visibility_context(environment.body_scope),
            )
        };
        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("a return draft belongs to its statement root");

        CheckedStatementDraft::Return {
            owner,
            span: statement.span(),
            expression,
            target: environment
                .exit_target
                .expect("return statements are checked only inside a function body"),
        }
    }

    /// Resolves a bare body identifier through the indexed function scope.
    ///
    /// Both runtime parameters and compile-time generic parameters lower to
    /// the same identity-bearing HIR form. Their checked types differ, but the
    /// expression checker does not invent a categorical distinction between
    /// the two kinds of value.
    fn precheck_identifier_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &IdentifierExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let name = expression.name().text();
        if let Some(local) = environment.resolve_active_local(name, expression.span()) {
            return match local {
                ActiveLocalResolution::Place(place) => PrecheckedExpression::Place(place),
                ActiveLocalResolution::Poisoned(recovery_type) => PrecheckedExpression::Checked(
                    HIRExpression::Error(HIRErrorExpression::new(expression.span(), recovery_type)),
                ),
            };
        }
        if self
            .visible_module_namespace(environment.body_scope, name)
            .is_some()
        {
            self.diagnose_bare_module_namespace(inference_root, expression, "a runtime value");
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                expression.span(),
                self.types.error(),
            )));
        }
        let lookup = self.declarations.lookup(environment.body_scope, name);
        let declaration = match lookup {
            NameLookup::Unique(candidate) => candidate.declaration(),
            NameLookup::Overloaded(overloads) => {
                let OverloadCandidateValidation::Valid(candidates) =
                    self.validated_overload_candidates(inference_root, &overloads)
                else {
                    return PrecheckedExpression::Checked(HIRExpression::Error(
                        HIRErrorExpression::new(expression.span(), self.types.error()),
                    ));
                };
                return PrecheckedExpression::Deferred(DeferredExpression::OverloadSet(
                    DeferredOverloadSet::new(
                        name,
                        expression.span(),
                        candidates
                            .iter()
                            .map(|candidate| candidate.declaration())
                            .collect::<Vec<_>>(),
                    ),
                ));
            }
            NameLookup::NotFound => {
                self.diagnose_unresolved_body_name(inference_root, expression, environment);
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(expression.span(), self.types.error()),
                ));
            }
        };
        let content = self
            .declarations
            .content(declaration.content())
            .expect("body lookup candidates should resolve in the declaration index");
        let denotes_function_declaration = match content.kind() {
            DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CompilerOperation(_) => true,
            DeclContentKind::Generic(generic) => self
                .declarations
                .content(generic.inner_content())
                .is_some_and(|inner| matches!(inner.kind(), DeclContentKind::Function(_))),
            DeclContentKind::Alias(_)
            | DeclContentKind::BuiltinType(_)
            | DeclContentKind::CoreScalarType(_)
            | DeclContentKind::CoreStringType(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::Struct(_)
            | DeclContentKind::Enum(_)
            | DeclContentKind::TargetCarrier(_)
            | DeclContentKind::ForeignByteRegionType(_)
            | DeclContentKind::TargetPointerConstructor(_)
            | DeclContentKind::ForeignByteRegionOperation(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_) => false,
        };
        if denotes_function_declaration {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "function values are not implemented yet",
                    Label::new(
                        expression.span(),
                        "this name denotes a function declaration, but only direct calls can use it yet",
                    ),
                ),
            );
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                expression.span(),
                self.types.error(),
            )));
        }

        // Value parameters remain ordinary body values. A direct `inout`
        // parameter instead denotes caller-owned storage for this activation,
        // so preserve its place category before the general value-declaration
        // path can manufacture a parameter-reference expression.
        if let Some(parameter) = environment
            .function_parameters
            .iter()
            .find(|parameter| parameter.declaration.content() == declaration.content())
        {
            if parameter.passing_mode() == ParameterPassingMode::Inout {
                return PrecheckedExpression::Place(HIRPlace::InoutParameter(
                    HIRInoutParameterPlace::at_use(
                        parameter.declaration(),
                        expression.span(),
                        parameter.checked_type(),
                    ),
                ));
            }
        }

        let selected = self.body_value_declaration(declaration, environment);
        let Some((declaration, checked_type)) = selected else {
            self.diagnose_unknown_name(inference_root, expression);
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                expression.span(),
                self.types.error(),
            )));
        };

        if self.types.is_function_type(checked_type) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "function values are not implemented yet",
                    Label::new(
                        expression.span(),
                        "this parameter has a known function type, but its runtime value cannot be materialized yet",
                    ),
                ),
            );
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                expression.span(),
                self.types.error(),
            )));
        }

        PrecheckedExpression::Checked(HIRExpression::ParameterReference(
            HIRParameterReferenceExpression {
                span: expression.span(),
                declaration,
                name: name.to_owned(),
                checked_type,
            },
        ))
    }

    /// Recovers the checked value contract for one body-visible parameter.
    ///
    /// Runtime function parameters and compile-time generic parameters occupy
    /// different source telescopes, but both can be referenced as values while
    /// checking a generic body. Keeping their lookup in one operation ensures
    /// ordinary identifier use and indirect-call capability checks classify
    /// the same declaration in the same way.
    ///
    fn body_value_declaration(
        &self,
        declaration: DeclRef,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<(DeclRef, CheckedTypeTerm)> {
        let content = self
            .declarations
            .content(declaration.content())
            .expect("a body-visible declaration should resolve in the declaration index");

        match content.kind() {
            DeclContentKind::FunctionParameter(_) => environment
                .function_parameters
                .iter()
                .find(|parameter| parameter.declaration.content() == declaration.content())
                .map(|parameter| (parameter.declaration, parameter.checked_type)),
            DeclContentKind::GenericParameter(_) => environment
                .generic_parameters
                .iter()
                .find(|parameter| parameter.declaration.content() == declaration.content())
                .map(|parameter| (parameter.declaration, parameter.declared_type)),
            DeclContentKind::Alias(_)
            | DeclContentKind::BuiltinType(_)
            | DeclContentKind::CoreScalarType(_)
            | DeclContentKind::CoreStringType(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::Struct(_)
            | DeclContentKind::Enum(_)
            | DeclContentKind::TargetCarrier(_)
            | DeclContentKind::ForeignByteRegionType(_)
            | DeclContentKind::TargetPointerConstructor(_)
            | DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CompilerOperation(_)
            | DeclContentKind::ForeignByteRegionOperation(_)
            | DeclContentKind::Generic(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_) => None,
        }
    }

    /// Returns candidates only when their declaration set has independent meaning.
    ///
    /// Duplicate parameters, structurally invalid declaration groups, and
    /// duplicate callable signatures already own diagnostics at their
    /// declarations. Every consumer of a raw same-name bucket passes through
    /// this gate so contextual lookup cannot add a use-site cascade to those
    /// errors. Only a validated function group has overload meaning.
    fn validated_overload_candidates(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        overloads: &OverloadSet,
    ) -> OverloadCandidateValidation {
        if overloads.candidates().iter().any(|candidate| {
            let binding = self
                .declarations
                .content(candidate.declaration().content())
                .expect("a lookup candidate should resolve in the declaration index")
                .binding();

            let is_indexed_function = self
                .indexed_functions
                .iter()
                .any(|function| function.binding == binding);
            let is_direct_nongeneric_callable = matches!(
                self.declarations
                    .content(candidate.declaration().content())
                    .map(DeclContent::kind),
                Some(DeclContentKind::CompilerOperation(_) | DeclContentKind::ForeignFunction(_),)
            );
            !is_indexed_function && !is_direct_nongeneric_callable
        }) {
            return OverloadCandidateValidation::Invalid;
        }
        let contributing_scope = overloads
            .candidates()
            .first()
            .expect("an overload set contains at least two candidates")
            .contributing_scope();
        debug_assert!(overloads
            .candidates()
            .iter()
            .all(|candidate| candidate.contributing_scope() == contributing_scope));
        if self
            .active_redeclaration_validations
            .iter()
            .any(|active| active.scope == contributing_scope)
        {
            return OverloadCandidateValidation::Deferred;
        }
        let redeclarations =
            self.query_redeclaration_validation(Some(inference_root), contributing_scope);
        if overloads
            .candidates()
            .iter()
            .any(|candidate| redeclarations.is_duplicate(candidate.declaration().content()))
        {
            return OverloadCandidateValidation::Invalid;
        }

        OverloadCandidateValidation::Valid(overloads.candidates().to_vec().into_boxed_slice())
    }

    /// Emits one ambiguity only if its raw same-name bucket proves valid.
    fn report_overload_use_diagnostic(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        overloads: &OverloadSet,
        diagnostic: Diagnostic,
    ) {
        match self.validated_overload_candidates(inference_root, overloads) {
            OverloadCandidateValidation::Valid(_) => {
                self.emit_inference_diagnostic(inference_root, diagnostic);
            }
            OverloadCandidateValidation::Invalid => {}
            OverloadCandidateValidation::Deferred => {
                let contributing_scope = overloads
                    .candidates()
                    .first()
                    .expect("an overload set contains at least two candidates")
                    .contributing_scope();
                let active = self
                    .active_redeclaration_validations
                    .iter_mut()
                    .rev()
                    .find(|active| active.scope == contributing_scope)
                    .expect("deferred overload validation retains its active namespace frame");
                active
                    .deferred_overload_diagnostics
                    .push(DeferredOverloadDiagnostic {
                        candidate_contents: overloads
                            .candidates()
                            .iter()
                            .map(|candidate| candidate.declaration().content())
                            .collect(),
                        diagnostic,
                    });
            }
        }
    }

    fn precheck_call_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source: DirectCallSyntax<'_>,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let DirectCallSyntax {
            expression,
            authorization,
            ..
        } = source;
        // Duplicate labels belong to the written call, not to any candidate or
        // invocation capability. Preserve and validate that evidence before
        // lookup so every callee form observes the same call-boundary rule.
        //
        let written_arguments = expression
            .arguments()
            .iter()
            .map(|argument| {
                let label = argument
                    .external_label()
                    .map(|label| WrittenExternalLabel::new(label.text(), label.span()));
                match argument.passing_mode() {
                    None => WrittenArgument::new(argument.span(), label),
                    Some(PassingModeSyntax::Inout(marker)) => {
                        WrittenArgument::inout(argument.span(), label, marker.span())
                    }
                }
            })
            .collect::<Vec<_>>();
        let written_arguments = match ValidatedWrittenArguments::try_new(written_arguments) {
            Ok(arguments) => arguments,
            Err(duplicate) => {
                self.diagnose_duplicate_written_argument_label(inference_root, duplicate);
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(expression.span(), self.types.error()),
                ));
            }
        };

        // Indirect invocation is a more fundamental missing capability than
        // matching a valid label sequence within that invocation. Once the
        // call-wide duplicate rule has passed, classify a known function-typed
        // value so labeled and unlabeled spellings diagnose the same operation.
        //
        if let ExpressionSyntax::Identifier(callee) = expression.callee().unparenthesized() {
            let active_local =
                environment.resolve_active_local(callee.name().text(), callee.span());
            if active_local.is_none() {
                if let NameLookup::Unique(candidate) = self
                    .declarations
                    .lookup(environment.body_scope, callee.name().text())
                {
                    if self.is_authenticated_tuple_family_declaration(candidate.declaration()) {
                        return self.precheck_named_tuple_construction(
                            inference_root,
                            expression,
                            authorization,
                            environment,
                        );
                    }
                    let is_function_typed_value = self
                        .body_value_declaration(candidate.declaration(), environment)
                        .is_some_and(|(_, checked_type)| self.types.is_function_type(checked_type));
                    if is_function_typed_value {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "indirect calls through function values are not implemented yet",
                                Label::new(
                                    callee.span(),
                                    "this value has a known function type, but only direct declaration calls are lowered",
                                ),
                            ),
                        );
                        return PrecheckedExpression::Checked(HIRExpression::Error(
                            HIRErrorExpression::new(expression.span(), self.types.error()),
                        ));
                    }
                }
            }
        }

        let resolved_callee = match expression.callee().unparenthesized() {
            ExpressionSyntax::Identifier(callee_syntax) => {
                if let Some(local) = environment
                    .resolve_active_local(callee_syntax.name().text(), callee_syntax.span())
                {
                    return match local {
                        ActiveLocalResolution::Place(_) => self.diagnose_unsupported_local_call(
                            inference_root,
                            expression,
                            callee_syntax,
                        ),
                        ActiveLocalResolution::Poisoned(recovery_type) => {
                            PrecheckedExpression::Checked(HIRExpression::Error(
                                HIRErrorExpression::new(expression.span(), recovery_type),
                            ))
                        }
                    };
                }
                if self
                    .visible_module_namespace(environment.body_scope, callee_syntax.name().text())
                    .is_some()
                {
                    self.diagnose_bare_module_namespace(
                        inference_root,
                        callee_syntax,
                        "a callable value",
                    );
                    return PrecheckedExpression::Checked(HIRExpression::Error(
                        HIRErrorExpression::new(expression.span(), self.types.error()),
                    ));
                }
                if matches!(
                    self.declarations
                        .lookup(environment.body_scope, callee_syntax.name().text()),
                    NameLookup::NotFound
                ) {
                    self.diagnose_unresolved_body_name(inference_root, callee_syntax, environment);
                    return PrecheckedExpression::Checked(HIRExpression::Error(
                        HIRErrorExpression::new(expression.span(), self.types.error()),
                    ));
                }
                if let NameLookup::Overloaded(overloads) = self
                    .declarations
                    .lookup(environment.body_scope, callee_syntax.name().text())
                {
                    let OverloadCandidateValidation::Valid(candidates) =
                        self.validated_overload_candidates(inference_root, &overloads)
                    else {
                        return PrecheckedExpression::Checked(HIRExpression::Error(
                            HIRErrorExpression::new(expression.span(), self.types.error()),
                        ));
                    };
                    return self.precheck_deferred_direct_call(
                        inference_root,
                        source,
                        DeferredDirectCallSource {
                            spelling: callee_syntax.name().text(),
                            source_span: callee_syntax.span(),
                            candidates: &candidates,
                        },
                        &written_arguments,
                        environment,
                    );
                }

                // A uniquely named generic still needs the same contextual
                // inference transaction as one member of an overload set.
                // Preserve it as a one-candidate deferred call so argument and
                // result evidence reach candidate-local telescope solving
                // before any specialization environment becomes durable.
                if let NameLookup::Unique(candidate) = self
                    .declarations
                    .lookup(environment.body_scope, callee_syntax.name().text())
                {
                    let declaration = candidate.declaration();
                    let content_kind = self
                        .declarations
                        .content(declaration.content())
                        .expect("a unique lookup candidate has indexed declaration content")
                        .kind()
                        .clone();
                    let constructed_type = match content_kind {
                        DeclContentKind::Struct(structure) => self
                            .types
                            .struct_type_for_declaration(structure.struct_id(), declaration),
                        DeclContentKind::Alias(_) => {
                            let alias_value =
                                self.query_alias_value(Some(inference_root), declaration);
                            if alias_value.contains_error() {
                                return PrecheckedExpression::Checked(HIRExpression::Error(
                                    HIRErrorExpression::new(expression.span(), self.types.error()),
                                ));
                            }
                            self.types
                                .project_type_term(alias_value)
                                .ok()
                                .and_then(|type_| match self.types.data(type_.type_id()) {
                                    Some(TypeData::Struct(_)) => Some(type_),
                                    _ => None,
                                })
                        }
                        _ => None,
                    };
                    if let Some(structure_type) = constructed_type {
                        if let HIRCallAuthorization::ExplicitUnsafe { marker_span } = authorization
                        {
                            self.emit_inference_diagnostic(
                                inference_root,
                                Diagnostic::new(
                                    Severity::Error,
                                    format!(
                                        "redundant `unsafe` marker on construction of `{}`",
                                        callee_syntax.name().text()
                                    ),
                                    Label::new(
                                        marker_span,
                                        "this marker does not authorize an unsafe operation",
                                    ),
                                )
                                .with_secondary_label(Label::new(
                                    callee_syntax.span(),
                                    "memberwise struct construction is safe",
                                )),
                            );
                            return PrecheckedExpression::Checked(HIRExpression::Error(
                                HIRErrorExpression::new(expression.span(), self.types.error()),
                            ));
                        }
                        return self.precheck_memberwise_struct_construction(
                            inference_root,
                            expression,
                            StructConstructionCallee::new(
                                callee_syntax.name().text(),
                                callee_syntax.span(),
                            ),
                            structure_type,
                            &written_arguments,
                            environment,
                        );
                    }

                    if self.declaration_is_generic_function(candidate.declaration()) {
                        return self.precheck_deferred_direct_call(
                            inference_root,
                            source,
                            DeferredDirectCallSource {
                                spelling: callee_syntax.name().text(),
                                source_span: callee_syntax.span(),
                                candidates: &[candidate],
                            },
                            &written_arguments,
                            environment,
                        );
                    }
                }

                let Some((callee, signature)) = self.resolve_direct_function_callee(
                    inference_root,
                    callee_syntax,
                    environment.body_scope,
                ) else {
                    return PrecheckedExpression::Checked(HIRExpression::Error(
                        HIRErrorExpression::new(expression.span(), self.types.error()),
                    ));
                };

                ResolvedDirectCallee {
                    spelling: callee_syntax.name().text().to_owned(),
                    source_span: callee_syntax.span(),
                    declaration: callee,
                    signature,
                }
            }
            ExpressionSyntax::GenericApplication(application) => {
                if let ExpressionSyntax::Identifier(base) = application.base().unparenthesized() {
                    if let Some(local) =
                        environment.resolve_active_local(base.name().text(), base.span())
                    {
                        return match local {
                            ActiveLocalResolution::Place(_) => self
                                .diagnose_unsupported_local_call(inference_root, expression, base),
                            ActiveLocalResolution::Poisoned(recovery_type) => {
                                PrecheckedExpression::Checked(HIRExpression::Error(
                                    HIRErrorExpression::new(expression.span(), recovery_type),
                                ))
                            }
                        };
                    }
                    if self
                        .visible_module_namespace(environment.body_scope, base.name().text())
                        .is_some()
                    {
                        self.diagnose_bare_module_namespace(
                            inference_root,
                            base,
                            "a callable value",
                        );
                        return PrecheckedExpression::Checked(HIRExpression::Error(
                            HIRErrorExpression::new(expression.span(), self.types.error()),
                        ));
                    }
                    if matches!(
                        self.declarations
                            .lookup(environment.body_scope, base.name().text()),
                        NameLookup::NotFound
                    ) {
                        self.diagnose_unresolved_body_name(inference_root, base, environment);
                        return PrecheckedExpression::Checked(HIRExpression::Error(
                            HIRErrorExpression::new(expression.span(), self.types.error()),
                        ));
                    }
                    match self
                        .declarations
                        .lookup(environment.body_scope, base.name().text())
                    {
                        NameLookup::Overloaded(overloads) => {
                            let OverloadCandidateValidation::Valid(candidates) =
                                self.validated_overload_candidates(inference_root, &overloads)
                            else {
                                return PrecheckedExpression::Checked(HIRExpression::Error(
                                    HIRErrorExpression::new(expression.span(), self.types.error()),
                                ));
                            };
                            return self.precheck_explicit_generic_call(
                                inference_root,
                                source,
                                ExplicitGenericCallSource {
                                    application,
                                    spelling: Cow::Borrowed(base.name().text()),
                                    source_span: base.span(),
                                    candidates: &candidates,
                                    written_arguments: &written_arguments,
                                },
                                environment,
                            );
                        }
                        NameLookup::Unique(candidate) => {
                            if self
                                .generic_struct_source(candidate.declaration())
                                .is_some()
                            {
                                let structure_type = self.resolve_body_type_expression(
                                    inference_root,
                                    expression.callee(),
                                    environment,
                                );
                                if structure_type.contains_error() {
                                    return PrecheckedExpression::Checked(HIRExpression::Error(
                                        HIRErrorExpression::new(
                                            expression.span(),
                                            self.types.error(),
                                        ),
                                    ));
                                }
                                if let HIRCallAuthorization::ExplicitUnsafe { marker_span } =
                                    authorization
                                {
                                    self.emit_inference_diagnostic(
                                        inference_root,
                                        Diagnostic::new(
                                            Severity::Error,
                                            format!(
                                                "redundant `unsafe` marker on construction of `{}`",
                                                base.name().text()
                                            ),
                                            Label::new(
                                                marker_span,
                                                "this marker does not authorize an unsafe operation",
                                            ),
                                        )
                                        .with_secondary_label(Label::new(
                                            application.span(),
                                            "memberwise struct construction is safe",
                                        )),
                                    );
                                    return PrecheckedExpression::Checked(HIRExpression::Error(
                                        HIRErrorExpression::new(
                                            expression.span(),
                                            self.types.error(),
                                        ),
                                    ));
                                }
                                return self.precheck_memberwise_struct_construction(
                                    inference_root,
                                    expression,
                                    StructConstructionCallee::new(base.name().text(), base.span()),
                                    structure_type,
                                    &written_arguments,
                                    environment,
                                );
                            }

                            let is_generic_function = self
                                .declarations
                                .content(candidate.declaration().content())
                                .and_then(|content| match content.kind() {
                                    DeclContentKind::Generic(generic) => {
                                        self.declarations.content(generic.inner_content())
                                    }
                                    _ => None,
                                })
                                .is_some_and(|inner| {
                                    matches!(inner.kind(), DeclContentKind::Function(_))
                                });
                            if is_generic_function {
                                return self.precheck_explicit_generic_call(
                                    inference_root,
                                    source,
                                    ExplicitGenericCallSource {
                                        application,
                                        spelling: Cow::Borrowed(base.name().text()),
                                        source_span: base.span(),
                                        candidates: &[candidate],
                                        written_arguments: &written_arguments,
                                    },
                                    environment,
                                );
                            }
                        }
                        NameLookup::NotFound => {}
                    }
                }
                if let ExpressionSyntax::MemberAccess(member) = application.base().unparenthesized()
                {
                    if let Some(call) = self.precheck_qualified_explicit_generic_call(
                        inference_root,
                        source,
                        application,
                        member,
                        &written_arguments,
                        environment,
                    ) {
                        return call;
                    }
                    let type_environment = TypeExpressionResolutionEnvironment::Body {
                        starting_scope: environment.body_scope,
                        generic_parameters: environment.generic_parameters,
                        local_bindings: environment.local_bindings,
                        match_pattern_bindings: environment.match_pattern_bindings,
                    };
                    let Some(selection) = self.select_qualified_type_member(
                        inference_root,
                        member,
                        application.base(),
                        type_environment,
                    ) else {
                        return PrecheckedExpression::Checked(HIRExpression::Error(
                            HIRErrorExpression::new(expression.span(), self.types.error()),
                        ));
                    };
                    if let Some(structure) = self.generic_struct_source(selection.declaration) {
                        let generic_name =
                            format!("{}.{}", selection.module_spelling, member.member().text());
                        let structure_type = self.resolve_nominal_type_application(
                            inference_root,
                            application,
                            &generic_name,
                            selection.declaration,
                            NominalTypeApplicationSource::Struct(structure),
                            type_environment,
                        );
                        if structure_type.contains_error() {
                            return PrecheckedExpression::Checked(HIRExpression::Error(
                                HIRErrorExpression::new(expression.span(), self.types.error()),
                            ));
                        }
                        if let HIRCallAuthorization::ExplicitUnsafe { marker_span } = authorization
                        {
                            self.emit_inference_diagnostic(
                                inference_root,
                                Diagnostic::new(
                                    Severity::Error,
                                    format!(
                                        "redundant `unsafe` marker on construction of `{generic_name}`"
                                    ),
                                    Label::new(
                                        marker_span,
                                        "this marker does not authorize an unsafe operation",
                                    ),
                                )
                                .with_secondary_label(Label::new(
                                    application.span(),
                                    "memberwise struct construction is safe",
                                )),
                            );
                            return PrecheckedExpression::Checked(HIRExpression::Error(
                                HIRErrorExpression::new(expression.span(), self.types.error()),
                            ));
                        }
                        return self.precheck_memberwise_struct_construction(
                            inference_root,
                            expression,
                            StructConstructionCallee::new(&generic_name, member.span()),
                            structure_type,
                            &written_arguments,
                            environment,
                        );
                    }
                }
                return self.diagnose_invalid_explicit_generic_callee(
                    inference_root,
                    expression,
                    application,
                    environment,
                );
            }
            ExpressionSyntax::MemberAccess(member) => {
                if let Some(construction) = self.precheck_enum_case_construction(
                    inference_root,
                    expression,
                    member,
                    authorization,
                    &written_arguments,
                    environment,
                ) {
                    return construction;
                }
                return self.precheck_qualified_module_call(
                    inference_root,
                    source,
                    member,
                    &written_arguments,
                    environment,
                );
            }
            _ => {
                return self.diagnose_unsupported_call_form(inference_root, expression);
            }
        };

        self.precheck_unique_direct_call(
            inference_root,
            source,
            &written_arguments,
            resolved_callee,
            environment,
        )
    }

    /// Applies one explicit clause to an exact imported-module function set.
    ///
    /// This operation claims only a proven imported namespace whose exact
    /// declaration bucket denotes callable candidates. A local base remains
    /// authoritative, a private member is absent from exported lookup, and a
    /// type-valued member continues through the existing construction path. A
    /// known nongeneric callable receives its focused diagnostic here. Generic
    /// candidates enter the same deferred telescope and overload transaction
    /// as an unqualified explicit application.
    fn precheck_qualified_explicit_generic_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source: DirectCallSyntax<'_>,
        application: &GenericApplicationExpressionSyntax,
        member: &MemberAccessExpressionSyntax,
        written_arguments: &ValidatedWrittenArguments,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<PrecheckedExpression> {
        let ExpressionSyntax::Identifier(base) = member.base().unparenthesized() else {
            return None;
        };
        if environment
            .resolve_active_local(base.name().text(), base.span())
            .is_some()
        {
            return None;
        }
        let module = self.visible_module_namespace(environment.body_scope, base.name().text())?;
        let member_name = member.member().text();
        let spelling = format!("{}.{member_name}", base.name().text());

        match self.lookup_direct_module_member(module, member_name) {
            NameLookup::Overloaded(overloads) => {
                let OverloadCandidateValidation::Valid(candidates) =
                    self.validated_overload_candidates(inference_root, &overloads)
                else {
                    return Some(PrecheckedExpression::Checked(HIRExpression::Error(
                        HIRErrorExpression::new(source.expression.span(), self.types.error()),
                    )));
                };
                Some(self.precheck_explicit_generic_call(
                    inference_root,
                    source,
                    ExplicitGenericCallSource {
                        application,
                        spelling: Cow::Owned(spelling),
                        source_span: member.span(),
                        candidates: &candidates,
                        written_arguments,
                    },
                    environment,
                ))
            }
            NameLookup::Unique(candidate)
                if self.declaration_is_generic_function(candidate.declaration()) =>
            {
                Some(self.precheck_explicit_generic_call(
                    inference_root,
                    source,
                    ExplicitGenericCallSource {
                        application,
                        spelling: Cow::Owned(spelling),
                        source_span: member.span(),
                        candidates: &[candidate],
                        written_arguments,
                    },
                    environment,
                ))
            }
            NameLookup::Unique(candidate)
                if self
                    .declarations
                    .content(candidate.declaration().content())
                    .is_some_and(|content| {
                        matches!(
                            content.kind(),
                            DeclContentKind::Function(_)
                                | DeclContentKind::ForeignFunction(_)
                                | DeclContentKind::KernelIntrinsic(_)
                                | DeclContentKind::CompilerOperation(_)
                        )
                    }) =>
            {
                let diagnostic = Diagnostic::new(
                    Severity::Error,
                    format!("`{spelling}` does not accept explicit generic arguments"),
                    Label::new(application.span(), "this qualified callable is not generic"),
                );
                let diagnostic = if let Some(span) =
                    self.diagnostic_name_span_for_declaration(candidate.declaration())
                {
                    diagnostic.with_secondary_label(Label::new(span, "callable declared here"))
                } else {
                    diagnostic
                };
                self.emit_inference_diagnostic(inference_root, diagnostic);
                Some(PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(source.expression.span(), self.types.error()),
                )))
            }
            NameLookup::NotFound | NameLookup::Unique(_) => None,
        }
    }

    /// Resolves and checks one exact `Module.member(...)` direct call.
    ///
    /// Runtime values shadow the namespace before this operation consumes the
    /// checked import edge. Member lookup is then restricted to the target's
    /// declaration root and feeds the same unique/deferred call pipelines as
    /// unqualified source. No imported declaration is copied into lexical
    /// lookup, and no target-prelude declaration can enter the candidate set.
    fn precheck_qualified_module_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source: DirectCallSyntax<'_>,
        member: &MemberAccessExpressionSyntax,
        written_arguments: &ValidatedWrittenArguments,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let DirectCallSyntax { expression, .. } = source;
        let ExpressionSyntax::Identifier(base) = member.base().unparenthesized() else {
            return self.diagnose_unsupported_call_form(inference_root, expression);
        };
        if let Some(local) = environment.resolve_active_local(base.name().text(), base.span()) {
            return match local {
                ActiveLocalResolution::Place(_) => {
                    self.diagnose_unsupported_call_form(inference_root, expression)
                }
                ActiveLocalResolution::Poisoned(recovery_type) => PrecheckedExpression::Checked(
                    HIRExpression::Error(HIRErrorExpression::new(expression.span(), recovery_type)),
                ),
            };
        }
        let Some(module) =
            self.visible_module_namespace(environment.body_scope, base.name().text())
        else {
            return self.diagnose_unsupported_call_form(inference_root, expression);
        };

        let member_name = member.member().text();
        let spelling = format!("{}.{member_name}", base.name().text());
        let lookup = self.lookup_direct_module_member(module, member_name);
        let candidate = match lookup {
            NameLookup::NotFound => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "module `{}` has no direct member `{member_name}`",
                            base.name().text()
                        ),
                        Label::new(
                            member.member().span(),
                            "no declaration with this name belongs to the imported module root",
                        ),
                    ),
                );
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(expression.span(), self.types.error()),
                ));
            }
            NameLookup::Overloaded(overloads) => {
                if overloads.candidates().iter().all(|candidate| {
                    self.declarations
                        .content(candidate.declaration().content())
                        .is_some_and(|content| {
                            matches!(
                                content.kind(),
                                DeclContentKind::ForeignByteRegionOperation(_)
                            )
                        })
                }) {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!(
                                "`{spelling}` is only valid as an immediate foreign-call region argument"
                            ),
                            Label::new(
                                member.span(),
                                "this non-first-class operation cannot produce a Lace value",
                            ),
                        ),
                    );
                    return PrecheckedExpression::Checked(HIRExpression::Error(
                        HIRErrorExpression::new(expression.span(), self.types.error()),
                    ));
                }
                let OverloadCandidateValidation::Valid(candidates) =
                    self.validated_overload_candidates(inference_root, &overloads)
                else {
                    return PrecheckedExpression::Checked(HIRExpression::Error(
                        HIRErrorExpression::new(expression.span(), self.types.error()),
                    ));
                };
                return self.precheck_deferred_direct_call(
                    inference_root,
                    source,
                    DeferredDirectCallSource {
                        spelling: &spelling,
                        source_span: member.span(),
                        candidates: &candidates,
                    },
                    written_arguments,
                    environment,
                );
            }
            NameLookup::Unique(candidate) => candidate,
        };
        let declaration = candidate.declaration();

        if self.declaration_is_generic_function(declaration) {
            return self.precheck_deferred_direct_call(
                inference_root,
                source,
                DeferredDirectCallSource {
                    spelling: &spelling,
                    source_span: member.span(),
                    candidates: &[candidate],
                },
                written_arguments,
                environment,
            );
        }

        let content_kind = self
            .declarations
            .content(declaration.content())
            .expect("a direct module-member candidate has indexed content")
            .kind();
        if !matches!(
            content_kind,
            DeclContentKind::Function(_)
                | DeclContentKind::ForeignFunction(_)
                | DeclContentKind::KernelIntrinsic(_)
                | DeclContentKind::CompilerOperation(_)
        ) {
            let label = if matches!(content_kind, DeclContentKind::Struct(_)) {
                "qualified struct construction is not implemented by this direct-function lookup"
            } else {
                "this direct member does not denote a function"
            };
            let diagnostic = Diagnostic::new(
                Severity::Error,
                format!("module member `{spelling}` is not a directly callable function"),
                Label::new(member.member().span(), label),
            );
            let diagnostic =
                if let Some(span) = self.diagnostic_name_span_for_declaration(declaration) {
                    diagnostic.with_secondary_label(Label::new(span, "member declared here"))
                } else {
                    diagnostic
                };
            self.emit_inference_diagnostic(inference_root, diagnostic);
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                expression.span(),
                self.types.error(),
            )));
        }

        let signature = self.query_callable_signature(Some(inference_root), declaration);
        if signature.contains_error() {
            return PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
                expression.span(),
                self.types.error(),
            )));
        }
        self.precheck_unique_direct_call(
            inference_root,
            source,
            written_arguments,
            ResolvedDirectCallee {
                spelling,
                source_span: member.span(),
                declaration,
                signature,
            },
            environment,
        )
    }

    /// Preserves one exact callable candidate set for contextual selection.
    fn precheck_deferred_direct_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source_syntax: DirectCallSyntax<'_>,
        source: DeferredDirectCallSource<'_>,
        written_arguments: &ValidatedWrittenArguments,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let DirectCallSyntax {
            expression,
            span,
            authorization,
        } = source_syntax;
        debug_assert!(!source.candidates.is_empty());
        let arguments = expression
            .arguments()
            .iter()
            .map(|argument| {
                self.precheck_expression(inference_root, argument.expression(), environment)
            })
            .collect::<Vec<_>>();
        let callee = DeferredOverloadSet::new(
            source.spelling,
            source.source_span,
            source
                .candidates
                .iter()
                .map(|candidate| candidate.declaration())
                .collect::<Vec<_>>(),
        );
        PrecheckedExpression::Deferred(DeferredExpression::Call(Box::new(DeferredCall::new(
            span,
            callee,
            authorization,
            None,
            PrecheckedCallArguments::new(written_arguments.clone(), arguments),
            self.provider_visibility_context(environment.body_scope),
            environment.generic_requirements.to_vec(),
        ))))
    }

    /// Reports whether one selected declaration wraps a generic function.
    fn declaration_is_generic_function(&self, declaration: DeclRef) -> bool {
        self.declarations
            .content(declaration.content())
            .and_then(|content| match content.kind() {
                DeclContentKind::Generic(generic) => {
                    self.declarations.content(generic.inner_content())
                }
                _ => None,
            })
            .is_some_and(|inner| matches!(inner.kind(), DeclContentKind::Function(_)))
    }

    /// Diagnoses the residual explicit-generic callee forms.
    ///
    /// Every valid direct identifier generic function has already entered the
    /// deferred candidate pipeline before this seam. Keeping only diagnostics
    /// here preserves wrong-kind, unresolved-name, and unsupported-base
    /// behavior without reviving a second unique-callee specialization path.
    fn diagnose_invalid_explicit_generic_callee(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &CallExpressionSyntax,
        application: &GenericApplicationExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        if let ExpressionSyntax::Identifier(base) = application.base().unparenthesized() {
            match self
                .declarations
                .lookup(environment.body_scope, base.name().text())
            {
                NameLookup::NotFound => {
                    self.diagnose_unresolved_body_name(inference_root, base, environment);
                }
                NameLookup::Overloaded(_) => unreachable!(
                    "overloaded explicit generic callees enter deferred selection before diagnosis"
                ),
                NameLookup::Unique(_) => {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            format!("`{}` is not a generic function", base.name().text()),
                            Label::new(
                                base.span(),
                                "generic call arguments require callable generic content",
                            ),
                        ),
                    );
                }
            }
        } else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "this generic-application base is not implemented yet",
                    Label::new(
                        application.base().span(),
                        "the prototype currently requires a direct identifier generic base",
                    ),
                ),
            );
        }

        PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
            expression.span(),
            self.types.error(),
        )))
    }

    /// Rejects a call whose callee is neither an identifier nor a module member.
    fn diagnose_unsupported_call_form(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &CallExpressionSyntax,
    ) -> PrecheckedExpression {
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "this function-call form is not implemented yet",
                Label::new(
                    expression.callee().span(),
                    "the prototype currently requires an identifier or exact module member",
                ),
            ),
        );
        PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
            expression.span(),
            self.types.error(),
        )))
    }

    /// Matches and checks one already-resolved unique nongeneric direct call.
    ///
    /// This phase first derives matcher input from the canonical signature,
    /// then decides the complete source-to-parameter correspondence before any
    /// expression is elaborated. Successful arguments are checked in source
    /// evaluation order and deposited by parameter ordinal, producing the
    /// label-free positional HIR contract consumed by lowering.
    ///
    fn precheck_unique_direct_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source: DirectCallSyntax<'_>,
        written_arguments: &ValidatedWrittenArguments,
        resolved_callee: ResolvedDirectCallee,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let DirectCallSyntax {
            expression,
            span,
            authorization,
        } = source;
        let ResolvedDirectCallee {
            spelling,
            source_span,
            declaration,
            signature,
        } = resolved_callee;
        let matchable_parameters = signature
            .parameters()
            .iter()
            .enumerate()
            .map(|(ordinal, parameter)| {
                MatchableParameter::with_passing_mode(
                    ordinal,
                    parameter.external_label(),
                    parameter.passing_mode(),
                    ParameterProvision::Required,
                )
            })
            .collect::<Vec<_>>();
        let argument_match = match match_arguments(
            &matchable_parameters,
            written_arguments,
            ArgumentNotation::ExplicitLabels,
        ) {
            Ok(argument_match) => argument_match,
            Err(failure) => {
                self.diagnose_unique_direct_call_argument_mismatch(
                    inference_root,
                    expression,
                    declaration,
                    &spelling,
                    &signature,
                    failure,
                );
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(expression.span(), signature.return_type()),
                ));
            }
        };
        assert!(
            argument_match.omitted_parameter_ordinals().is_empty(),
            "the implemented unique direct-call subset has no defaulted parameters",
        );

        // The unique nongeneric fast path may commit HIR only when source
        // authorization already agrees with the selected callable's effects.
        // A mismatch must enter the ordinary candidate transaction so argument
        // typing, result context, and the authorization diagnostic retain the
        // same ordering and recovery behavior as every deferred call. Written
        // labels were deliberately validated above because their call-boundary
        // diagnostic takes precedence over candidate applicability.
        if !overload::authorization_admits_effects(&authorization, signature.effects()) {
            let arguments = expression
                .arguments()
                .iter()
                .map(|argument| {
                    self.precheck_expression(inference_root, argument.expression(), environment)
                })
                .collect::<Vec<_>>();
            let callee = DeferredOverloadSet::new(&spelling, source_span, [declaration]);
            return PrecheckedExpression::Deferred(DeferredExpression::Call(Box::new(
                DeferredCall::new(
                    span,
                    callee,
                    authorization,
                    None,
                    PrecheckedCallArguments::new(written_arguments.clone(), arguments),
                    self.provider_visibility_context(environment.body_scope),
                    environment.generic_requirements.to_vec(),
                ),
            )));
        }

        let mut positional_arguments = (0..signature.parameters().len())
            .map(|_| None)
            .collect::<Vec<Option<HIRCallArgument>>>();
        let mut active_inout_arguments = Vec::<ActiveInoutArgument>::new();
        for (argument, parameter_ordinal) in expression
            .arguments()
            .iter()
            .zip(argument_match.parameter_ordinals())
        {
            let parameter = &signature.parameters()[*parameter_ordinal];
            let Some(checked_argument) = self.check_unique_direct_call_argument(
                inference_root,
                argument,
                declaration,
                parameter,
                &mut active_inout_arguments,
                environment,
            ) else {
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(expression.span(), signature.return_type()),
                ));
            };
            assert!(
                positional_arguments[*parameter_ordinal]
                    .replace(checked_argument)
                    .is_none(),
                "argument matching assigns each parameter ordinal at most once",
            );
        }
        let arguments = positional_arguments
            .into_iter()
            .map(|argument| {
                argument.expect("an all-required successful match supplies every parameter")
            })
            .collect();

        let call = HIRCallExpression {
            span,
            call_site: HIRCallSite::Named {
                spelling,
                callee_span: source_span,
            },
            authorization,
            callee: declaration,
            arguments,
            evidence_arguments: Vec::new(),
            checked_type: signature.return_type(),
        };
        PrecheckedExpression::Checked(
            self.specialize_checked_string_operation_call(inference_root, call),
        )
    }

    /// Reifies an exact authenticated String call into its semantic HIR form.
    ///
    /// Ordinary lookup, labels, effects, conversions, and evaluation order have
    /// already selected and checked the call. Only the sealed compiler-operation
    /// identity may enter this branch; an ordinary same-named function remains
    /// an ordinary [`HIRExpression::Call`]. Static rejection is intentionally
    /// limited to facts visible in this checked tree, while every other index
    /// retains an explicit runtime trap obligation.
    fn specialize_checked_string_operation_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        call: HIRCallExpression,
    ) -> HIRExpression {
        let operation = self
            .declarations
            .content(call.callee.content())
            .and_then(|content| match content.kind() {
                DeclContentKind::CompilerOperation(content) => {
                    match content.operation().operation() {
                        CompilerOperation::String(operation) => Some(operation),
                        CompilerOperation::Target(_) | CompilerOperation::ScalarBoundary(_) => None,
                    }
                }
                _ => None,
            });
        let Some(operation) = operation else {
            return HIRExpression::Call(Box::new(call));
        };
        assert!(
            call.evidence_arguments.is_empty(),
            "Core String operations carry no generic conformance evidence"
        );
        let operation_id = self
            .string_operations
            .operation(operation)
            .expect("a selected String compiler operation is authenticated")
            .id();
        assert_eq!(
            operation_id.declaration(),
            call.callee,
            "String operation selection preserves the exact authenticated declaration"
        );
        let result_type = call.checked_type;
        let span = call.span;
        let mut arguments = call.arguments.into_iter();
        let operand = match arguments
            .next()
            .expect("every String observation takes a String operand")
        {
            HIRCallArgument::Value(value) => value,
            HIRCallArgument::Inout(_) | HIRCallArgument::ForeignByteRegion(_) => {
                unreachable!("authenticated String observations accept value parameters")
            }
        };

        match operation {
            StringOperation::UTF8CodeUnitCount => {
                assert!(
                    arguments.next().is_none(),
                    "the count observation has exactly one operand"
                );
                HIRExpression::StringCodeUnitCount(Box::new(HIRStringCodeUnitCountExpression::new(
                    span,
                    operation_id,
                    operand,
                    result_type,
                )))
            }
            StringOperation::UTF8CodeUnitAt => {
                let index = match arguments
                    .next()
                    .expect("the code-unit observation takes an index")
                {
                    HIRCallArgument::Value(value) => value,
                    HIRCallArgument::Inout(_) | HIRCallArgument::ForeignByteRegion(_) => {
                        unreachable!("authenticated String observations accept value parameters")
                    }
                };
                assert!(
                    arguments.next().is_none(),
                    "the code-unit observation has exactly two operands"
                );
                let index_source_span = index.span();
                let known_index = transparent_integer_literal_value(&index);
                let literal_count = transparent_string_literal(&operand)
                    .map(|literal| literal.utf8_code_unit_count());
                let bounds_evidence = match (known_index, literal_count) {
                    (Some(index), _) if index < 0 => {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "String UTF-8 code-unit index is always out of bounds",
                                Label::new(index_source_span, "this index is negative"),
                            )
                            .with_note("a dynamically out-of-range String index traps at runtime"),
                        );
                        return HIRExpression::Error(HIRErrorExpression::new(span, result_type));
                    }
                    (Some(index), Some(count)) if index as u128 >= count as u128 => {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "String UTF-8 code-unit index is always out of bounds",
                                Label::new(
                                    index_source_span,
                                    format!(
                                        "index {index} cannot select one of this literal's {count} UTF-8 code units"
                                    ),
                                ),
                            )
                            .with_note(
                                "a dynamically out-of-range String index traps at runtime",
                            ),
                        );
                        return HIRExpression::Error(HIRErrorExpression::new(span, result_type));
                    }
                    (Some(_), Some(_)) => HIRStringBoundsEvidence::KnownInBounds,
                    (Some(_), None) | (None, _) => HIRStringBoundsEvidence::RuntimeGuardRequired,
                };
                HIRExpression::StringCodeUnit(Box::new(HIRStringCodeUnitExpression::new(
                    span,
                    operation_id,
                    operand,
                    index,
                    bounds_evidence,
                    result_type,
                )))
            }
        }
    }

    /// Checks one source argument against an already-selected direct parameter.
    ///
    /// Value slots retain the existing contextual-conversion path. `inout`
    /// slots instead require a checked writable place of the exact canonical
    /// type. The active-root inventory models only this call's left-to-right
    /// synchronous access interval: every later value or place access is
    /// compared with roots whose exclusive borrow has already begun.
    fn check_unique_direct_call_argument(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        argument: &lace_syntax::CallArgumentSyntax,
        outer_callee: DeclRef,
        parameter: &CallableParameterSignature,
        active_inout_arguments: &mut Vec<ActiveInoutArgument>,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<HIRCallArgument> {
        if let Some(kind) = self
            .types
            .foreign_byte_region_kind(parameter.checked_type())
        {
            return self.check_foreign_byte_region_call_argument(
                inference_root,
                argument,
                outer_callee,
                kind,
                active_inout_arguments,
                environment,
            );
        }
        match parameter.passing_mode() {
            ParameterPassingMode::Value => {
                let checked = self
                    .fully_check_expression(
                        inference_root,
                        argument.expression(),
                        parameter.checked_type(),
                        environment,
                    )
                    .into_subexpression(self, inference_root);
                self.accept_value_call_argument(inference_root, checked, active_inout_arguments)
            }
            ParameterPassingMode::Inout => {
                let marker_span = argument
                    .passing_mode()
                    .map(PassingModeSyntax::span)
                    .expect("argument matching requires an explicit inout marker");
                let prepared =
                    self.precheck_expression(inference_root, argument.expression(), environment);
                if prepared.contains_error() {
                    self.recover_deferred_expression_questions(inference_root, &prepared);
                    return None;
                }
                let place = match prepared {
                    PrecheckedExpression::Place(place) => place,
                    prepared => {
                        self.recover_deferred_expression_questions(inference_root, &prepared);
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "`inout` argument must designate a writable place",
                                Label::new(
                                    argument.expression().span(),
                                    "this expression produces a value rather than designating storage",
                                ),
                            )
                            .with_secondary_label(Label::new(
                                marker_span,
                                "this marker requires an existing writable place",
                            )),
                        );
                        return None;
                    }
                };
                self.accept_inout_call_argument(
                    inference_root,
                    argument.span(),
                    marker_span,
                    place,
                    parameter.checked_type(),
                    active_inout_arguments,
                )
            }
        }
    }

    /// Checks the sole expression form that may inhabit a region parameter.
    ///
    /// The outer declaration must already be the uniquely selected foreign
    /// callable. The nested callee must resolve to an authenticated region
    /// operation in an imported module namespace. This deliberately bypasses
    /// ordinary call elaboration: successful construction produces only a
    /// nested call operand, while every other use of the same declaration
    /// remains non-callable.
    fn check_foreign_byte_region_call_argument(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        argument: &lace_syntax::CallArgumentSyntax,
        outer_callee: DeclRef,
        expected_kind: ForeignByteRegionKind,
        active_inout_arguments: &mut Vec<ActiveInoutArgument>,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<HIRCallArgument> {
        let outer_is_foreign = self
            .declarations
            .content(outer_callee.content())
            .is_some_and(|content| matches!(content.kind(), DeclContentKind::ForeignFunction(_)));
        if !outer_is_foreign {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "`{}` is only valid as a direct foreign-call parameter",
                        expected_kind.qualified_name(),
                    ),
                    Label::new(
                        argument.span(),
                        "an ordinary Lace call cannot receive a byte-region capability",
                    ),
                ),
            );
            return None;
        }

        let ExpressionSyntax::Call(construction) = argument.expression().unparenthesized() else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "`{}` requires an immediate matching C region constructor",
                        expected_kind.qualified_name(),
                    ),
                    Label::new(
                        argument.expression().span(),
                        "construct the region directly in this foreign-call argument",
                    ),
                ),
            );
            return None;
        };
        let candidate_operations = self.resolve_foreign_byte_region_operations(
            inference_root,
            construction,
            expected_kind,
            environment,
        )?;
        let expected_labels = match expected_kind {
            ForeignByteRegionKind::ReadOnly => ["from", "starting_at", "count"],
            ForeignByteRegionKind::Mutable => ["into", "starting_at", "count"],
        };
        let [source_syntax, start_syntax, count_syntax] = construction.arguments() else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "byte-region construction requires exactly three arguments",
                    Label::new(
                        construction.span(),
                        "provide the source, starting offset, and selected byte count",
                    ),
                ),
            );
            return None;
        };
        if construction
            .arguments()
            .iter()
            .zip(expected_labels)
            .any(|(argument, expected)| {
                argument.external_label().map(|label| label.text()) != Some(expected)
            })
        {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "byte-region constructor labels do not match its compiler contract",
                    Label::new(
                        construction.span(),
                        format!(
                            "write `{}:`, `starting_at:`, then `count:` in this order",
                            expected_labels[0],
                        ),
                    ),
                ),
            );
            return None;
        }
        if start_syntax.passing_mode().is_some() || count_syntax.passing_mode().is_some() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "byte-region bounds are ordinary value arguments",
                    Label::new(
                        construction.span(),
                        "remove the passing-mode marker from `starting_at` or `count`",
                    ),
                ),
            );
            return None;
        }

        // Source evaluation precedes overload selection. Both read-only
        // operations have the same source-facing name, so result capability
        // cannot distinguish them. The once-prepared value's exact checked
        // Core identity is the sole overload discriminator and is retained in
        // HIR rather than rediscovered by lowering.
        let (source, source_type, source_kind, available_count) = match expected_kind {
            ForeignByteRegionKind::ReadOnly => {
                if source_syntax.passing_mode().is_some() {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "read-only byte regions take their source by value",
                            Label::new(source_syntax.span(), "remove this passing-mode marker"),
                        ),
                    );
                    return None;
                }
                let prepared = self.precheck_expression(
                    inference_root,
                    source_syntax.expression(),
                    environment,
                );
                let draft = self.synthesize_expression(inference_root, prepared);
                if draft.known_expression().is_none() {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "cannot infer this byte-region source without a known Core type",
                            Label::new(
                                source_syntax.expression().span(),
                                "provide an expression with a known fixed Byte Array or String type",
                            ),
                        ),
                    );
                    return None;
                }
                let checked = draft.into_subexpression(self, inference_root);
                let source_type = checked.checked_type();
                let HIRCallArgument::Value(checked) = self.accept_value_call_argument(
                    inference_root,
                    checked,
                    active_inout_arguments,
                )?
                else {
                    unreachable!("value admission returns a value argument")
                };

                if let Some(array) = self.types.array_type_data(source_type) {
                    if Some(array.element()) != self.types.core_byte() {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "byte-region source Array must contain `Byte` elements",
                                Label::new(
                                    source_syntax.expression().span(),
                                    format!(
                                        "this Array contains `{}`",
                                        format_diagnostic_display(
                                            &self.types.display(array.element())
                                        ),
                                    ),
                                ),
                            ),
                        );
                        return None;
                    }
                    (
                        HIRForeignByteRegionSource::ReadOnlyArray(Box::new(checked)),
                        source_type,
                        ForeignByteRegionSourceKind::ByteArray,
                        ForeignByteRegionAvailableCount::FixedArray(array.count().clone()),
                    )
                } else if Some(source_type) == self.types.core_string() {
                    let literal_count = transparent_string_literal(&checked)
                        .map(HIRStringLiteralExpression::utf8_code_unit_count)
                        .and_then(|count| i128::try_from(count).ok());
                    (
                        HIRForeignByteRegionSource::ReadOnlyString(Box::new(checked)),
                        source_type,
                        ForeignByteRegionSourceKind::String,
                        ForeignByteRegionAvailableCount::String { literal_count },
                    )
                } else {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "read-only byte-region source must be a fixed Byte Array or String",
                            Label::new(
                                source_syntax.expression().span(),
                                format!(
                                    "this source has type `{}`",
                                    format_diagnostic_display(&self.types.display(source_type)),
                                ),
                            ),
                        ),
                    );
                    return None;
                }
            }
            ForeignByteRegionKind::Mutable => {
                let marker_span = source_syntax
                    .passing_mode()
                    .map(PassingModeSyntax::span)
                    .unwrap_or_else(|| source_syntax.span());
                if source_syntax.passing_mode().is_none() {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "mutable Array byte regions require an explicit `inout` source",
                            Label::new(
                                source_syntax.span(),
                                "write `into: inout <writable-array-place>`",
                            ),
                        ),
                    );
                    return None;
                }
                let prepared = self.precheck_expression(
                    inference_root,
                    source_syntax.expression(),
                    environment,
                );
                let PrecheckedExpression::Place(place) = prepared else {
                    self.recover_deferred_expression_questions(inference_root, &prepared);
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "mutable byte-region source must designate a writable Array place",
                            Label::new(
                                source_syntax.expression().span(),
                                "this expression does not designate writable storage",
                            ),
                        ),
                    );
                    return None;
                };
                let array_type = place.stored_type();
                let HIRCallArgument::Inout(checked) = self.accept_inout_call_argument(
                    inference_root,
                    source_syntax.span(),
                    marker_span,
                    place,
                    array_type,
                    active_inout_arguments,
                )?
                else {
                    unreachable!("inout admission returns an inout argument")
                };
                let Some(array) = self.types.array_type_data(array_type) else {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "mutable byte-region source must be a fixed Array",
                            Label::new(
                                source_syntax.expression().span(),
                                format!(
                                    "this source has type `{}`",
                                    format_diagnostic_display(&self.types.display(array_type)),
                                ),
                            ),
                        ),
                    );
                    return None;
                };
                if Some(array.element()) != self.types.core_byte() {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "byte-region source Array must contain `Byte` elements",
                            Label::new(
                                source_syntax.expression().span(),
                                format!(
                                    "this Array contains `{}`",
                                    format_diagnostic_display(&self.types.display(array.element())),
                                ),
                            ),
                        ),
                    );
                    return None;
                }
                (
                    HIRForeignByteRegionSource::MutableArray(Box::new(checked)),
                    array_type,
                    ForeignByteRegionSourceKind::ByteArray,
                    ForeignByteRegionAvailableCount::FixedArray(array.count().clone()),
                )
            }
        };

        let matching_operations = candidate_operations
            .into_iter()
            .filter(|candidate| candidate.operation().source_kind() == source_kind)
            .collect::<Vec<_>>();
        let [operation] = matching_operations.as_slice() else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "the compiler-provided C component has no authenticated {} overload for this source",
                        expected_kind.qualified_name(),
                    ),
                    Label::new(
                        source_syntax.expression().span(),
                        "the prepared source identity does not match exactly one region operation",
                    ),
                ),
            );
            return None;
        };
        let operation = *operation;

        let start = self
            .fully_check_expression(
                inference_root,
                start_syntax.expression(),
                self.types.int(),
                environment,
            )
            .into_subexpression(self, inference_root);
        let HIRCallArgument::Value(start) =
            self.accept_value_call_argument(inference_root, start, active_inout_arguments)?
        else {
            unreachable!("a checked bound is value-passed")
        };
        let count = self
            .fully_check_expression(
                inference_root,
                count_syntax.expression(),
                self.types.int(),
                environment,
            )
            .into_subexpression(self, inference_root);
        let HIRCallArgument::Value(count) =
            self.accept_value_call_argument(inference_root, count, active_inout_arguments)?
        else {
            unreachable!("a checked bound is value-passed")
        };
        let bounds_evidence = self.check_foreign_byte_region_bounds(
            inference_root,
            construction.span(),
            available_count,
            &start,
            &count,
        )?;

        let expected_type = self
            .target_facilities
            .byte_region_type(expected_kind)
            .expect("a checked region parameter has authenticated type evidence")
            .checked_type();
        Some(HIRCallArgument::ForeignByteRegion(Box::new(
            HIRForeignByteRegionCallArgument {
                span: construction.span(),
                operation,
                source,
                source_type,
                start: Box::new(start),
                count: Box::new(count),
                bounds_evidence,
                checked_type: expected_type,
            },
        )))
    }

    /// Resolves candidate operations only through an imported module namespace.
    ///
    /// Read-only Array and String operations intentionally survive this lookup
    /// together. Their shared result capability and source-facing name do not
    /// choose an overload; the caller selects exactly one only after preparing
    /// the source and observing its authenticated checked identity.
    fn resolve_foreign_byte_region_operations(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        construction: &CallExpressionSyntax,
        expected_kind: ForeignByteRegionKind,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<Vec<ForeignByteRegionOperationID>> {
        let ExpressionSyntax::MemberAccess(member) = construction.callee().unparenthesized() else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "byte-region constructor must be qualified by its imported C module",
                    Label::new(
                        construction.callee().span(),
                        "write `C.read_only_byte_region` or `C.mutable_byte_region`",
                    ),
                ),
            );
            return None;
        };
        let ExpressionSyntax::Identifier(base) = member.base().unparenthesized() else {
            return None;
        };
        let Some(module) =
            self.visible_module_namespace(environment.body_scope, base.name().text())
        else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!("module `{}` is not imported here", base.name().text()),
                    Label::new(
                        base.span(),
                        "import the C module before using its region operations",
                    ),
                ),
            );
            return None;
        };
        let candidates = match self.lookup_direct_module_member(module, member.member().text()) {
            NameLookup::NotFound => Vec::new(),
            NameLookup::Unique(candidate) => vec![candidate],
            NameLookup::Overloaded(overloads) => overloads.candidates().to_vec(),
        };
        let matching = candidates
            .iter()
            .filter_map(|candidate| {
                self.declarations
                    .content(candidate.declaration().content())
                    .and_then(|content| match content.kind() {
                        DeclContentKind::ForeignByteRegionOperation(operation)
                            if operation.operation().operation().result_kind() == expected_kind =>
                        {
                            Some(operation.operation())
                        }
                        _ => None,
                    })
            })
            .collect::<Vec<_>>();
        if matching.is_empty() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "`{}.{}` is not the matching authenticated `{}` constructor",
                        base.name().text(),
                        member.member().text(),
                        expected_kind.qualified_name(),
                    ),
                    Label::new(
                        member.span(),
                        "only the compiler-provided matching C operation can form this operand",
                    ),
                ),
            );
            return None;
        }
        Some(matching)
    }

    /// Discharges literal bounds or retains the exact later-phase obligation.
    fn check_foreign_byte_region_bounds(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        available_count: ForeignByteRegionAvailableCount,
        start: &HIRExpression,
        count: &HIRExpression,
    ) -> Option<HIRForeignByteRegionBoundsEvidence> {
        let (source_count, can_defer_to_specialization) = match available_count {
            ForeignByteRegionAvailableCount::FixedArray(array_count) => {
                let source_count = match array_count {
                    CompileTimeNormalForm::Concrete(value) => {
                        value.as_signed_integer().map(|(_, _, value)| value)
                    }
                    CompileTimeNormalForm::Neutral(_) | CompileTimeNormalForm::Poisoned { .. } => {
                        None
                    }
                };
                (source_count, true)
            }
            ForeignByteRegionAvailableCount::String { literal_count } => (literal_count, false),
        };
        let literal_start = match start {
            HIRExpression::IntegerLiteral(value) => Some(value.value()),
            _ => None,
        };
        let literal_count = match count {
            HIRExpression::IntegerLiteral(value) => Some(value.value()),
            _ => None,
        };

        // Reject every violation already implied by the facts in hand, rather
        // than waiting for all three quantities to become concrete. A
        // negative bound is invalid for every specialization; with a known
        // Array extent, either bound exceeding the complete extent is likewise
        // necessarily invalid even when its peer remains dynamic. The joint
        // `start + count` proof is written as subtraction so host arithmetic
        // cannot overflow while checking source-authored integers.
        let necessarily_invalid = literal_start.is_some_and(|start| {
            start < 0 || source_count.is_some_and(|available| start > available)
        }) || literal_count.is_some_and(|count| {
            count < 0 || source_count.is_some_and(|available| count > available)
        }) || match (source_count, literal_start, literal_count) {
            (Some(available), Some(start), Some(count))
                if start >= 0 && start <= available && count >= 0 =>
            {
                count > available - start
            }
            _ => false,
        };
        if necessarily_invalid {
            let known_start = literal_start
                .map(|value| value.to_string())
                .unwrap_or_else(|| "runtime".to_owned());
            let known_count = literal_count
                .map(|value| value.to_string())
                .unwrap_or_else(|| "runtime".to_owned());
            let known_available = source_count
                .map(|value| value.to_string())
                .unwrap_or_else(|| "generic".to_owned());
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "byte-region bounds are statically out of range",
                    Label::new(
                        span,
                        format!(
                            "required `0 <= start <= start + count <= {known_available}`, found start {known_start} and count {known_count}",
                        ),
                    ),
                ),
            );
            return None;
        }

        if let (Some(_available), Some(start), Some(count)) =
            (source_count, literal_start, literal_count)
        {
            return Some(HIRForeignByteRegionBoundsEvidence::KnownInBounds { start, count });
        }
        Some(if source_count.is_some() || !can_defer_to_specialization {
            HIRForeignByteRegionBoundsEvidence::RuntimeGuardRequired
        } else {
            HIRForeignByteRegionBoundsEvidence::DeferredToSpecialization {
                start: literal_start,
                count: literal_count,
            }
        })
    }

    /// Admits one checked value operand while earlier exclusive operands live.
    ///
    /// Argument expressions evaluate left-to-right. Consequently, a read or
    /// nested call inside a later value operand overlaps every earlier
    /// `inout` access in the same call. The root inventory intentionally ends
    /// at the call boundary; a following statement may borrow the place again.
    pub(crate) fn accept_value_call_argument(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        checked: HIRExpression,
        active_inout_arguments: &[ActiveInoutArgument],
    ) -> Option<HIRCallArgument> {
        let mut accesses = Vec::new();
        checked.collect_accessed_places(&mut accesses);
        if let Some((access_span, earlier_span)) = accesses.iter().find_map(|access| {
            active_inout_arguments
                .iter()
                .find(|active| {
                    Self::prove_places_spatially_disjoint(0, &active.place, &access.place).is_none()
                })
                .map(|earlier| (access.span, earlier.span))
        }) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "later argument conflicts with an active `inout` argument",
                    Label::new(
                        access_span,
                        "this access overlaps an earlier exclusive argument",
                    ),
                )
                .with_secondary_label(Label::new(
                    earlier_span,
                    "exclusive access began while preparing this argument",
                )),
            );
            return None;
        }
        Some(HIRCallArgument::Value(checked))
    }

    /// Admits one exact writable place and extends the call-local borrow set.
    ///
    /// Place preparation executes any retained Array-index expressions before
    /// the terminal exclusive access begins. Each such expression is checked
    /// against earlier active places. The terminal place then needs one
    /// pairwise spatial proof for every earlier `inout` operand.
    pub(crate) fn accept_inout_call_argument(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        marker_span: Span,
        place: HIRPlace,
        expected_type: CheckedTypeTerm,
        active_inout_arguments: &mut Vec<ActiveInoutArgument>,
    ) -> Option<HIRCallArgument> {
        if !place.capabilities().is_writable() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "`inout` argument must be writable",
                    Label::new(place.span(), "this place is read-only"),
                )
                .with_secondary_label(Label::new(
                    marker_span,
                    "exclusive read-write access was requested here",
                )),
            );
            return None;
        }
        if place.stored_type() != expected_type {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "`inout` argument type must exactly match its parameter",
                    Label::new(
                        place.span(),
                        format!(
                            "this place stores `{}`",
                            format_diagnostic_display(&self.types.display(place.stored_type())),
                        ),
                    ),
                )
                .with_secondary_label(Label::new(
                    marker_span,
                    format!(
                        "the parameter requires `{}` without conversion",
                        format_diagnostic_display(&self.types.display(expected_type)),
                    ),
                )),
            );
            return None;
        }

        let mut preparation_accesses = Vec::new();
        place.collect_preparation_accesses(&mut preparation_accesses);
        if let Some((access, earlier)) = preparation_accesses.iter().find_map(|access| {
            active_inout_arguments
                .iter()
                .find(|active| {
                    Self::prove_places_spatially_disjoint(0, &active.place, &access.place).is_none()
                })
                .map(|earlier| (access, earlier))
        }) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "later argument conflicts with an active `inout` argument",
                    Label::new(
                        access.span,
                        "this index expression accesses storage already borrowed exclusively",
                    ),
                )
                .with_secondary_label(Label::new(
                    earlier.span,
                    "exclusive access began while preparing this argument",
                )),
            );
            return None;
        }

        let mut disjointness = Vec::with_capacity(active_inout_arguments.len());
        for (earlier_inout_ordinal, earlier) in active_inout_arguments.iter().enumerate() {
            let Some(evidence) = Self::prove_places_spatially_disjoint(
                earlier_inout_ordinal,
                &earlier.place,
                &place,
            ) else {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "simultaneous `inout` arguments are not proven disjoint",
                        Label::new(
                            place.span(),
                            "this place may overlap an earlier exclusive argument",
                        ),
                    )
                    .with_secondary_label(Label::new(
                        earlier.span,
                        "the earlier exclusive access began here",
                    ))
                    .with_note(
                        "same-Array element places currently require unequal compile-time constant indices",
                    ),
                );
                return None;
            };
            disjointness.push(evidence);
        }

        active_inout_arguments.push(ActiveInoutArgument {
            place: place.clone(),
            span,
        });
        Some(HIRCallArgument::Inout(HIRInoutCallArgument::new(
            span,
            marker_span,
            place,
            disjointness,
        )))
    }

    /// Proves the narrow spatial relationship admitted by direct calls.
    ///
    /// Different roots are disjoint by the language's activation invariants.
    /// Same-root paths must remain identical until one common Array edge
    /// selects two unequal concrete indices. Requiring an identical prefix
    /// keeps this first proof surface deliberately conservative: distinct
    /// fields, dynamic inequality, and richer path algebra remain valid future
    /// extensions rather than assumptions hidden in this checker.
    fn prove_places_spatially_disjoint(
        earlier_inout_ordinal: usize,
        earlier: &HIRPlace,
        current: &HIRPlace,
    ) -> Option<HIRInoutDisjointnessEvidence> {
        let earlier_root = earlier.root_identity();
        let current_root = current.root_identity();
        if earlier_root != current_root {
            return Some(HIRInoutDisjointnessEvidence::DistinctUniqueRoots {
                earlier_inout_ordinal,
                earlier_root,
                current_root,
            });
        }

        for (projection_ordinal, (earlier_projection, current_projection)) in earlier
            .projections()
            .iter()
            .zip(current.projections())
            .enumerate()
        {
            match (earlier_projection, current_projection) {
                (
                    HIRPlaceProjection::StoredField(earlier),
                    HIRPlaceProjection::StoredField(current),
                ) if earlier.field() == current.field() => {}
                (
                    HIRPlaceProjection::TupleElement(earlier),
                    HIRPlaceProjection::TupleElement(current),
                ) if earlier.ordinal() == current.ordinal() => {}
                (
                    HIRPlaceProjection::ArrayElement(earlier),
                    HIRPlaceProjection::ArrayElement(current),
                ) if earlier.array_type() == current.array_type() => {
                    let (Some(earlier_index), Some(current_index)) = (
                        earlier.normalized_known_index(),
                        current.normalized_known_index(),
                    ) else {
                        return None;
                    };
                    let (CompileTimeNormalForm::Concrete(_), CompileTimeNormalForm::Concrete(_)) =
                        (earlier_index, current_index)
                    else {
                        return None;
                    };
                    if earlier_index != current_index {
                        return Some(HIRInoutDisjointnessEvidence::UnequalArrayElementIndices {
                            earlier_inout_ordinal,
                            projection_ordinal,
                            array_type: earlier.array_type(),
                            earlier_index: earlier_index.clone(),
                            current_index: current_index.clone(),
                        });
                    }
                }
                _ => return None,
            }
        }
        None
    }

    /// Emits the one call-boundary diagnostic for a repeated written label.
    ///
    fn diagnose_duplicate_written_argument_label(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        duplicate: DuplicateWrittenLabel,
    ) {
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!("duplicate written label `{}`", duplicate.spelling()),
                Label::new(
                    duplicate.repeated_span(),
                    "this label is written more than once",
                ),
            )
            .with_secondary_label(Label::new(duplicate.first_span(), "first written here")),
        );
    }

    /// Translates a pure unique-candidate match failure into source diagnostics.
    ///
    /// Arity retains the established direct-call diagnostic. Label failures use
    /// the exact evidence selected by the matcher and never require expression
    /// elaboration to rediscover which parameter blocked an argument.
    ///
    fn diagnose_unique_direct_call_argument_mismatch(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &CallExpressionSyntax,
        callee: DeclRef,
        callee_name: &str,
        signature: &CallableSignature,
        failure: ArgumentMatchFailure,
    ) {
        match &failure {
            ArgumentMatchFailure::TooFewArguments {
                first_missing_parameter_ordinal,
            } => {
                debug_assert!(*first_missing_parameter_ordinal < signature.parameters().len());
                self.diagnose_wrong_argument_count(
                    inference_root,
                    expression,
                    callee,
                    callee_name,
                    signature.parameters().len(),
                );
                return;
            }
            ArgumentMatchFailure::TooManyArguments {
                first_excess_argument_span,
            } => {
                debug_assert_eq!(
                    first_excess_argument_span.source_id(),
                    expression.span().source_id(),
                );
                self.diagnose_wrong_argument_count(
                    inference_root,
                    expression,
                    callee,
                    callee_name,
                    signature.parameters().len(),
                );
                return;
            }
            ArgumentMatchFailure::MissingLabel {
                parameter_ordinal,
                expected_label,
                ..
            } => {
                debug_assert_eq!(
                    signature.parameters()[*parameter_ordinal].external_label(),
                    Some(expected_label.as_str()),
                );
            }
            ArgumentMatchFailure::UnexpectedLabel { .. }
            | ArgumentMatchFailure::OutOfOrderLabel { .. }
            | ArgumentMatchFailure::MissingInoutMarker { .. }
            | ArgumentMatchFailure::UnexpectedInoutMarker { .. } => {}
        }
        let diagnostic = focused_argument_label_mismatch_diagnostic(&failure);
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Rejects a call whose callee name has already selected local storage.
    ///
    /// Local-first lookup is a shadowing rule, not a fallback preference.  The
    /// declaration index must therefore remain unobserved even though calls
    /// through local function values are not implemented yet.
    ///
    fn diagnose_unsupported_local_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        call: &CallExpressionSyntax,
        callee: &IdentifierExpressionSyntax,
    ) -> PrecheckedExpression {
        let name = callee.name().text();
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!("cannot call local binding `{name}` yet"),
                Label::new(
                    callee.span(),
                    "calls through local values are not implemented yet",
                ),
            ),
        );
        PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
            call.span(),
            self.types.error(),
        )))
    }

    /// Preserves one explicit application for contextual candidate selection.
    ///
    /// Translating source generic arguments into compile-time terms does not
    /// depend on a candidate telescope, so it happens once here. Runtime label
    /// evidence and telescope validation remain deferred with the call:
    /// candidate checking can reject every non-winner before interning an
    /// environment.
    ///
    fn precheck_explicit_generic_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source_syntax: DirectCallSyntax<'_>,
        source: ExplicitGenericCallSource<'_, '_>,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let DirectCallSyntax {
            expression: call,
            span,
            authorization,
        } = source_syntax;
        let ExplicitGenericCallSource {
            application,
            spelling,
            source_span,
            candidates,
            written_arguments,
        } = source;
        // Every arity-compatible generic candidate may contribute context for
        // a source argument only when their telescopes unanimously normalize
        // to the same type at that slot. Each candidate owns an independent
        // telescope overlay, so a checked earlier argument can specialize a
        // dependent later type without publishing a candidate specialization.
        // Disagreement supplies no context at all. This preserves authenticated
        // compile-time operations such as `Int32` addition without letting
        // candidate order or one candidate's private expectation steer shared
        // source checking.
        let mut contextual_signatures = Vec::new();
        for candidate in candidates {
            let declaration = candidate.declaration();
            let is_generic = self
                .declarations
                .content(declaration.content())
                .is_some_and(|content| matches!(content.kind(), DeclContentKind::Generic(_)));
            if is_generic {
                let signature = self.query_generic_signature(Some(inference_root), declaration);
                if signature.written_parameter_count() == application.arguments().len() {
                    contextual_signatures.push(signature);
                }
            }
        }
        let empty_environment = CompileTimeNormalizer::new(
            &self.types,
            &self.declarations,
            &self.protocols,
            &self.semantic_database,
            &self.compile_time_terms,
        )
        .empty_environment();
        let mut contextual_telescopes = contextual_signatures
            .into_iter()
            .map(|signature| (signature, empty_environment.clone()))
            .collect::<Vec<_>>();
        let mut generic_arguments = Vec::with_capacity(application.arguments().len());
        let mut generic_argument_spans = Vec::with_capacity(application.arguments().len());
        let mut generic_argument_names = Vec::with_capacity(application.arguments().len());
        for (argument_index, argument) in application.arguments().iter().enumerate() {
            generic_argument_spans.push(argument.span());
            generic_argument_names.push(match argument.unparenthesized() {
                ExpressionSyntax::Identifier(identifier) => {
                    Some(identifier.name().text().to_owned())
                }
                _ => None,
            });
            let contextual_types = contextual_telescopes
                .iter()
                .map(|(signature, environment)| {
                    CompileTimeNormalizer::new(
                        &self.types,
                        &self.declarations,
                        &self.protocols,
                        &self.semantic_database,
                        &self.compile_time_terms,
                    )
                    .normalize_checked_type(
                        signature.parameters()[argument_index].declared_type(),
                        environment,
                    )
                    .ok()
                })
                .collect::<Vec<_>>();
            let expected_type = contextual_types.first().copied().flatten().filter(|first| {
                contextual_types
                    .iter()
                    .all(|candidate| candidate == &Some(*first))
            });
            let Some(argument) = self.pre_check_source_generic_argument(
                inference_root,
                argument,
                environment,
                expected_type,
            ) else {
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(call.span(), self.types.error()),
                ));
            };
            if let SourceSpecializationArgument::Resolved(SpecializationArgument::CompileTime(
                term,
            )) = argument
            {
                let normalizer = CompileTimeNormalizer::new(
                    &self.types,
                    &self.declarations,
                    &self.protocols,
                    &self.semantic_database,
                    &self.compile_time_terms,
                );
                if let Ok(normal) = normalizer.normalize(term, &normalizer.empty_environment()) {
                    for (signature, environment) in &mut contextual_telescopes {
                        *environment = environment.with_substitution(
                            signature.parameters()[argument_index].declaration(),
                            normal.clone(),
                        );
                    }
                }
            }
            generic_arguments.push(argument);
        }
        let argument_clause_span = Span::new(
            application.left_angle().span().source_id(),
            application.left_angle().span().start(),
            application.right_angle().span().end(),
        )
        .expect("one generic argument clause should form a valid source span");
        let explicit_generic_arguments = DeferredExplicitGenericArguments::new(
            application.span(),
            argument_clause_span,
            generic_arguments,
            generic_argument_spans,
            generic_argument_names,
        );
        let arguments = call
            .arguments()
            .iter()
            .map(|argument| {
                self.precheck_expression(inference_root, argument.expression(), environment)
            })
            .collect::<Vec<_>>();
        let callee = DeferredOverloadSet::new(
            spelling.as_ref(),
            source_span,
            candidates
                .iter()
                .map(|candidate| candidate.declaration())
                .collect::<Vec<_>>(),
        );

        PrecheckedExpression::Deferred(DeferredExpression::Call(Box::new(DeferredCall::new(
            span,
            callee,
            authorization,
            Some(explicit_generic_arguments),
            PrecheckedCallArguments::new(written_arguments.clone(), arguments),
            self.provider_visibility_context(environment.body_scope),
            environment.generic_requirements.to_vec(),
        ))))
    }

    /// Preserves a source generic argument until its candidate slot is known.
    ///
    /// Integer spellings cross syntax once but remain mathematical values.
    /// Candidate preparation later materializes that value as exact `Int` or
    /// `Int32` knowledge. Every other supported compile-time expression keeps
    /// the existing checked-term path.
    fn pre_check_source_generic_argument(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
        expected_type: Option<CheckedTypeTerm>,
    ) -> Option<SourceSpecializationArgument> {
        if matches!(
            expression.unparenthesized(),
            ExpressionSyntax::IntegerLiteral(_) | ExpressionSyntax::PrefixOperator(_)
        ) {
            let value = self.decode_source_signed_integer(inference_root, expression)?;
            let int_layout = self
                .target_description
                .lace_data_layout()
                .map(|layout| layout.int());
            return Some(SourceSpecializationArgument::SignedInteger { value, int_layout });
        }

        self.pre_check_compile_time_argument(inference_root, expression, environment, expected_type)
            .map(SourceSpecializationArgument::Resolved)
    }

    /// Decodes the exact integer and prefix-minus source forms.
    ///
    /// `None` means either that the expression is not an integer form or that a
    /// malformed/out-of-carrier spelling already received its sole diagnostic.
    /// Callers distinguish the former by inspecting the syntax before using
    /// this operation as an exclusive category test.
    fn decode_source_signed_integer(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
    ) -> Option<i128> {
        let (literal, is_negative) = match expression.unparenthesized() {
            ExpressionSyntax::IntegerLiteral(literal) => (literal, false),
            ExpressionSyntax::PrefixOperator(prefix) => {
                let ExpressionSyntax::IntegerLiteral(literal) = prefix.operand() else {
                    unreachable!("the parser admits prefix minus only before an integer literal")
                };
                (literal, true)
            }
            _ => return None,
        };

        match decode_signed_integer_literal_value(literal.token().text(), is_negative) {
            Ok(value) => Some(value),
            Err(IntegerLiteralMagnitudeError::InvalidSpelling) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "invalid integer literal spelling",
                        Label::new(
                            literal.span(),
                            "this literal does not follow Lace's radix and separator rules",
                        ),
                    ),
                );
                None
            }
            Err(IntegerLiteralMagnitudeError::ExceedsPrototypeCarrier) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "integer literal exceeds the compiler's current mathematical carrier",
                        Label::new(
                            expression.span(),
                            "this integer cannot yet be represented for contextual checking",
                        ),
                    ),
                );
                None
            }
        }
    }

    /// Crosses one ordinary source expression into the compile-time category.
    ///
    /// This operation recognizes syntax and declaration meaning, while the
    /// normalizer remains deliberately ignorant of source spellings. Infix
    /// source first follows ordinary metadata association and overload
    /// selection; only the exact validated standard-addition declaration may
    /// then reify `IntegerAdd` for specialization.
    fn pre_check_compile_time_argument(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
        expected_type: Option<CheckedTypeTerm>,
    ) -> Option<SpecializationArgument> {
        match expression.unparenthesized() {
            ExpressionSyntax::IntegerLiteral(literal) => {
                let value = match decode_int32_literal_value(literal.token().text()) {
                    Ok(value) => value,
                    Err(Int32LiteralDecodeError::InvalidSpelling) => {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "invalid integer literal spelling",
                                Label::new(
                                    literal.span(),
                                    "this literal does not follow Lace's radix and separator rules",
                                ),
                            ),
                        );

                        return None;
                    }
                    Err(Int32LiteralDecodeError::OutsideInt32Range) => {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "integer generic argument is outside the `Int32` range",
                                Label::new(
                                    literal.span(),
                                    "this integer cannot be represented as `Int32`",
                                ),
                            ),
                        );

                        return None;
                    }
                };

                Some(SpecializationArgument::CompileTime(
                    CompileTimeTerm::Concrete(self.types.int32_value(value)),
                ))
            }
            ExpressionSyntax::PrefixOperator(_) => {
                let value = self.decode_source_signed_integer(inference_root, expression)?;
                let Ok(value) = i32::try_from(value) else {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "integer generic argument is outside the `Int32` range",
                            Label::new(
                                expression.span(),
                                "this integer cannot be represented as `Int32`",
                            ),
                        ),
                    );
                    return None;
                };

                Some(SpecializationArgument::CompileTime(
                    CompileTimeTerm::Concrete(self.types.int32_value(value)),
                ))
            }
            ExpressionSyntax::Identifier(identifier) => {
                self.pre_check_compile_time_identifier(inference_root, identifier, environment)
            }
            ExpressionSyntax::FunctionType(_) | ExpressionSyntax::ArrayType(_) => {
                let checked_type =
                    self.resolve_body_type_expression(inference_root, expression, environment);
                Some(SpecializationArgument::CompileTime(
                    checked_type.as_compile_time_term(),
                ))
            }
            ExpressionSyntax::GenericApplication(_) => {
                let checked_type =
                    self.resolve_body_type_expression(inference_root, expression, environment);
                if checked_type.contains_error() {
                    None
                } else {
                    Some(SpecializationArgument::CompileTime(
                        checked_type.as_compile_time_term(),
                    ))
                }
            }
            ExpressionSyntax::InfixOperatorSequence(sequence) => self
                .pre_check_compile_time_infix_sequence(
                    inference_root,
                    sequence,
                    environment,
                    expected_type,
                ),
            ExpressionSyntax::MemberAccess(member) => {
                let has_type_directed_base = match member.base().unparenthesized() {
                    ExpressionSyntax::Identifier(base) => {
                        environment
                            .resolve_active_local(base.name().text(), base.span())
                            .is_some()
                            || self
                                .visible_module_namespace(
                                    environment.body_scope,
                                    base.name().text(),
                                )
                                .is_some()
                    }
                    _ => false,
                };
                if has_type_directed_base {
                    let checked_type =
                        self.resolve_body_type_expression(inference_root, expression, environment);
                    if checked_type.contains_error() {
                        return None;
                    }
                    return Some(SpecializationArgument::CompileTime(
                        checked_type.as_compile_time_term(),
                    ));
                } else {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "this expression is not available as a compile-time generic argument",
                            Label::new(
                                expression.span(),
                                "the prototype cannot evaluate this expression during compilation",
                            ),
                        ),
                    );
                }

                None
            }
            ExpressionSyntax::Parenthesized(_) => {
                unreachable!("compile-time argument checking removes grouping before dispatch")
            }
            ExpressionSyntax::BooleanLiteral(_)
            | ExpressionSyntax::StringLiteral(_)
            | ExpressionSyntax::Tuple(_)
            | ExpressionSyntax::ArrayLiteral(_)
            | ExpressionSyntax::RepeatedArray(_)
            | ExpressionSyntax::Call(_)
            | ExpressionSyntax::SubscriptAccess(_)
            | ExpressionSyntax::UnsafeCall(_)
            | ExpressionSyntax::Match(_)
            | ExpressionSyntax::Some(_)
            | ExpressionSyntax::Any(_)
            | ExpressionSyntax::TypeAscription(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "this expression is not available as a compile-time generic argument",
                        Label::new(
                            expression.span(),
                            "the prototype cannot evaluate this expression during compilation",
                        ),
                    ),
                );

                None
            }
        }
    }

    fn pre_check_compile_time_identifier(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        identifier: &IdentifierExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<SpecializationArgument> {
        let name = identifier.name().text();
        if let Some(local) = environment.resolve_active_local(name, identifier.span()) {
            return match local {
                ActiveLocalResolution::Place(place) => Some(SpecializationArgument::RuntimeOnly {
                    checked_type: place.stored_type(),
                }),
                ActiveLocalResolution::Poisoned(recovery_type) => {
                    Some(SpecializationArgument::RuntimeOnly {
                        checked_type: recovery_type,
                    })
                }
            };
        }
        if self
            .visible_module_namespace(environment.body_scope, name)
            .is_some()
        {
            self.diagnose_bare_module_namespace(inference_root, identifier, "a compile-time value");
            return None;
        }
        let declaration = match self.declarations.lookup(environment.body_scope, name) {
            NameLookup::NotFound => {
                self.diagnose_unresolved_body_name(inference_root, identifier, environment);

                return None;
            }
            NameLookup::Overloaded(overloads) => {
                self.report_overload_use_diagnostic(
                    inference_root,
                    &overloads,
                    Diagnostic::new(
                        Severity::Error,
                        format!("ambiguous compile-time generic argument `{name}`"),
                        Label::new(
                            identifier.span(),
                            "this name denotes more than one declaration candidate",
                        ),
                    ),
                );

                return None;
            }
            NameLookup::Unique(candidate) => candidate.declaration(),
        };
        let kind = self
            .declarations
            .content(declaration.content())
            .expect("a lookup candidate should resolve in the declaration index")
            .kind()
            .clone();

        match kind {
            DeclContentKind::BuiltinType(builtin) => Some(SpecializationArgument::CompileTime(
                builtin.checked_type().as_compile_time_term(),
            )),
            DeclContentKind::CoreScalarType(scalar) => Some(SpecializationArgument::CompileTime(
                scalar.checked_type().as_compile_time_term(),
            )),
            DeclContentKind::CoreStringType(string) => Some(SpecializationArgument::CompileTime(
                string.checked_type().as_compile_time_term(),
            )),
            DeclContentKind::Struct(structure) => self
                .types
                .struct_type_for_declaration(structure.struct_id(), declaration)
                .map(|type_| SpecializationArgument::CompileTime(type_.as_compile_time_term())),
            DeclContentKind::Enum(enumeration) => self
                .types
                .enum_type_for_declaration(enumeration.enum_id(), declaration)
                .map(|type_| SpecializationArgument::CompileTime(type_.as_compile_time_term())),
            DeclContentKind::TargetCarrier(carrier) => Some(SpecializationArgument::CompileTime(
                carrier.checked_type().as_compile_time_term(),
            )),
            DeclContentKind::Alias(_) => Some(SpecializationArgument::CompileTime(
                self.query_alias_value(Some(inference_root), declaration),
            )),
            DeclContentKind::GenericParameter(_) => {
                let parameter = environment
                    .generic_parameters
                    .iter()
                    .find(|parameter| parameter.declaration.content() == declaration.content())
                    .expect("a visible generic parameter should belong to the body environment");

                Some(SpecializationArgument::CompileTime(parameter.term()))
            }
            DeclContentKind::FunctionParameter(_) => {
                let parameter = environment
                    .function_parameters
                    .iter()
                    .find(|parameter| parameter.declaration.content() == declaration.content())
                    .expect("a visible function parameter should belong to the body environment");

                Some(SpecializationArgument::RuntimeOnly {
                    checked_type: parameter.checked_type(),
                })
            }
            DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::CompilerOperation(_)
            | DeclContentKind::ForeignByteRegionType(_)
            | DeclContentKind::ForeignByteRegionOperation(_)
            | DeclContentKind::Generic(_)
            | DeclContentKind::TargetPointerConstructor(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("`{name}` is not a compile-time value"),
                        Label::new(
                            identifier.span(),
                            "this declaration cannot be used as a generic argument",
                        ),
                    ),
                );

                None
            }
        }
    }

    fn pre_check_compile_time_infix_sequence(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        sequence: &InfixOperatorSequenceExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
        expected_type: Option<CheckedTypeTerm>,
    ) -> Option<SpecializationArgument> {
        if sequence.operators().len() != 1 {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "compile-time infix sequences with more than one operator are not implemented yet",
                    Label::new(
                        sequence.span(),
                        "this compile-time expression contains more than one operator application",
                    ),
                ),
            );

            return None;
        }

        // Association and overload resolution remain the language authority
        // in a compile-time context. A unique generic telescope may supply a
        // ground expected type for this complete argument; otherwise the
        // expression synthesizes independently. The distinction is essential:
        // `value<N: Int32>(3 + 1)` must retain authenticated compile-time
        // Int32 addition, while an overloaded generic call must not borrow one
        // candidate's context before candidate selection.
        let prechecked =
            self.precheck_infix_operator_sequence(inference_root, sequence, environment);
        let checked = match expected_type {
            Some(expected_type) => self.coerce_expression(
                inference_root,
                prechecked,
                expected_type,
                self.provider_visibility_context(environment.body_scope),
            ),
            None => self.synthesize_expression(inference_root, prechecked),
        };
        let Some(expression) = checked.known_expression() else {
            // Ordinary association or overload checking already owns the
            // useful source diagnostic. Error recovery must not fabricate a
            // compile-time operation or add a second diagnostic.
            return None;
        };

        self.reify_checked_compile_time_operand(expression, environment)
    }

    /// Reflects one already-checked expression into the supported compile-time subset.
    ///
    /// Ordinary overload checking has already materialized literals, selected
    /// conversions, and fixed every declaration identity. The compile-time
    /// term language may retain exact `Int32` literals and rigid generic
    /// parameters, and may recursively reify calls to the exact validated
    /// standard-add declaration. Runtime parameters, other calls, and any
    /// non-identity conversion retain only their checked type so the
    /// generic-argument boundary can diagnose that execution would be required.
    fn reify_checked_compile_time_operand(
        &mut self,
        expression: &HIRExpression,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<SpecializationArgument> {
        match expression {
            HIRExpression::Error(_) => None,
            HIRExpression::Coercion(coercion) => match coercion.witness() {
                TypeConvertibilityWitness::Identity(_) => {
                    self.reify_checked_compile_time_operand(coercion.operand(), environment)
                }
                TypeConvertibilityWitness::TrueSubtype(_)
                | TypeConvertibilityWitness::UserDefined(_) => {
                    Some(SpecializationArgument::RuntimeOnly {
                        checked_type: coercion.checked_type(),
                    })
                }
            },
            HIRExpression::IntegerLiteral(literal) => {
                assert!(
                    self.types
                        .is_builtin(literal.checked_type(), BuiltinType::Int32),
                    "the standard Int32 addition role contextualizes integer operands",
                );
                let value = i32::try_from(literal.value())
                    .expect("a checked Int32 literal has a signed 32-bit value");
                Some(SpecializationArgument::CompileTime(
                    CompileTimeTerm::Concrete(self.types.int32_value(value)),
                ))
            }
            HIRExpression::ParameterReference(reference) => {
                if let Some(parameter) = environment
                    .generic_parameters
                    .iter()
                    .find(|parameter| parameter.declaration() == reference.declaration())
                {
                    Some(SpecializationArgument::CompileTime(parameter.term()))
                } else {
                    Some(SpecializationArgument::RuntimeOnly {
                        checked_type: reference.checked_type(),
                    })
                }
            }
            HIRExpression::Call(call) => {
                let is_standard_addition = self.compiler_prelude_roles.is_some_and(|roles| {
                    call.callee() == roles.standard_int32_operators().addition().function()
                });
                if !is_standard_addition {
                    return Some(SpecializationArgument::RuntimeOnly {
                        checked_type: call.checked_type(),
                    });
                }
                let [left, right] = call.arguments() else {
                    unreachable!("the validated standard addition role has exactly two operands")
                };
                let (Some(left), Some(right)) = (left.as_value(), right.as_value()) else {
                    return Some(SpecializationArgument::RuntimeOnly {
                        checked_type: call.checked_type(),
                    });
                };
                let left = self.reify_checked_compile_time_operand(left, environment)?;
                let right = self.reify_checked_compile_time_operand(right, environment)?;

                // Ordinary selection deliberately precedes this category
                // check. Runtime operands participate in the wrapper's
                // ordinary contract but cannot cross the generic boundary.
                let (
                    SpecializationArgument::CompileTime(left),
                    SpecializationArgument::CompileTime(right),
                ) = (left, right)
                else {
                    return Some(SpecializationArgument::RuntimeOnly {
                        checked_type: call.checked_type(),
                    });
                };
                let term = self
                    .compile_time_terms
                    .intrinsic_application(CompileTimeIntrinsic::IntegerAdd, [left, right])
                    .expect("the source checker supplies the intrinsic's exact arity");

                Some(SpecializationArgument::CompileTime(term))
            }
            HIRExpression::Unit(_)
            | HIRExpression::BooleanLiteral(_)
            | HIRExpression::StringLiteral(_)
            | HIRExpression::StoredFieldProjection(_)
            | HIRExpression::TupleElementProjection(_)
            | HIRExpression::StructConstruction(_)
            | HIRExpression::EnumCaseConstruction(_)
            | HIRExpression::Tuple(_)
            | HIRExpression::Array(_)
            | HIRExpression::RepeatedArray(_)
            | HIRExpression::ArrayCount(_)
            | HIRExpression::ArrayIndex(_)
            | HIRExpression::StringCodeUnitCount(_)
            | HIRExpression::StringCodeUnit(_)
            | HIRExpression::Match(_)
            | HIRExpression::PlaceRead(_) => Some(SpecializationArgument::RuntimeOnly {
                checked_type: expression.checked_type(),
            }),
        }
    }

    fn diagnose_wrong_generic_argument_count(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        application: &GenericApplicationExpressionSyntax,
        generic_name: &str,
        expected: usize,
    ) {
        let actual = application.arguments().len();
        let expected_noun = if expected == 1 {
            "argument"
        } else {
            "arguments"
        };
        let actual_verb = if actual == 1 { "was" } else { "were" };
        let clause_span = Span::new(
            application.left_angle().span().source_id(),
            application.left_angle().span().start(),
            application.right_angle().span().end(),
        )
        .expect("one generic argument clause should form a valid source span");

        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!(
                    "generic `{generic_name}` expects {expected} {expected_noun}, but {actual} {actual_verb} provided"
                ),
                Label::new(clause_span, "generic application has the wrong number of arguments"),
            ),
        );
    }

    fn diagnose_generic_specialization_error(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        application: &GenericApplicationExpressionSyntax,
        generic_name: &str,
        signature: &GenericSignature,
        error: GenericSpecializationError,
    ) {
        let argument_index = match &error {
            GenericSpecializationError::RuntimeOnlyArgument { argument_index, .. }
            | GenericSpecializationError::ContextualIntegerTypeMismatch {
                argument_index, ..
            }
            | GenericSpecializationError::ContextualIntegerOutOfRange { argument_index, .. }
            | GenericSpecializationError::ContextualIntegerLayoutUnavailable {
                argument_index,
                ..
            }
            | GenericSpecializationError::ParameterTypeNormalization { argument_index, .. }
            | GenericSpecializationError::PoisonedParameterType { argument_index, .. }
            | GenericSpecializationError::ArgumentNormalization { argument_index, .. }
            | GenericSpecializationError::PoisonedArgument { argument_index, .. }
            | GenericSpecializationError::ArgumentTypeNormalization { argument_index, .. }
            | GenericSpecializationError::PoisonedArgumentType { argument_index, .. }
            | GenericSpecializationError::ArgumentTypeMismatch { argument_index, .. }
            | GenericSpecializationError::TypeRelationFailed { argument_index, .. }
            | GenericSpecializationError::NegativeCallableArrayCount { argument_index, .. }
            | GenericSpecializationError::CallableArrayElementIsNotDataType {
                argument_index,
                ..
            } => Some(*argument_index),
            GenericSpecializationError::ForeignDeclaration { .. }
            | GenericSpecializationError::NotGeneric { .. }
            | GenericSpecializationError::MissingGenericSignature { .. }
            | GenericSpecializationError::WrongArgumentCount { .. }
            | GenericSpecializationError::WrongEvidenceCount { .. }
            | GenericSpecializationError::InvalidRequirementProposition { .. }
            | GenericSpecializationError::RequirementNormalization { .. }
            | GenericSpecializationError::InvalidConformanceEvidence { .. }
            | GenericSpecializationError::MismatchedConformanceEvidence { .. }
            | GenericSpecializationError::EnvironmentNormalization { .. }
            | GenericSpecializationError::CallableTypeInstantiation { .. }
            | GenericSpecializationError::InvalidSpecializationEnvironment { .. } => None,
        };
        let argument = argument_index.and_then(|index| application.arguments().get(index));

        let diagnostic = match &error {
            GenericSpecializationError::RuntimeOnlyArgument { argument_index, .. } => {
                let argument = argument.expect("runtime-only errors identify an argument");
                let label = if let ExpressionSyntax::Identifier(identifier) =
                    argument.unparenthesized()
                {
                    format!(
                        "runtime parameter `{}` cannot be used as a generic argument",
                        identifier.name().text()
                    )
                } else {
                    "this expression requires runtime evaluation".to_owned()
                };

                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "generic argument {} to `{generic_name}` is not available at compile time",
                        argument_index + 1
                    ),
                    Label::new(argument.span(), label),
                )
            }
            GenericSpecializationError::ArgumentNormalization {
                argument_index,
                source: CompileTimeNormalizationError::IntegerOverflow { .. },
                ..
            } => Diagnostic::new(
                Severity::Error,
                format!(
                    "compile-time evaluation of generic argument {} to `{generic_name}` overflowed `Int32`",
                    argument_index + 1
                ),
                Label::new(
                    argument
                        .expect("overflow errors identify an argument")
                        .span(),
                    "this addition is outside the range of `Int32`",
                ),
            ),
            GenericSpecializationError::ContextualIntegerTypeMismatch {
                argument_index,
                ..
            } => {
                let parameter = signature.parameters()[*argument_index];
                let expected =
                    format_diagnostic_display(&self.types.display(parameter.declared_type()));
                if parameter.declared_type() == self.types.type_classifier() {
                    Diagnostic::new(
                        Severity::Error,
                        "expected a type, found an integer literal",
                        Label::new(
                            argument
                                .expect("contextual integer mismatches identify an argument")
                                .span(),
                            "this concrete value does not denote a type",
                        ),
                    )
                } else {
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "integer generic argument {} to `{generic_name}` cannot satisfy `{expected}`",
                            argument_index + 1,
                        ),
                        Label::new(
                            argument
                                .expect("contextual integer mismatches identify an argument")
                                .span(),
                            "integer arguments require an `Int` or `Int32` parameter",
                        ),
                    )
                }
            }
            GenericSpecializationError::ContextualIntegerOutOfRange {
                argument_index,
                expected_type,
                ..
            } => {
                let expected = if *expected_type == self.types.int().type_id() {
                    "Int"
                } else {
                    debug_assert_eq!(*expected_type, self.types.int32().type_id());
                    "Int32"
                };
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "integer generic argument {} to `{generic_name}` is outside the `{expected}` range",
                        argument_index + 1,
                    ),
                    Label::new(
                        argument
                            .expect("out-of-range integers identify an argument")
                            .span(),
                        format!("this integer cannot be represented as `{expected}`"),
                    ),
                )
            }
            GenericSpecializationError::ContextualIntegerLayoutUnavailable {
                argument_index, ..
            } => Diagnostic::new(
                Severity::Error,
                "the selected target has no audited Lace `Int` layout",
                Label::new(
                    argument
                        .expect("unavailable integer layouts identify an argument")
                        .span(),
                    format!(
                        "integer generic argument {} to `{generic_name}` requires target language-layout evidence",
                        argument_index + 1,
                    ),
                ),
            ),
            GenericSpecializationError::ArgumentTypeMismatch {
                argument_index,
                actual,
                ..
            } => {
                let parameter = signature.parameters()[*argument_index];
                let parameter_binding = self
                    .declarations
                    .binding(parameter.binding())
                    .expect("a checked generic parameter should retain its binding");
                let parameter_name = parameter_binding
                    .name()
                    .text()
                    .unwrap_or("<anonymous parameter>");
                let expected =
                    format_diagnostic_display(&self.types.display(parameter.declared_type()));
                let actual = self.display_normalized_type(actual);

                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "generic argument {} to `{generic_name}` has type `{actual}`, but `{parameter_name}` expects `{expected}`",
                        argument_index + 1
                    ),
                    Label::new(
                        argument
                            .expect("type mismatch errors identify an argument")
                            .span(),
                        format!("this argument does not satisfy `{parameter_name}: {expected}`"),
                    ),
                )
            }
            GenericSpecializationError::NegativeCallableArrayCount {
                argument_index,
                ..
            } => Diagnostic::new(
                Severity::Error,
                "fixed-array element count must be non-negative",
                Label::new(
                    argument
                        .expect("negative array counts identify a generic argument")
                        .span(),
                    format!(
                        "generic argument {} makes an array count negative",
                        argument_index + 1,
                    ),
                ),
            ),
            GenericSpecializationError::CallableArrayElementIsNotDataType {
                argument_index,
                ..
            } => Diagnostic::new(
                Severity::Error,
                "fixed-array element must be a data type",
                Label::new(
                    argument
                        .expect("invalid array elements identify a generic argument")
                        .span(),
                    format!(
                        "generic argument {} is not valid array element data",
                        argument_index + 1,
                    ),
                ),
            ),
            _ => Diagnostic::new(
                Severity::Error,
                format!("could not specialize generic `{generic_name}`"),
                Label::new(application.span(), error.to_string()),
            ),
        };

        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn display_normalized_type(&self, normal: &CompileTimeNormalForm) -> String {
        let CompileTimeNormalForm::Concrete(value) = normal else {
            return "<symbolic>".to_owned();
        };
        let Some(type_id) = value.as_type_value() else {
            return "<non-type>".to_owned();
        };
        let checked = CheckedTypeTerm::new(CompileTimeTerm::Concrete(*value), type_id);

        format_diagnostic_display(&self.types.display(checked))
    }

    /// Resolves the unique declaration and signature needed to check a direct call.
    ///
    /// This operation reads only the declaration inventory and the memoized
    /// signature fact.  In particular, it never checks the target body, so
    /// forward and mutually recursive calls do not create recursive checking.
    fn resolve_direct_function_callee(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        callee_syntax: &IdentifierExpressionSyntax,
        starting_scope: ScopeID,
    ) -> Option<(DeclRef, CallableSignature)> {
        let callee_name = callee_syntax.name().text();
        let lookup = self.declarations.lookup(starting_scope, callee_name);
        let callee = match lookup {
            NameLookup::NotFound => {
                self.diagnose_unknown_name(inference_root, callee_syntax);

                return None;
            }
            NameLookup::Overloaded(_) => {
                unreachable!("overloaded calls are deferred before unique-callee resolution")
            }
            NameLookup::Unique(candidate) => candidate.declaration(),
        };
        let content = self
            .declarations
            .content(callee.content())
            .expect("lookup candidates should refer to indexed declaration content");

        match content.kind() {
            DeclContentKind::Function(_)
            | DeclContentKind::ForeignFunction(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CompilerOperation(_) => {}
            DeclContentKind::Alias(_)
            | DeclContentKind::Generic(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_)
            | DeclContentKind::BuiltinType(_)
            | DeclContentKind::CoreScalarType(_)
            | DeclContentKind::CoreStringType(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::Struct(_)
            | DeclContentKind::Enum(_)
            | DeclContentKind::TargetCarrier(_)
            | DeclContentKind::TargetPointerConstructor(_)
            | DeclContentKind::ForeignByteRegionType(_)
            | DeclContentKind::ForeignByteRegionOperation(_) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!("`{callee_name}` is not a directly callable function"),
                        Label::new(callee_syntax.span(), "unsupported callee declaration"),
                    ),
                );

                return None;
            }
        }

        let signature = self.query_callable_signature(Some(inference_root), callee);

        if signature.contains_error() {
            return None;
        }

        Some((callee, signature))
    }

    fn diagnose_wrong_argument_count(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &CallExpressionSyntax,
        callee: DeclRef,
        callee_name: &str,
        expected_count: usize,
    ) {
        let provided_count = expression.arguments().len();
        let expected_noun = if expected_count == 1 {
            "argument"
        } else {
            "arguments"
        };
        let provided_verb = if provided_count == 1 { "was" } else { "were" };
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!(
                "function `{callee_name}` expects {expected_count} {expected_noun}, but \
                 {provided_count} {provided_verb} provided"
            ),
            Label::new(expression.span(), "call has the wrong number of arguments"),
        );
        let binding = self
            .declarations
            .binding_for_reference(callee)
            .expect("declaration content should refer back to an indexed binding");

        if let Some(name_span) = binding.name().written_span() {
            diagnostic =
                diagnostic.with_secondary_label(Label::new(name_span, "function declared here"));
        }

        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn diagnose_unknown_name(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &IdentifierExpressionSyntax,
    ) {
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                format!("unknown name `{}`", expression.name().text()),
                Label::new(expression.span(), "name is not bound in this scope"),
            ),
        );
    }

    /// Diagnoses a genuinely unresolved body identifier with local lookahead.
    ///
    /// Callers invoke this only after active-local and ordinary declaration
    /// lookup have both failed.  The future plan refines that absence into a
    /// use-before-introduction diagnostic without making the later local
    /// visible or overriding any declaration meaning found at the use site.
    fn diagnose_unresolved_body_name(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &IdentifierExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) {
        let name = expression.name().text();
        if let Some(future) = environment.find_future_local(name) {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!("use of local binding `{name}` before its introduction"),
                    Label::new(
                        expression.span(),
                        "this use occurs before the local enters scope",
                    ),
                )
                .with_secondary_label(Label::new(
                    future.name_span(),
                    "the local is introduced here",
                )),
            );
        } else {
            self.diagnose_unknown_name(inference_root, expression);
        }
    }
}

struct HIRTreeDumper<'program> {
    types: &'program TypeStore,
    declarations: &'program DeclarationIndex,
    enums: &'program EnumStore,
    structs: &'program StructStore,
    output: String,
    indent: usize,
}

impl<'program> HIRTreeDumper<'program> {
    fn new(
        types: &'program TypeStore,
        declarations: &'program DeclarationIndex,
        enums: &'program EnumStore,
        structs: &'program StructStore,
    ) -> Self {
        Self {
            types,
            declarations,
            enums,
            structs,
            output: String::new(),
            indent: 0,
        }
    }

    fn finish(self) -> String {
        self.output
    }

    fn dump_module(&mut self, module: &HIRModule) {
        self.line("module");
        self.indented(|dumper| {
            for operation in module.compiler_operations() {
                dumper.dump_compiler_operation(operation);
            }
            for foreign in module.foreign_functions() {
                dumper.dump_source_part_annotation(foreign.declaration());
                dumper.dump_foreign_function(foreign);
            }
            for declaration in module.declarations() {
                let reference = match declaration {
                    HIRDeclaration::Function(function) => function.declaration(),
                    HIRDeclaration::Generic(generic) => generic.declaration(),
                };
                dumper.dump_source_part_annotation(reference);
                dumper.dump_declaration(declaration);
            }
        });
    }

    /// Emits physical part provenance once before a top-level HIR declaration.
    ///
    /// Foreign functions and ordinary declarations live in separate HIR
    /// inventories, but publication provenance is a property of their shared
    /// semantic declaration identity. Centralizing this prefix prevents one
    /// inventory from silently losing the private-source marker.
    fn dump_source_part_annotation(&mut self, declaration: DeclRef) {
        let binding = self
            .declarations
            .content(declaration.content())
            .expect("HIR declarations retain indexed semantic content")
            .binding();
        if self.declarations.environment_source_part_role(binding)
            == Some(EnvironmentModuleSourcePartRole::PrivateImplementation)
        {
            self.line("private implementation source");
        }
    }

    fn dump_compiler_operation(&mut self, operation: &HIRCompilerOperationDeclaration) {
        let parameters = operation
            .signature()
            .parameters()
            .iter()
            .map(|parameter| {
                let label = parameter.external_label().unwrap_or("_");
                format!(
                    "{label}: {}",
                    format_diagnostic_display(&self.types.display(parameter.checked_type()))
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        let result =
            format_diagnostic_display(&self.types.display(operation.signature().return_type()));
        let scalar_outcome = match (
            operation.operation().operation(),
            operation.scalar_outcome(),
        ) {
            (CompilerOperation::ScalarBoundary(_), None) => " [outcome: total]".to_owned(),
            (CompilerOperation::ScalarBoundary(_), Some(outcome)) => {
                format!(
                    " [outcome: checked(Result enum<{}> Success case<{}>.payload<{}> \
                     Failure case<{}>.payload<{}>; IntegerConversionError enum<{}> \
                     BelowMinimum case<{}> AboveMaximum case<{}>)]",
                    outcome.result_enum().index(),
                    outcome.success_case().ordinal(),
                    outcome.success_payload().ordinal(),
                    outcome.failure_case().ordinal(),
                    outcome.failure_payload().ordinal(),
                    outcome.integer_conversion_error_enum().index(),
                    outcome.below_minimum_case().ordinal(),
                    outcome.above_maximum_case().ordinal(),
                )
            }
            (CompilerOperation::Target(_), None) => String::new(),
            (CompilerOperation::Target(_), Some(_)) => {
                unreachable!("target-family operations carry no scalar outcome evidence")
            }
            (CompilerOperation::String(_), None) => String::new(),
            (CompilerOperation::String(_), Some(_)) => {
                unreachable!("String operations carry no scalar outcome evidence")
            }
        };
        self.line(format_args!(
            "compiler operation {}({parameters}) -> {result}{scalar_outcome}",
            operation.operation().qualified_name(),
        ));
    }

    fn dump_foreign_function(&mut self, foreign: &HIRForeignFunction) {
        let name = self
            .declarations
            .binding_for_reference(foreign.declaration())
            .and_then(|binding| binding.name().text())
            .expect("foreign HIR declarations retain a written lookup name");
        let symbol = foreign.linkage().symbol();
        let parameters = foreign
            .parameters()
            .iter()
            .zip(foreign.signature().parameters())
            .map(|(source, logical)| {
                let source_names = source.external_label().map_or_else(
                    || source.internal_name().to_owned(),
                    |label| format!("{label} {}", source.internal_name()),
                );
                format!(
                    "{source_names}: {}",
                    format_diagnostic_display(&self.types.display(logical.checked_type()))
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        let result =
            format_diagnostic_display(&self.types.display(foreign.signature().return_type()));
        let introducer = if foreign
            .signature()
            .effects()
            .requires_unsafe_authorization()
        {
            "unsafe foreign function"
        } else {
            "foreign function"
        };
        self.line(format_args!(
            "{introducer} {name} [{} symbol: \"{symbol}\"]({parameters}) -> {result}",
            foreign.linkage().calling_convention().name(),
        ));
    }

    fn dump_declaration(&mut self, declaration: &HIRDeclaration) {
        match declaration {
            HIRDeclaration::Function(function) => self.dump_function(function),
            HIRDeclaration::Generic(generic) => self.dump_generic_declaration(generic),
        }
    }

    fn dump_generic_declaration(&mut self, generic: &HIRGenericDeclaration) {
        let parameters = generic
            .parameters()
            .iter()
            .map(|parameter| {
                let name = parameter.written_name().map_or_else(
                    || {
                        format!(
                            "<some#{}>",
                            parameter
                                .opaque_parameter_ordinal()
                                .expect("an unnamed HIR binder is an opaque parameter")
                        )
                    },
                    str::to_owned,
                );
                format!(
                    "{}: {}",
                    name,
                    format_diagnostic_display(&self.types.display(parameter.declared_type()))
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        self.line(format_args!("generic {}<{parameters}>", generic.name()));
        self.indented(|dumper| {
            for requirement in generic.requirements() {
                dumper.line(format_args!(
                    "requirement #{}: proposition #{}",
                    requirement.reference().ordinal(),
                    requirement.proposition().index(),
                ));
            }
            dumper.dump_declaration(generic.inner_declaration());
        });
    }

    fn dump_function(&mut self, function: &HIRFunction) {
        let introducer = if function.effects().requires_unsafe_authorization() {
            "unsafe function"
        } else {
            "function"
        };
        if function.parameters().is_empty() {
            self.line(format_args!(
                "{introducer} {} -> {}",
                function.name(),
                format_diagnostic_display(&self.types.display(function.return_type()))
            ));
        } else {
            let parameters = function
                .parameters()
                .iter()
                .map(|parameter| {
                    let source_names = parameter.external_label().map_or_else(
                        || parameter.internal_name().to_owned(),
                        |label| format!("{} {}", label.spelling(), parameter.internal_name()),
                    );
                    let mode = match parameter.passing_mode() {
                        ParameterPassingMode::Value => "",
                        ParameterPassingMode::Inout => "inout ",
                    };
                    format!(
                        "{}: {mode}{}",
                        source_names,
                        format_diagnostic_display(&self.types.display(parameter.checked_type()))
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");

            self.line(format_args!(
                "{introducer} {}({parameters}) -> {}",
                function.name(),
                format_diagnostic_display(&self.types.display(function.return_type()))
            ));
        }
        self.indented(|dumper| {
            dumper.dump_block(function.body());
            if let HIRFunctionCompletion::ImplicitUnitReturn(completion) = function.completion() {
                dumper.line("implicit function completion");
                dumper.indented(|dumper| dumper.dump_expression(completion.expression()));
            }
        });
    }

    fn dump_block(&mut self, block: &HIRBlock) {
        self.line("block");
        self.indented(|dumper| {
            for statement in block.statements() {
                dumper.dump_statement(statement);
            }
        });
    }

    fn dump_statement(&mut self, statement: &HIRStatement) {
        match statement {
            HIRStatement::Expression(statement) => self.dump_expression_statement(statement),
            HIRStatement::Binding(statement) => self.dump_binding_statement(statement),
            HIRStatement::Assignment(statement) => self.dump_assignment_statement(statement),
            HIRStatement::Conditional(statement) => self.dump_conditional_statement(statement),
            HIRStatement::Match(statement) => self.dump_match_statement(statement),
            HIRStatement::While(statement) => self.dump_while_statement(statement),
            HIRStatement::Return(statement) => self.dump_return_statement(statement),
            HIRStatement::ScrapReference(statement) => self.dump_scrap_reference(statement),
        }
    }

    fn dump_conditional_statement(&mut self, statement: &HIRConditionalStatement) {
        self.line("conditional statement");
        self.indented(|dumper| {
            for arm in statement.arms() {
                dumper.line("conditional arm");
                dumper.indented(|dumper| {
                    dumper.line("condition");
                    dumper.indented(|dumper| dumper.dump_expression(arm.condition()));
                    dumper.line("body");
                    dumper.indented(|dumper| dumper.dump_block(arm.body()));
                });
            }
            if let Some(else_block) = statement.else_block() {
                dumper.line("else body");
                dumper.indented(|dumper| dumper.dump_block(else_block));
            }
        });
    }

    fn dump_while_statement(&mut self, statement: &HIRWhileStatement) {
        self.line(format_args!(
            "while statement target#{}",
            statement.target().ordinal()
        ));
        self.indented(|dumper| {
            dumper.line("condition");
            dumper.indented(|dumper| dumper.dump_expression(statement.condition()));
            dumper.line("body");
            dumper.indented(|dumper| dumper.dump_block(statement.body()));
        });
    }

    fn dump_match_statement(&mut self, statement: &HIRMatchStatement) {
        let owner = self
            .enums
            .definition(statement.decision().enum_id())
            .expect("checked match HIR retains one local enum owner");
        self.line(format_args!("match statement {}", owner.name()));
        self.indented(|dumper| {
            dumper.line("scrutinee");
            dumper.indented(|dumper| dumper.dump_expression(statement.scrutinee()));
            dumper.dump_match_decision(statement.decision());
            for arm in statement.arms() {
                dumper.line(format_args!("arm {}", arm.index().index()));
                dumper.indented(|dumper| {
                    dumper.dump_match_pattern(arm.pattern());
                    dumper.dump_block(arm.body());
                });
            }
        });
    }

    fn dump_expression_statement(&mut self, statement: &HIRExpressionStatement) {
        self.line("expression statement");
        self.indented(|dumper| dumper.dump_expression(statement.expression()));
    }

    fn dump_binding_statement(&mut self, statement: &HIRBindingStatement) {
        self.dump_binding_pattern(statement.pattern());
        self.indented(|dumper| {
            if matches!(statement.pattern(), HIRBindingPattern::Tuple(_)) {
                dumper.line("initializer");
                dumper.indented(|dumper| dumper.dump_expression(statement.initializer()));
            } else {
                dumper.dump_expression(statement.initializer());
            }
        });
    }

    /// Presents one checked binding receiver without flattening tuple structure.
    fn dump_binding_pattern(&mut self, pattern: &HIRBindingPattern) {
        match pattern {
            HIRBindingPattern::Named(binding) => self.line(format_args!(
                "{} {} local#{} : {}",
                binding.mutability().introducer_spelling(),
                binding.name(),
                binding.id().ordinal(),
                format_diagnostic_display(&self.types.display(binding.stored_type())),
            )),
            HIRBindingPattern::Wildcard { .. } => self.line("binding _"),
            HIRBindingPattern::Tuple(tuple) => {
                self.line(format_args!(
                    "binding tuple : {}",
                    format_diagnostic_display(&self.types.display(tuple.checked_type())),
                ));
                self.indented(|dumper| {
                    for element in tuple.elements() {
                        dumper.dump_binding_pattern(element);
                    }
                });
            }
        }
    }

    fn dump_assignment_statement(&mut self, statement: &HIRAssignmentStatement) {
        let destination = statement.destination();
        self.line(format_args!(
            "assign {} : {}",
            self.format_place(destination),
            format_diagnostic_display(&self.types.display(destination.stored_type())),
        ));
        self.indented(|dumper| {
            dumper.dump_place_preparation(destination);
            dumper.dump_expression(statement.value());
        });
    }

    fn dump_return_statement(&mut self, statement: &HIRReturnStatement) {
        self.line("return");
        self.indented(|dumper| dumper.dump_expression(statement.expression()));
    }

    fn dump_scrap_reference(&mut self, statement: &HIRStatementScrapReference) {
        self.line(format_args!("statement scrap `{}`", statement.raw_name()));
        self.indented(|dumper| {
            for body in statement.definition_bodies() {
                dumper.line("definition body");
                dumper.indented(|dumper| dumper.dump_block(body));
            }
        });
    }

    fn dump_expression(&mut self, expression: &HIRExpression) {
        match expression {
            HIRExpression::Error(expression) => self.line(format_args!(
                "error : {}",
                format_diagnostic_display(&self.types.display(expression.checked_type()))
            )),
            HIRExpression::Coercion(expression) => self.dump_coercion_expression(expression),
            HIRExpression::Unit(expression) => self.line(format_args!(
                "unit : {}",
                format_diagnostic_display(&self.types.display(expression.checked_type()))
            )),
            HIRExpression::BooleanLiteral(expression) => self.line(format_args!(
                "boolean {} : {}",
                expression.value(),
                format_diagnostic_display(&self.types.display(expression.checked_type()))
            )),
            HIRExpression::IntegerLiteral(expression) => self.line(format_args!(
                "integer {} : {}",
                expression.text(),
                format_diagnostic_display(&self.types.display(expression.checked_type()))
            )),
            HIRExpression::StringLiteral(expression) => self.line(format_args!(
                "string {:?} utf8-count {} : {}",
                expression.utf8_code_units(),
                expression.utf8_code_unit_count(),
                format_diagnostic_display(&self.types.display(expression.checked_type()))
            )),
            HIRExpression::ParameterReference(expression) => self.line(format_args!(
                "parameter {} : {}",
                expression.name(),
                format_diagnostic_display(&self.types.display(expression.checked_type()))
            )),
            HIRExpression::PlaceRead(expression) => {
                self.line(format_args!(
                    "read {} : {}",
                    self.format_place(expression.place()),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| dumper.dump_place_preparation(expression.place()));
            }
            HIRExpression::StoredFieldProjection(expression) => {
                let field = self
                    .structs
                    .field(expression.field())
                    .expect("checked value projections retain local nominal fields");
                let owner = self
                    .structs
                    .definition(expression.field().owner())
                    .expect("checked projection fields retain their nominal owner");
                self.line(format_args!(
                    "project {}.{} : {}",
                    owner.name(),
                    field.name(),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| dumper.dump_expression(expression.base()));
            }
            HIRExpression::TupleElementProjection(expression) => {
                self.line(format_args!(
                    "project tuple element {} : {}",
                    expression.ordinal(),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| dumper.dump_expression(expression.base()));
            }
            HIRExpression::Call(expression) => {
                let callee = self.format_call_callee(expression);
                let evidence = self.format_call_evidence(expression.evidence_arguments());
                let introducer = match expression.authorization() {
                    HIRCallAuthorization::Unmarked => "call",
                    HIRCallAuthorization::ExplicitUnsafe { .. } => "unsafe call",
                };
                self.line(format_args!(
                    "{introducer} {callee}{evidence} : {}",
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| {
                    for argument in expression.arguments() {
                        match argument {
                            HIRCallArgument::Value(argument) => dumper.dump_expression(argument),
                            HIRCallArgument::Inout(argument) => {
                                dumper.line(format_args!(
                                    "inout {} pairwise {:?}",
                                    dumper.format_place(argument.place()),
                                    argument.disjointness(),
                                ));
                                dumper.indented(|dumper| {
                                    dumper.dump_place_preparation(argument.place())
                                });
                            }
                            HIRCallArgument::ForeignByteRegion(argument) => {
                                dumper.line(format_args!(
                                    "foreign byte region {:?} : {}",
                                    argument.bounds_evidence(),
                                    format_diagnostic_display(
                                        &dumper.types.display(argument.checked_type())
                                    ),
                                ));
                                dumper.indented(|dumper| {
                                    match argument.source() {
                                        HIRForeignByteRegionSource::ReadOnlyArray(source) => {
                                            dumper.line("read-only Array source");
                                            dumper
                                                .indented(|dumper| dumper.dump_expression(source));
                                        }
                                        HIRForeignByteRegionSource::ReadOnlyString(source) => {
                                            dumper.line("read-only String source");
                                            dumper
                                                .indented(|dumper| dumper.dump_expression(source));
                                        }
                                        HIRForeignByteRegionSource::MutableArray(source) => {
                                            dumper.line(format_args!(
                                                "mutable {}",
                                                dumper.format_place(source.place()),
                                            ));
                                            dumper.indented(|dumper| {
                                                dumper.dump_place_preparation(source.place())
                                            });
                                        }
                                    }
                                    dumper.line("start");
                                    dumper.indented(|dumper| {
                                        dumper.dump_expression(argument.start())
                                    });
                                    dumper.line("count");
                                    dumper.indented(|dumper| {
                                        dumper.dump_expression(argument.count())
                                    });
                                });
                            }
                        }
                    }
                });
            }
            HIRExpression::StructConstruction(expression) => {
                self.line(format_args!(
                    "construct {} : {}",
                    expression.callee_spelling(),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| {
                    for initializer in expression.initializers() {
                        let field = dumper
                            .structs
                            .field(initializer.field())
                            .expect("checked construction initializers retain local fields");
                        dumper.line(format_args!("field {}", field.name()));
                        dumper.indented(|dumper| dumper.dump_expression(initializer.value()));
                    }
                });
            }
            HIRExpression::EnumCaseConstruction(expression) => {
                let case = self
                    .enums
                    .case(expression.case())
                    .expect("checked enum construction retains one local case");
                let owner = self
                    .enums
                    .definition(expression.case().owner())
                    .expect("checked enum construction retains one local owner");
                self.line(format_args!(
                    "construct case {}.{} : {}",
                    owner.name(),
                    case.name(),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| {
                    for initializer in expression.initializers() {
                        dumper.line(format_args!("payload {}", initializer.slot().ordinal()));
                        dumper.indented(|dumper| dumper.dump_expression(initializer.value()));
                    }
                });
            }
            HIRExpression::Tuple(expression) => {
                self.line(format_args!(
                    "tuple : {}",
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| {
                    for element in expression.elements() {
                        dumper.dump_expression(element);
                    }
                });
            }
            HIRExpression::Array(expression) => {
                self.line(format_args!(
                    "array : {}",
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| {
                    for element in expression.elements() {
                        dumper.dump_expression(element);
                    }
                });
            }
            HIRExpression::RepeatedArray(expression) => {
                self.line(format_args!(
                    "repeat array {} : {}",
                    self.format_compile_time_normal_form(expression.count()),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| dumper.dump_expression(expression.element()));
            }
            HIRExpression::ArrayCount(expression) => {
                self.line(format_args!(
                    "array count {} : {}",
                    self.format_compile_time_normal_form(expression.count()),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| match expression.base() {
                    HIRArrayCountBase::Value(base) => dumper.dump_expression(base),
                    HIRArrayCountBase::Place(place) => {
                        dumper.line(format_args!("designate {}", dumper.format_place(place)));
                        dumper.indented(|dumper| dumper.dump_place_preparation(place));
                    }
                });
            }
            HIRExpression::ArrayIndex(expression) => {
                self.line(format_args!(
                    "array index count {} known {:?} bounds {:?} : {}",
                    self.format_compile_time_normal_form(expression.count()),
                    expression.normalized_known_index(),
                    expression.bounds_evidence(),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| {
                    dumper.dump_expression(expression.base());
                    dumper.dump_expression(expression.index());
                });
            }
            HIRExpression::StringCodeUnitCount(expression) => {
                self.line(format_args!(
                    "string utf8 code-unit count : {}",
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| dumper.dump_expression(expression.operand()));
            }
            HIRExpression::StringCodeUnit(expression) => {
                self.line(format_args!(
                    "string utf8 code unit bounds {:?} : {}",
                    expression.bounds_evidence(),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| {
                    dumper.dump_expression(expression.operand());
                    dumper.dump_expression(expression.index());
                });
            }
            HIRExpression::Match(expression) => {
                let owner = self
                    .enums
                    .definition(expression.decision().enum_id())
                    .expect("checked match HIR retains one local enum owner");
                self.line(format_args!(
                    "match expression {} : {}",
                    owner.name(),
                    format_diagnostic_display(&self.types.display(expression.checked_type()))
                ));
                self.indented(|dumper| {
                    dumper.line("scrutinee");
                    dumper.indented(|dumper| dumper.dump_expression(expression.scrutinee()));
                    dumper.dump_match_decision(expression.decision());
                    for arm in expression.arms() {
                        dumper.line(format_args!("arm {}", arm.index().index()));
                        dumper.indented(|dumper| {
                            dumper.dump_match_pattern(arm.pattern());
                            dumper.dump_expression(arm.expression());
                        });
                    }
                });
            }
        }
    }

    fn dump_match_decision(&mut self, decision: &HIRMatchDecisionPlan) {
        self.line("decision");
        self.indented(|dumper| {
            if decision.exact_decisions().is_empty() && decision.fallback_arm().is_none() {
                dumper.line("uninhabited");
                return;
            }
            for exact in decision.exact_decisions() {
                let case = dumper
                    .enums
                    .case(exact.case())
                    .expect("a visible exact match decision retains one local case");
                dumper.line(format_args!(
                    ".{} -> arm#{}",
                    case.name(),
                    exact.arm().index()
                ));
            }
            if let Some(fallback) = decision.fallback_arm() {
                dumper.line(format_args!("otherwise -> arm#{}", fallback.index()));
            }
        });
    }

    fn dump_match_pattern(&mut self, pattern: &HIRMatchPattern) {
        match pattern {
            HIRMatchPattern::EnumCase { case, payload, .. } => {
                let owner = self
                    .enums
                    .definition(case.owner())
                    .expect("a checked match pattern retains one local enum owner");
                let case = self
                    .enums
                    .case(*case)
                    .expect("a checked match pattern retains one local enum case");
                self.line(format_args!("pattern {}.{}", owner.name(), case.name()));
                self.indented(|dumper| {
                    for payload_pattern in payload.iter() {
                        match payload_pattern {
                            HIREnumCasePayloadPattern::Binding(binding) => {
                                let local = binding.binding();
                                dumper.line(format_args!(
                                    "payload {} -> local#{} {} : {}",
                                    binding.slot().ordinal(),
                                    local.id().ordinal(),
                                    local.name(),
                                    format_diagnostic_display(
                                        &dumper.types.display(local.stored_type())
                                    ),
                                ));
                            }
                            HIREnumCasePayloadPattern::Wildcard { slot, .. } => {
                                dumper.line(format_args!("payload {} -> _", slot.ordinal()));
                            }
                        }
                    }
                });
            }
            HIRMatchPattern::Wildcard { .. } => self.line("pattern _"),
        }
    }

    /// Exposes every effectful Array-index preparation retained by one place.
    fn dump_place_preparation(&mut self, place: &HIRPlace) {
        for (projection_ordinal, selection) in
            place
                .projections()
                .iter()
                .enumerate()
                .filter_map(|(ordinal, projection)| {
                    projection
                        .as_array_element()
                        .map(|selection| (ordinal, selection))
                })
        {
            self.line(format_args!(
                "prepare array projection {projection_ordinal} count {} known {:?} bounds {:?}",
                self.format_compile_time_normal_form(selection.count()),
                selection.normalized_known_index(),
                selection.bounds_evidence(),
            ));
            self.indented(|dumper| dumper.dump_expression(selection.index()));
        }
    }

    /// Formats one local- or parameter-rooted place without discarding edges.
    fn format_place(&self, place: &HIRPlace) -> String {
        let mut rendered = match place.root_identity() {
            HIRPlaceRootIdentity::Local(binding) => format!("local#{}", binding.ordinal()),
            HIRPlaceRootIdentity::InoutParameter(declaration) => {
                format!("inout-parameter#{}", declaration.content().index())
            }
        };
        if let HIRPlace::Projected(place) = place {
            for projection in place.projections() {
                match projection {
                    HIRPlaceProjection::StoredField(projection) => {
                        let field = self
                            .structs
                            .field(projection.field())
                            .expect("checked place projections retain local nominal fields");
                        rendered.push('.');
                        rendered.push_str(field.name());
                    }
                    HIRPlaceProjection::TupleElement(projection) => {
                        rendered.push('.');
                        rendered.push_str(&projection.ordinal().to_string());
                    }
                    HIRPlaceProjection::ArrayElement(selection) => {
                        rendered.push('[');
                        if let Some(index) = selection.normalized_known_index() {
                            rendered.push_str(&self.format_compile_time_normal_form(index));
                        } else {
                            rendered.push_str("dynamic");
                        }
                        rendered.push(']');
                    }
                }
            }
        }
        rendered
    }

    fn dump_coercion_expression(&mut self, expression: &HIRCoercionExpression) {
        match expression.witness() {
            TypeConvertibilityWitness::Identity(identity) => self.line(format_args!(
                "coercion identity : {}",
                format_diagnostic_display(&self.types.display(identity.type_term()))
            )),
            TypeConvertibilityWitness::TrueSubtype(witness) => self.line(format_args!(
                "coercion true-subtype : {} -> {}",
                format_diagnostic_display(&self.types.display(witness.subtype())),
                format_diagnostic_display(&self.types.display(witness.supertype()))
            )),
            TypeConvertibilityWitness::UserDefined(witness) => self.line(format_args!(
                "coercion user-defined : {} -> {} via {:?}",
                format_diagnostic_display(&self.types.display(witness.source_type())),
                format_diagnostic_display(&self.types.display(witness.destination_type())),
                witness.requirement_implementation().implementation(),
            )),
        }
        self.indented(|dumper| dumper.dump_expression(expression.operand()));
    }

    /// Formats the canonical arguments carried by a specialized callee.
    ///
    /// HIR preserves source spelling for diagnostics, but debug output should
    /// expose semantic identity. Definitionally equal source arguments thus
    /// render identically after specialization interning.
    fn format_call_callee(&self, expression: &HIRCallExpression) -> String {
        let Some(environment) = self
            .declarations
            .substitution_environment(expression.callee().substitutions())
        else {
            return expression.callee_name().to_owned();
        };
        let Some(generic) = environment.generic() else {
            return expression.callee_name().to_owned();
        };
        let Some(content) = self.declarations.content(generic.content()) else {
            return expression.callee_name().to_owned();
        };
        let DeclContentKind::Generic(generic_kind) = content.kind() else {
            return expression.callee_name().to_owned();
        };
        if generic_kind.inner_content() != expression.callee().content() {
            return expression.callee_name().to_owned();
        }
        let arguments = environment
            .arguments()
            .iter()
            .map(|argument| self.format_compile_time_normal_form(argument))
            .collect::<Vec<_>>()
            .join(", ");

        format!("{}<{arguments}>", expression.callee_name())
    }

    /// Formats the implicit proof arguments carried beside a checked call.
    ///
    /// Evidence is not source syntax, but it contributes to specialization
    /// identity and affects later lowering. The dump therefore names each
    /// proof by its stable semantic identity instead of making a constrained
    /// call appear indistinguishable from an evidence-free one.
    fn format_call_evidence(&self, evidence: &[ConformanceEvidence]) -> String {
        if evidence.is_empty() {
            return String::new();
        }

        let evidence = evidence
            .iter()
            .map(|evidence| match evidence {
                ConformanceEvidence::Abstract(requirement) => format!(
                    "abstract generic-content#{}.requirement#{}",
                    requirement.generic().content().index(),
                    requirement.ordinal(),
                ),
                ConformanceEvidence::Concrete(witness) => {
                    format!("concrete witness#{}", witness.index())
                }
            })
            .collect::<Vec<_>>()
            .join(", ");

        format!(" [evidence: {evidence}]")
    }

    fn format_compile_time_normal_form(&self, normal: &CompileTimeNormalForm) -> String {
        match normal {
            CompileTimeNormalForm::Concrete(value) => {
                if let Some(type_id) = value.as_type_value() {
                    let checked = CheckedTypeTerm::new(CompileTimeTerm::Concrete(*value), type_id);

                    format_diagnostic_display(&self.types.display(checked))
                } else if let Some((_, _, value)) = value.as_signed_integer() {
                    value.to_string()
                } else {
                    "<concrete>".to_owned()
                }
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
                self.declarations
                    .binding_for_reference(*declaration)
                    .map_or_else(
                        || "<parameter>".to_owned(),
                        |binding| {
                            binding
                                .name()
                                .text()
                                .unwrap_or("<anonymous parameter>")
                                .to_owned()
                        },
                    )
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                arguments,
            }) => arguments
                .iter()
                .map(|argument| self.format_compile_time_normal_form(argument))
                .collect::<Vec<_>>()
                .join(" + "),
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            }) => {
                let name = self
                    .declarations
                    .binding_for_reference(*declaration)
                    .map_or("<specialization>", |binding| {
                        binding.name().text().unwrap_or("<anonymous declaration>")
                    });
                let arguments = arguments
                    .iter()
                    .map(|argument| self.format_compile_time_normal_form(argument))
                    .collect::<Vec<_>>()
                    .join(", ");

                format!("{name}<{arguments}>")
            }
            CompileTimeNormalForm::Poisoned { .. } => "<error>".to_owned(),
        }
    }

    fn indented(&mut self, write_nested: impl FnOnce(&mut Self)) {
        self.indent += 1;
        write_nested(self);
        self.indent -= 1;
    }

    fn line(&mut self, line: impl fmt::Display) {
        for _ in 0..self.indent {
            self.output.push_str("  ");
        }

        writeln!(&mut self.output, "{line}").expect("writing to a string should not fail");
    }
}

#[cfg(test)]
mod tests {
    use std::ops::Deref;

    use super::*;
    use lace_frontend_test_support::{parse_plain_module, ParsedPlainModule};
    use lace_literate::DocumentCodeBlock;
    use lace_source::{BytePosition, SourceManager};

    #[test]
    fn checked_program_retains_the_term_store_that_gives_its_compound_handles_meaning() {
        let kernel = parse_module("");
        let mut checker = SemanticChecker::new(kernel.kernel_input(), &[], &[]);
        let one = CompileTimeTerm::Concrete(checker.types.int32_value(1));
        let three = CompileTimeTerm::Concrete(checker.types.int32_value(3));
        let sum = checker
            .compile_time_terms
            .intrinsic_application(CompileTimeIntrinsic::IntegerAdd, [three, one])
            .expect("the checker should allocate a well-formed compound term");
        checker.operator_metadata = Some(
            checker
                .operator_metadata_indexer
                .take()
                .expect("the focused checker should retain its unsealed metadata index")
                .seal(
                    &checker.module_provider_closures,
                    checker.module_layout.primary,
                )
                .expect("an empty provider closure should seal"),
        );
        let module_inventory = checker.empty_test_module_inventory();
        let checked = checker
            .finish(None, module_inventory)
            .expect("a quiescent checker without source diagnostics should finish");
        let normalizer = checked.compile_time_normalizer();

        assert_eq!(
            normalizer.normalize(sum, &normalizer.empty_environment()),
            Ok(CompileTimeNormalForm::Concrete(
                checked.types().int32_value(4)
            )),
            "the successful program must retain the exact DAG owner used during checking",
        );
    }

    #[test]
    fn tuple_type_normalization_reinterns_substituted_element_types() {
        let module = parse_module(
            "func identity<T: Type>(value: T) -> T\n\
             {\n\
                 return value\n\
             }\n",
        );
        let checked = check_module(module.kernel_input(), &module)
            .expect("the generic identity function should check");
        let [HIRDeclaration::Generic(generic)] = checked.primary_hir_module().declarations() else {
            panic!("the source should produce one generic declaration");
        };
        let [parameter] = generic.parameters() else {
            panic!("identity should retain one type parameter");
        };
        let rigid_type = parameter
            .type_term()
            .expect("a parameter declared with type Type should denote a symbolic type");
        let symbolic_tuple = checked
            .types()
            .intern_tuple_type([rigid_type, checked.types().unit()])
            .expect("both symbolic elements are same-program data types");
        let normalizer = checked.compile_time_normalizer();
        let CompileTimeTerm::Concrete(int32_value) = checked.types().int32().as_compile_time_term()
        else {
            panic!("Int32 should embed as a concrete type value");
        };
        let environment = normalizer.empty_environment().with_substitution(
            parameter.declaration(),
            CompileTimeNormalForm::Concrete(int32_value),
        );

        let normalized = normalizer
            .normalize_checked_type(symbolic_tuple, &environment)
            .expect("tuple normalization should recursively substitute its elements");
        let expected = checked
            .types()
            .intern_tuple_type([checked.types().int32(), checked.types().unit()])
            .expect("the concrete tuple shape should be valid");

        assert_eq!(normalized, expected);
        assert_ne!(
            normalized, symbolic_tuple,
            "the normalized tuple must not hide a stale rigid child behind its old TypeID"
        );
    }

    #[test]
    fn generic_alpha_equivalence_recurses_through_tuple_elements() {
        let module = parse_module(
            "func first<T: Type>(value: T) -> T { return value }\n\
             func second<U: Type>(value: U) -> U { return value }\n",
        );
        let checked = check_module(module.kernel_input(), &module)
            .expect("both generic identity functions should check");
        let [HIRDeclaration::Generic(first), HIRDeclaration::Generic(second)] =
            checked.primary_hir_module().declarations()
        else {
            panic!("the source should produce two generic declarations");
        };
        let [first_parameter] = first.parameters() else {
            panic!("first should retain one type parameter");
        };
        let [second_parameter] = second.parameters() else {
            panic!("second should retain one type parameter");
        };
        let first_type = first_parameter
            .type_term()
            .expect("T should denote a symbolic type");
        let second_type = second_parameter
            .type_term()
            .expect("U should denote a symbolic type");
        let first_tuple = checked
            .types()
            .intern_tuple_type([first_type, checked.types().int32()])
            .expect("the first tuple shape is valid");
        let corresponding_tuple = checked
            .types()
            .intern_tuple_type([second_type, checked.types().int32()])
            .expect("the corresponding tuple shape is valid");
        let reordered_tuple = checked
            .types()
            .intern_tuple_type([checked.types().int32(), second_type])
            .expect("the reordered tuple shape is valid");
        let first_record = checked
            .semantic_database()
            .record(SemanticQuery::GenericSignature(first.declaration()))
            .expect("first should retain its generic signature");
        let second_record = checked
            .semantic_database()
            .record(SemanticQuery::GenericSignature(second.declaration()))
            .expect("second should retain its generic signature");
        let SemanticFact::GenericSignature(first_signature) = first_record.fact() else {
            panic!("the first query should retain a generic signature");
        };
        let SemanticFact::GenericSignature(second_signature) = second_record.fact() else {
            panic!("the second query should retain a generic signature");
        };

        assert!(generic_type_terms_are_alpha_equivalent(
            first_tuple,
            corresponding_tuple,
            first_signature,
            second_signature,
            checked.types(),
        ));
        assert!(!generic_type_terms_are_alpha_equivalent(
            first_tuple,
            reordered_tuple,
            first_signature,
            second_signature,
            checked.types(),
        ));
    }

    #[test]
    fn exact_callable_contract_matching_rejects_a_missing_operator_role() {
        let module = parse_module(
            "precedence Addition {}\n\
             infix operator + : Addition\n\
             interface Addable {\n\
                 infix func +(this, right: This) -> This\n\
             }\n",
        );
        let checked = check_module(module.kernel_input(), &module)
            .expect("the operator requirement should check");
        let NameLookup::Unique(interface) = checked
            .declarations()
            .lookup(checked.module_scope(), "Addable")
        else {
            panic!("Addable should resolve to one interface declaration");
        };
        let constructor = checked
            .protocols()
            .constructor_for_declaration(interface.declaration())
            .expect("the interface should own a protocol constructor");
        let record = checked
            .semantic_database()
            .record(SemanticQuery::ProtocolSignature(constructor))
            .expect("the interface contract should be checked");
        let SemanticFact::ProtocolSignature(protocol) = record.fact() else {
            panic!("the query should retain its protocol signature");
        };
        let [requirement] = protocol.requirements() else {
            panic!("Addable should contain one callable requirement");
        };
        let expected = requirement.contract().clone();
        let mut same_signature_without_operator_role = expected.clone();
        same_signature_without_operator_role.operator_declaration = None;

        assert!(expected.exactly_matches(&expected, checked.types(), checked.protocols()));
        assert!(
            !same_signature_without_operator_role.exactly_matches(
                &expected,
                checked.types(),
                checked.protocols(),
            ),
            "matching spelling and types cannot replace the exact operator identity"
        );
    }

    fn first_ordinary_function(module: &HIRModule) -> &HIRFunction {
        let Some(HIRDeclaration::Function(function)) = module.declarations().first() else {
            panic!("expected an ordinary function declaration");
        };

        function
    }

    fn empty_body_environment(body_scope: ScopeID) -> FunctionBodyEnvironment<'static> {
        FunctionBodyEnvironment {
            body_scope,
            exit_target: None,
            generic_parameters: &[],
            generic_requirements: &[],
            function_parameters: &[],
            local_binding_identities: None,
            match_pattern_bindings: None,
            local_bindings: None,
            current_local_introductions: &[],
        }
    }

    fn begin_test_statement_root(
        checker: &mut SemanticChecker<'_>,
        span: Span,
    ) -> ActiveInferenceRoot {
        checker
            .solver
            .begin_inference_root(&checker.types, None, InferenceRootBoundary::Statement(span))
            .expect("the focused semantic test begins one statement root")
    }

    fn finish_test_expression(
        checker: &mut SemanticChecker<'_>,
        mut root: ActiveInferenceRoot,
        draft: CheckedExpressionDraft,
    ) -> HIRExpression {
        let mut solved = checker
            .solver
            .solve_inference_root(&checker.types, &mut root)
            .expect("the focused expression root solves");
        let expression = draft
            .zonk(checker, &solved)
            .expect("the focused expression draft zonks");
        let diagnostics = checker
            .solver
            .finish_inference_root(&mut solved)
            .expect("the focused expression root finishes");
        checker.route_inference_diagnostics(diagnostics);
        expression
    }

    fn finish_test_statement(
        checker: &mut SemanticChecker<'_>,
        mut root: ActiveInferenceRoot,
        draft: CheckedStatementDraft,
    ) -> HIRStatement {
        let mut solved = checker
            .solver
            .solve_inference_root(&checker.types, &mut root)
            .expect("the focused statement root solves");
        let statement = draft
            .zonk(checker, &solved)
            .expect("the focused statement draft zonks");
        let diagnostics = checker
            .solver
            .finish_inference_root(&mut solved)
            .expect("the focused statement root finishes");
        checker.route_inference_diagnostics(diagnostics);
        statement
    }

    #[test]
    fn check_module_builds_hir_for_return_zero() {
        let module = parse_module("func main() -> Int32\n{\n    return 0\n}\n");

        let checked = check_module(module.kernel_input(), &module)
            .expect("module should pass semantic analysis");
        let hir_module = checked.primary_hir_module();

        assert_eq!(hir_module.declarations().len(), 1);

        let function = first_ordinary_function(hir_module);

        assert_eq!(function.name(), "main");
        assert!(function.parameters().is_empty());
        assert_eq!(function.return_type(), checked.types().int32());
        assert_eq!(function.body().statements().len(), 1);

        let HIRStatement::Return(statement) = &function.body().statements()[0] else {
            panic!("function body should contain a checked return");
        };
        let HIRExpression::IntegerLiteral(expression) = statement.expression() else {
            panic!("return expression should be a checked integer literal");
        };

        assert_eq!(expression.text(), "0");
        assert_eq!(expression.checked_type(), checked.types().int32());
    }

    #[test]
    fn check_module_records_function_parameters() {
        let module = parse_module(
            "func ignored(value: Int32) -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let checked = check_module(module.kernel_input(), &module)
            .expect("module should pass semantic analysis");
        let function = first_ordinary_function(checked.primary_hir_module());

        assert_eq!(function.parameters().len(), 1);

        let parameter = &function.parameters()[0];

        assert_eq!(parameter.internal_name(), "value");
        assert_eq!(parameter.checked_type(), checked.types().int32());
    }

    #[test]
    fn rejects_unknown_parameter_type() {
        let module = parse_module(
            "func ignored(value: Mystery) -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let error = check_module(module.kernel_input(), &module)
            .expect_err("unknown parameter type should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Mystery`");
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "this name does not resolve to a type in the current scope"
        );
    }

    #[test]
    fn rejects_duplicate_function_signatures() {
        let module = parse_module(
            "func main() -> Int32\n\
             {\n\
                 return 0\n\
             }\n\
             func main() -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let error = check_module(module.kernel_input(), &module)
            .expect_err("duplicate functions should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "duplicate declaration `main`"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "callable signature is already declared in this scope"
        );
        assert_eq!(
            error.diagnostics()[0].secondary_labels()[0].message(),
            "first declared here"
        );
    }

    #[test]
    fn duplicate_function_roots_are_memoized_without_checking_their_bodies() {
        let module = parse_module(
            "func repeated() -> Int32\n\
             {\n\
                 return 0\n\
             }\n\
             func repeated() -> Int32\n\
             {\n\
                 return unknown\n\
             }\n",
        );
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);

        checker.index_declarations(0, 0, module.declarations());
        let first = checker.indexed_functions[0].function_content;
        let duplicate = checker.indexed_functions[1].function_content;

        assert!(checker.query_checked_function(None, first).is_some());
        assert!(checker.query_checked_function(None, duplicate).is_none());

        let duplicate_record = checker
            .semantic_database
            .record(SemanticQuery::CheckedFunction(duplicate))
            .expect("the duplicate declaration should still be demanded as a root");
        assert!(duplicate_record.diagnostics().is_empty());
        assert!(matches!(
            duplicate_record.fact(),
            SemanticFact::CheckedFunction(None)
        ));

        let validation_record = checker
            .semantic_database
            .record(SemanticQuery::RedeclarationValidation(
                checker.declarations.module_scope(),
            ))
            .expect("duplicate status should come from scope validation");
        assert_eq!(validation_record.diagnostics().len(), 1);
        assert_eq!(
            validation_record.diagnostics()[0].message(),
            "duplicate declaration `repeated`"
        );
    }

    #[test]
    fn structural_collisions_are_owned_by_the_memoized_namespace_fact() {
        let module = parse_module(
            "alias Shared = Int32\n\
             func Shared() -> Int32 { return unknown }\n",
        );
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);
        checker.index_declarations(0, 0, module.declarations());
        let alias = checker.indexed_aliases[0].content;
        let function = checker.indexed_functions[0];
        let query = SemanticQuery::RedeclarationValidation(checker.declarations.module_scope());

        let first =
            checker.query_redeclaration_validation(None, checker.declarations.module_scope());
        let second =
            checker.query_redeclaration_validation(None, checker.declarations.module_scope());

        assert_eq!(first, second);
        assert_eq!(
            first.duplicate_contents(),
            &[alias, function.exposed_content],
            "every member of a structurally invalid bucket is quarantined in binding order"
        );
        let record = checker
            .semantic_database
            .record(query)
            .expect("namespace validation should publish one durable fact");
        assert!(record.dependencies().is_empty());
        assert_eq!(record.diagnostics().len(), 1);
        assert_eq!(
            record.diagnostics()[0].message(),
            "duplicate declaration `Shared`"
        );
        assert!(checker
            .semantic_database
            .record(SemanticQuery::AliasValue(
                checker.declarations.reference_to_content(alias),
            ))
            .is_none());
        assert!(
            checker
                .query_checked_function(None, function.function_content)
                .is_none(),
            "an invalid function root should be withheld without checking its body"
        );
        assert!(checker
            .semantic_database
            .record(SemanticQuery::CheckedFunction(function.function_content))
            .expect("the invalid function root should still memoize recovery")
            .diagnostics()
            .is_empty());
        assert!(
            checker.diagnostics.is_empty(),
            "query diagnostics should remain in the semantic database until aggregation"
        );
    }

    #[test]
    fn omitted_return_type_defaults_to_unit() {
        let module = parse_module("func main() {}\n");
        let checked = check_module(module.kernel_input(), &module)
            .expect("an omitted result type denotes Unit");
        let [HIRDeclaration::Function(main)] = checked.primary_hir_module().declarations() else {
            panic!("the fixture should produce one ordinary function");
        };

        assert_eq!(main.return_type(), checked.types().unit());
    }

    #[test]
    fn rejects_unknown_return_type() {
        let module = parse_module("func main() -> Number\n{\n    return 0\n}\n");

        let error = check_module(module.kernel_input(), &module)
            .expect_err("unknown return type should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Number`");
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "this name does not resolve to a type in the current scope"
        );
    }

    #[test]
    fn unknown_return_type_does_not_suppress_independent_body_diagnostics() {
        let module = parse_module("func main() -> Number\n{\n    return answer\n}\n");

        let error = check_module(module.kernel_input(), &module)
            .expect_err("unknown return type and name should fail");

        assert_eq!(error.diagnostics().len(), 2);
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Number`");
        assert_eq!(error.diagnostics()[1].message(), "unknown name `answer`");
    }

    #[test]
    fn poisoned_return_type_does_not_add_a_closing_brace_completion_cascade() {
        let module = parse_module("func main() -> Mystery\n{\n}\n");

        let error = check_module(module.kernel_input(), &module)
            .expect_err("the unknown result type should remain the only source failure");

        let [diagnostic] = error.diagnostics() else {
            panic!("poisoned completion should not add a missing-return diagnostic")
        };
        assert_eq!(diagnostic.message(), "unknown type `Mystery`");
    }

    #[test]
    fn checked_function_and_signature_queries_own_only_their_direct_diagnostics() {
        let module = parse_module(
            "func main() -> Mystery\n\
             {\n\
                 return answer\n\
             }\n",
        );
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);

        checker.index_declarations(0, 0, module.declarations());
        let content = checker.indexed_functions[0].function_content;
        let declaration = checker.declarations.reference_to_content(content);

        assert!(checker.query_checked_function(None, content).is_none());

        let signature_record = checker
            .semantic_database
            .record(SemanticQuery::CallableSignature(declaration))
            .expect("the invalid signature should still complete its query");
        assert_eq!(signature_record.diagnostics().len(), 1);
        assert_eq!(
            signature_record.diagnostics()[0].message(),
            "unknown type `Mystery`"
        );

        let function_record = checker
            .semantic_database
            .record(SemanticQuery::CheckedFunction(content))
            .expect("the invalid body should still complete its query");
        assert_eq!(function_record.diagnostics().len(), 1);
        assert_eq!(
            function_record.diagnostics()[0].message(),
            "unknown name `answer`"
        );
        assert!(matches!(
            function_record.fact(),
            SemanticFact::CheckedFunction(None)
        ));
        assert!(
            checker.diagnostics.is_empty(),
            "query diagnostics must not leak into the phase sink before aggregation"
        );
    }

    #[test]
    fn cached_and_cyclic_query_demands_do_not_begin_inference_roots() {
        let module = parse_module(
            "alias First = Second\n\
             alias Second = First\n",
        );
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);
        checker.index_declarations(0, 0, module.declarations());
        let first = checker
            .declarations
            .reference_to_content(checker.indexed_aliases[0].content);
        let second = checker
            .declarations
            .reference_to_content(checker.indexed_aliases[1].content);
        let roots_before = checker.solver.started_root_count();

        assert!(checker.query_alias_value(None, first).contains_error());
        assert_eq!(
            checker.solver.started_root_count(),
            roots_before + 2,
            "only the cold First and Second providers should begin roots; the recursive First demand is a cycle"
        );

        assert!(checker.query_alias_value(None, first).contains_error());
        assert!(checker.query_alias_value(None, second).contains_error());
        assert_eq!(
            checker.solver.started_root_count(),
            roots_before + 2,
            "cached demands must not create inference islands"
        );
        assert!(checker.solver.is_quiescent());
    }

    #[test]
    fn an_error_checked_type_makes_otherwise_clean_expression_hir_invalid() {
        let module = parse_module("func callee() -> Int32 { return 0 }\n");
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);
        checker.index_declarations(0, 0, module.declarations());
        let indexed = checker.indexed_functions[0];
        let callee = checker
            .declarations
            .reference_to_content(indexed.function_content);
        let expression = HIRExpression::Call(Box::new(HIRCallExpression {
            span: indexed.syntax.span(),
            call_site: HIRCallSite::Named {
                spelling: indexed.syntax.name().text().to_owned(),
                callee_span: indexed.syntax.name().span(),
            },
            authorization: HIRCallAuthorization::Unmarked,
            callee,
            arguments: Vec::new(),
            evidence_arguments: Vec::new(),
            checked_type: checker.types.error(),
        }));

        assert!(expression.contains_error());
    }

    #[test]
    fn a_nested_error_bearing_signature_never_memoizes_caller_hir() {
        let module = parse_module(
            "func broken() -> Missing { return 0 }\n\
             func caller() -> Int32 {\n\
                 let _ = broken()\n\
                 return 0\n\
             }\n",
        );
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);
        checker.index_declarations(0, 0, module.declarations());
        let caller = checker.indexed_functions[1].function_content;

        assert!(checker.query_checked_function(None, caller).is_none());
        let caller_record = checker
            .semantic_database
            .record(SemanticQuery::CheckedFunction(caller))
            .expect("the caller query should finish despite its invalid callee signature");
        assert!(matches!(
            caller_record.fact(),
            SemanticFact::CheckedFunction(None)
        ));
        assert!(checker.solver.is_quiescent());
    }

    #[test]
    fn poisoned_generic_parameters_withhold_checked_function_hir() {
        let module = parse_module("func generic<T: Missing>() -> Int32 { return T }\n");
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);

        checker.index_declarations(0, 0, module.declarations());
        let indexed = checker.indexed_functions[0];
        let generic_content = indexed
            .generic_content
            .expect("the source declaration should retain its generic wrapper");

        assert!(checker
            .query_checked_function(None, indexed.function_content)
            .is_none());

        let signature_record = checker
            .semantic_database
            .record(SemanticQuery::GenericSignature(
                checker.declarations.reference_to_content(generic_content),
            ))
            .expect("the poisoned generic signature should still complete");
        assert_eq!(signature_record.diagnostics().len(), 1);
        assert_eq!(
            signature_record.diagnostics()[0].message(),
            "unknown type `Missing`"
        );

        let function_record = checker
            .semantic_database
            .record(SemanticQuery::CheckedFunction(indexed.function_content))
            .expect("the withheld body should still complete its query");
        assert!(function_record.diagnostics().is_empty());
        assert!(matches!(
            function_record.fact(),
            SemanticFact::CheckedFunction(None)
        ));
    }

    #[test]
    fn generic_telescope_and_callable_queries_own_distinct_diagnostics() {
        let module =
            parse_module("func generic<T: Missing>(value: Other) -> Result { return value }\n");
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);

        checker.index_declarations(0, 0, module.declarations());
        let indexed = checker.indexed_functions[0];
        let outer = checker.declarations.reference_to_content(
            indexed
                .generic_content
                .expect("the source declaration should retain its generic wrapper"),
        );
        let inner = checker
            .declarations
            .reference_to_content(indexed.function_content);

        assert!(checker
            .query_checked_function(None, indexed.function_content)
            .is_none());

        let generic_record = checker
            .semantic_database
            .record(SemanticQuery::GenericSignature(outer))
            .expect("the poisoned telescope should still complete");
        assert_eq!(generic_record.diagnostics().len(), 1);
        assert_eq!(
            generic_record.diagnostics()[0].message(),
            "unknown type `Missing`"
        );

        let callable_record = checker
            .semantic_database
            .record(SemanticQuery::CallableSignature(inner))
            .expect("the poisoned inner callable should still complete");
        assert_eq!(
            callable_record.dependencies(),
            &[SemanticQuery::GenericSignature(outer)]
        );
        assert_eq!(callable_record.diagnostics().len(), 2);
        assert_eq!(
            callable_record.diagnostics()[0].message(),
            "unknown type `Other`"
        );
        assert_eq!(
            callable_record.diagnostics()[1].message(),
            "unknown type `Result`"
        );

        let function_record = checker
            .semantic_database
            .record(SemanticQuery::CheckedFunction(indexed.function_content))
            .expect("the withheld body should still complete its query");
        assert!(function_record.diagnostics().is_empty());
        assert!(matches!(
            function_record.fact(),
            SemanticFact::CheckedFunction(None)
        ));
    }

    #[test]
    fn poisoned_return_type_suppresses_expression_mismatch_cascade() {
        let module = parse_module("func main() -> Number\n{\n    return \"hello\"\n}\n");

        let error = check_module(module.kernel_input(), &module)
            .expect_err("unknown return type should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown type `Number`");
    }

    #[test]
    fn implicit_unit_result_does_not_suppress_independent_body_diagnostics() {
        let module = parse_module("func main()\n{\n    return answer\n}\n");

        let error =
            check_module(module.kernel_input(), &module).expect_err("the unknown name should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown name `answer`");
    }

    #[test]
    fn implicit_unit_result_rejects_a_returned_string() {
        let module = parse_module("func main()\n{\n    return \"hello\"\n}\n");

        let error = check_module(module.kernel_input(), &module)
            .expect_err("a string does not inhabit Unit");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "expected `Unit`, found string literal"
        );
    }

    #[test]
    fn bare_return_rejects_unit_when_result_requires_int32() {
        let module = parse_module("func main() -> Int32\n{\n    return\n}\n");

        let error =
            check_module(module.kernel_input(), &module).expect_err("Unit cannot convert to Int32");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(
            error.diagnostics()[0].message(),
            "expected `Int32`, found `Unit`"
        );
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "expression has the wrong type"
        );
    }

    #[test]
    fn failed_bare_return_coercion_does_not_suppress_later_body_diagnostics() {
        let module = parse_module(
            "func main() -> Int32\n\
             {\n\
                 return\n\
                 return answer\n\
             }\n",
        );

        let error = check_module(module.kernel_input(), &module)
            .expect_err("Unit conversion and unknown name should fail");

        assert_eq!(error.diagnostics().len(), 2);
        assert_eq!(
            error.diagnostics()[0].message(),
            "expected `Int32`, found `Unit`"
        );
        assert_eq!(error.diagnostics()[1].message(), "unknown name `answer`");
    }

    #[test]
    fn failed_bare_return_coercion_recovers_as_error_expression() {
        let module = parse_module("func main() -> Int32\n{\n    return\n}\n");
        let statement = first_return_statement(&module);
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);
        let int32 = checker.types.int32();
        let mut environment = empty_body_environment(checker.declarations.module_scope());
        let NameLookup::Unique(unit_declaration) = checker
            .declarations
            .lookup(checker.declarations.kernel_scope(), "Unit")
        else {
            panic!("the focused checker should have one kernel Unit declaration")
        };
        environment.exit_target = Some(HIRControlTransferTargetID::function_exit(
            unit_declaration.declaration(),
        ));
        let root = begin_test_statement_root(&mut checker, statement.span());

        let draft = checker.check_return_statement(&root, statement, int32, &environment);
        let checked_statement = finish_test_statement(&mut checker, root, draft);

        assert_eq!(checker.diagnostics.len(), 1);
        assert_eq!(
            checker.diagnostics[0].message(),
            "expected `Int32`, found `Unit`"
        );

        let HIRStatement::Return(checked_statement) = checked_statement else {
            panic!("the focused draft should produce a return statement");
        };
        let HIRExpression::Error(error_expression) = checked_statement.expression() else {
            panic!("failed Unit coercion should recover as a HIR error expression");
        };

        assert_eq!(error_expression.span(), statement.return_token().span());
        assert_eq!(error_expression.checked_type(), int32);
    }

    #[test]
    fn rejects_unknown_identifier_return_expression() {
        let module = parse_module("func main() -> Int32\n{\n    return answer\n}\n");

        let error = check_module(module.kernel_input(), &module)
            .expect_err("unknown return name should fail");

        assert_eq!(error.diagnostics().len(), 1);
        assert_eq!(error.diagnostics()[0].message(), "unknown name `answer`");
        assert_eq!(
            error.diagnostics()[0].primary().message(),
            "name is not bound in this scope"
        );
    }

    #[test]
    fn unknown_identifier_expression_recovers_as_expected_type() {
        let module = parse_module("func main() -> Int32\n{\n    return answer\n}\n");
        let expression = first_return_expression(&module);
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);
        let int32 = checker.types.int32();
        let environment = empty_body_environment(checker.declarations.module_scope());
        let root = begin_test_statement_root(&mut checker, expression.span());

        let draft = checker.fully_check_expression(&root, expression, int32, &environment);
        let checked_expression = finish_test_expression(&mut checker, root, draft);

        assert_eq!(checker.diagnostics.len(), 1);
        assert_eq!(checker.diagnostics[0].message(), "unknown name `answer`");

        let HIRExpression::Error(error_expression) = checked_expression else {
            panic!("unknown identifier should recover as a HIR error expression");
        };

        assert_eq!(error_expression.span(), expression.span());
        assert_eq!(error_expression.checked_type(), int32);
    }

    #[test]
    fn mismatched_expression_recovers_as_expected_type() {
        let module = parse_module("func main() -> Int32\n{\n    return \"hello\"\n}\n");
        let expression = first_return_expression(&module);
        let mut checker = SemanticChecker::new(module.kernel_input(), &[], &[]);
        let int32 = checker.types.int32();
        let environment = empty_body_environment(checker.declarations.module_scope());
        let root = begin_test_statement_root(&mut checker, expression.span());

        let draft = checker.fully_check_expression(&root, expression, int32, &environment);
        let checked_expression = finish_test_expression(&mut checker, root, draft);

        assert_eq!(checker.diagnostics.len(), 1);
        assert_eq!(
            checker.diagnostics[0].message(),
            "expected `Int32`, found string literal"
        );

        let HIRExpression::Error(error_expression) = checked_expression else {
            panic!("type mismatch should recover as a HIR error expression");
        };

        assert_eq!(error_expression.span(), expression.span());
        assert_eq!(error_expression.checked_type(), int32);
    }

    #[test]
    fn checked_types_format_through_their_owning_store() {
        let kernel = parse_module("");
        let checker = SemanticChecker::new(kernel.kernel_input(), &[], &[]);

        assert_eq!(
            format_diagnostic_display(&checker.types.display(checker.types.error())),
            "<error>"
        );
        assert_eq!(
            format_diagnostic_display(&checker.types.display(checker.types.int32())),
            "Int32"
        );
    }

    #[test]
    #[should_panic(
        expected = "semantic checking cannot finish with an active or suspended inference root"
    )]
    fn semantic_checker_cannot_finish_successfully_with_an_active_inference_root() {
        let kernel = parse_module("");
        let mut checker = SemanticChecker::new(kernel.kernel_input(), &[], &[]);
        let _root = checker
            .solver
            .begin_inference_root(
                &checker.types,
                None,
                solver::InferenceRootBoundary::Synthetic,
            )
            .unwrap();

        let module_inventory = checker.empty_test_module_inventory();
        let _ = checker.finish(None, module_inventory);
    }

    #[test]
    #[should_panic(
        expected = "semantic checking cannot finish with an active or suspended inference root"
    )]
    fn semantic_checker_cannot_finish_with_nested_inference_roots() {
        let kernel = parse_module("");
        let mut checker = SemanticChecker::new(kernel.kernel_input(), &[], &[]);
        let mut sources = SourceManager::new();
        let source = sources.add_source("unfinished-root.lace", "already erroneous");
        let span = sources
            .span(source, 0.into(), "already erroneous".len().into())
            .unwrap();
        checker.diagnostics.push(Diagnostic::new(
            Severity::Error,
            "pre-existing source error",
            Label::new(span, "source checking already failed"),
        ));
        let outer = checker
            .solver
            .begin_inference_root(
                &checker.types,
                None,
                solver::InferenceRootBoundary::Synthetic,
            )
            .unwrap();
        let _inner = checker
            .solver
            .begin_inference_root(
                &checker.types,
                Some(&outer),
                solver::InferenceRootBoundary::Synthetic,
            )
            .unwrap();

        let module_inventory = checker.empty_test_module_inventory();
        let _ = checker.finish(None, module_inventory);
    }

    #[test]
    fn dumps_direct_return_hir_tree() {
        let module = parse_module("func main() -> Int32\n{\n    return 0\n}\n");
        let checked = check_module(module.kernel_input(), &module)
            .expect("module should pass semantic analysis");

        assert_eq!(
            dump_hir_program(&checked),
            "module\n  function main -> Int32\n    block\n      return\n        integer 0 : Int32\n"
        );
    }

    #[test]
    fn declaration_scraps_contribute_checked_functions() {
        let parsed = parse_source_with_scraps(
            "<<module declarations>>\n\
             <<module declarations>>=\n\
             func helper() -> Int32\n\
             {\n\
                 return 0\n\
             }\n",
        );

        let checked = check_module_with_scraps(
            parsed.kernel_input(),
            0,
            &parsed.module,
            &parsed.declaration_scraps,
            &parsed.statement_scraps,
        )
        .expect("declaration scrap definitions should pass semantic analysis");

        assert_eq!(checked.primary_hir_module().declarations().len(), 1);
        let helper = first_ordinary_function(checked.primary_hir_module());
        assert_eq!(helper.name(), "helper");
        let NameLookup::Unique(candidate) = checked
            .declarations()
            .lookup(checked.module_scope(), "helper")
        else {
            panic!("the declaration scrap should contribute one indexed helper");
        };
        assert_eq!(
            helper.declaration_content(),
            candidate.declaration().content()
        );
    }

    #[test]
    fn statement_scraps_preserve_checked_definition_bodies() {
        let parsed = parse_source_with_scraps(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 return 0\n",
        );

        let checked = check_module_with_scraps(
            parsed.kernel_input(),
            0,
            &parsed.module,
            &parsed.declaration_scraps,
            &parsed.statement_scraps,
        )
        .expect("statement scrap definitions should pass semantic analysis");
        let function = first_ordinary_function(checked.primary_hir_module());

        assert_eq!(function.body().statements().len(), 1);

        let HIRStatement::ScrapReference(reference) = &function.body().statements()[0] else {
            panic!("function body should preserve the statement scrap reference");
        };

        assert_eq!(reference.raw_name(), "program body");
        assert_eq!(reference.definition_bodies().len(), 1);
        assert_eq!(reference.definition_bodies()[0].statements().len(), 1);

        let HIRStatement::Return(statement) = &reference.definition_bodies()[0].statements()[0]
        else {
            panic!("scrap definition body should contain a checked return");
        };
        let HIRExpression::IntegerLiteral(expression) = statement.expression() else {
            panic!("return expression should be a checked integer literal");
        };

        assert_eq!(expression.text(), "0");
        assert_eq!(expression.checked_type(), checked.types().int32());
    }

    #[test]
    fn cold_queries_inside_scrap_definition_statements_restore_every_enclosing_root() {
        let parsed = parse_source_with_scraps(
            "func identity<T>(value: T) -> T { return value }\n\
             func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 let _ = identity<Int32>(0)\n\
                 return identity<Int32>(1)\n",
        );
        let checked = check_module_with_scraps(
            parsed.kernel_input(),
            0,
            &parsed.module,
            &parsed.declaration_scraps,
            &parsed.statement_scraps,
        )
        .expect(
            "query, definition-statement, scrap-statement, and declaration roots should unwind",
        );
        let [HIRDeclaration::Generic(_), HIRDeclaration::Function(main)] =
            checked.primary_hir_module().declarations()
        else {
            panic!("the checked module should retain identity and main");
        };
        let [HIRStatement::ScrapReference(reference)] = main.body().statements() else {
            panic!("main should retain its statement scrap reference");
        };
        let [definition] = reference.definition_bodies() else {
            panic!("the scrap should retain its one definition body");
        };
        let [HIRStatement::Binding(wildcard), HIRStatement::Return(return_statement)] =
            definition.statements()
        else {
            panic!("the definition should retain both independently checked statements");
        };
        assert!(wildcard.pattern().introduced_local().is_none());
        let HIRExpression::Call(first_call) = wildcard.initializer() else {
            panic!("the first definition statement should retain its specialized call");
        };
        let HIRExpression::Call(second_call) =
            identity_coercion_operand(return_statement.expression())
        else {
            panic!("the later definition statement should reuse the specialized signature");
        };
        assert_eq!(first_call.callee(), second_call.callee());
        assert!(checked
            .semantic_database()
            .record(SemanticQuery::CallableSignature(first_call.callee()))
            .is_some());
    }

    #[test]
    fn dumps_statement_scrap_definition_bodies() {
        let parsed = parse_source_with_scraps(
            "func main() -> Int32\n\
             {\n\
                 <<program body>>\n\
             }\n\
             <<program body>>=\n\
                 return 0\n",
        );
        let checked = check_module_with_scraps(
            parsed.kernel_input(),
            0,
            &parsed.module,
            &parsed.declaration_scraps,
            &parsed.statement_scraps,
        )
        .expect("statement scrap definitions should pass semantic analysis");

        assert_eq!(
            dump_hir_program(&checked),
            "module\n  function main -> Int32\n    block\n      statement scrap `program body`\n        definition body\n          block\n            return\n              integer 0 : Int32\n"
        );
    }

    struct StandardKernelModule {
        _sources: SourceManager,
        kernel: ParsedPlainModule,
        module: ParsedPlainModule,
    }

    impl StandardKernelModule {
        fn kernel_input(&self) -> KernelSyntaxInput<'_> {
            KernelSyntaxInput::new(self.kernel.module())
        }
    }

    impl Deref for StandardKernelModule {
        type Target = ModuleSyntax;

        fn deref(&self) -> &Self::Target {
            self.module.module()
        }
    }

    fn parse_module(text: &str) -> StandardKernelModule {
        let mut sources = SourceManager::new();
        let kernel = parse_plain_module(
            &mut sources,
            EMBEDDED_KERNEL_SOURCE_NAME,
            EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before each unit-test module");
        let module = parse_plain_module(&mut sources, "test.lace", text)
            .expect("the unit-test module should parse as plain Lace source");

        StandardKernelModule {
            _sources: sources,
            kernel,
            module,
        }
    }

    fn first_return_expression(module: &ModuleSyntax) -> &ExpressionSyntax {
        first_return_statement(module)
            .expression()
            .expect("return statement should contain an expression")
    }

    fn first_return_statement(module: &ModuleSyntax) -> &ReturnStatementSyntax {
        let DeclarationSyntax::Function(function) = &module.declarations()[0] else {
            panic!("module should start with a function declaration");
        };
        let StatementSyntax::Return(statement) = &function.body().statements()[0] else {
            panic!("function body should start with a return statement");
        };

        statement
    }

    fn identity_coercion_operand(expression: &HIRExpression) -> &HIRExpression {
        let HIRExpression::Coercion(coercion) = expression else {
            panic!("contextual checking should preserve explicit convertibility evidence");
        };
        let TypeConvertibilityWitness::Identity(identity) = coercion.witness() else {
            panic!("an unchanged contextual type should retain identity evidence");
        };
        assert_eq!(coercion.checked_type(), identity.type_term());

        coercion.operand()
    }

    struct ParsedSourceWithScraps {
        _sources: SourceManager,
        kernel: ParsedPlainModule,
        module: ModuleSyntax,
        declaration_scraps: Vec<ParsedDeclarationScrapReference>,
        statement_scraps: Vec<ParsedStatementScrapReference>,
    }

    impl ParsedSourceWithScraps {
        fn kernel_input(&self) -> KernelSyntaxInput<'_> {
            KernelSyntaxInput::new(self.kernel.module())
        }
    }

    fn parse_source_with_scraps(text: &str) -> ParsedSourceWithScraps {
        let mut sources = SourceManager::new();
        let kernel = parse_plain_module(
            &mut sources,
            EMBEDDED_KERNEL_SOURCE_NAME,
            EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the literate test source");
        let source_id = sources.add_source("test.lace", text);
        let source = sources.source(source_id).unwrap();
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .unwrap();
        let lexed_code_block = lace_lex::lex_code_block(source, whole_file_span).unwrap();
        let chunks = lace_literate::chunk_code_block(&lexed_code_block);
        let module_chunk = chunks.module_chunk().unwrap();
        let graph = lace_literate::resolve_scraps_in_document([DocumentCodeBlock::new(
            &lexed_code_block,
            &chunks,
        )])
        .unwrap();
        let module = lace_syntax::parse_module_chunk(&lexed_code_block, module_chunk).unwrap();
        let mut declaration_scraps = Vec::new();
        let mut statement_scraps = Vec::new();
        let lexed_code_blocks = vec![lexed_code_block];

        for declaration in module.declarations() {
            match declaration {
                DeclarationSyntax::Alias(_) | DeclarationSyntax::Enum(_) => {}
                DeclarationSyntax::Function(function) => {
                    for statement in function.body().statements() {
                        let StatementSyntax::ScrapReference(reference) = statement else {
                            continue;
                        };
                        let parsed_reference =
                            lace_syntax::parse_resolved_statement_scrap_reference(
                                &lexed_code_blocks,
                                &graph,
                                0,
                                reference,
                            )
                            .unwrap();

                        statement_scraps.push(parsed_reference);
                    }
                }
                DeclarationSyntax::Import(_)
                | DeclarationSyntax::Foreign(_)
                | DeclarationSyntax::Interface(_)
                | DeclarationSyntax::Implementation(_)
                | DeclarationSyntax::Kernel(_)
                | DeclarationSyntax::CoreFunction(_)
                | DeclarationSyntax::CoreType(_)
                | DeclarationSyntax::TargetFacility(_)
                | DeclarationSyntax::Operator(_)
                | DeclarationSyntax::PrecedenceGroup(_)
                | DeclarationSyntax::Struct(_) => {}
                DeclarationSyntax::ScrapReference(reference) => {
                    let parsed_reference = lace_syntax::parse_resolved_declaration_scrap_reference(
                        &lexed_code_blocks,
                        &graph,
                        0,
                        reference,
                    )
                    .unwrap();

                    declaration_scraps.push(parsed_reference);
                }
            }
        }

        ParsedSourceWithScraps {
            _sources: sources,
            kernel,
            module,
            declaration_scraps,
            statement_scraps,
        }
    }
}
