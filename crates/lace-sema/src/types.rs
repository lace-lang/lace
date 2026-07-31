//! Program-owned semantic types, universe projection, and true subtyping.
//!
//! A semantic type handle is meaningful only within the checked program that
//! created it. [`TypeStore`] supplies that owner boundary and gives canonical
//! meaning to each [`TypeID`]. Builtin types and universes use
//! structural addresses because their identity is already determined by a
//! small value. Interned indexes give nominal struct applications, nominal
//! enums, symbolic generic-parameter types, the authenticated `Core.Byte`
//! scalar, and recursively structural function, tuple, and authenticated
//! fixed-array types canonical identities.
//!
//! This module deliberately separates three questions that superficially look
//! similar. A checked type term *denotes* a type. Projecting the most specific
//! type *of* that term classifies the denoted value. True-subtype comparison
//! asks whether the values classified by one type are included in another.
//! In particular, `Type` denotes a type, has `Universe(2)` as its own type, and
//! is a proper true subtype of `Universe(1)`.
//!

use std::cell::RefCell;
use std::collections::{hash_map::Entry, HashMap};
use std::error::Error;
use std::fmt;

use lace_diagnostics::{DiagnosticDisplay, DiagnosticFormatter};
use lace_target::LaceIntegerLayout;

use crate::compile_time::{
    CheckedTypeTerm, CompileTimeNormalForm, CompileTimeTerm, CompileTimeTermStore, ConcreteValue,
    NeutralCompileTimeTerm,
};
use crate::core::CoreArrayConstructorID;
use crate::declarations::{DeclRef, EnumTypeSelection, StructTypeSelection};
use crate::identity::{
    ArrayTypeID, EnumID, FunctionTypeID, ProtocolPropositionID, SemanticProgramID, StructID,
    TupleTypeID, TypeAddress, TypeID,
};
use crate::target_facilities::{ForeignByteRegionKind, TargetCarrier, TargetPointerConstructorID};
use crate::type_presentation::CanonicalTypeName;

/// One compiler-known type in the bootstrap declaration graph.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BuiltinType {
    /// The classifier whose instances are ordinary type values.
    Type,
    /// The classifier whose instances are specialized protocol propositions.
    ///
    /// This classifier belongs to the semantic kernel but has no source-level
    /// declaration. Interface names denote constructors, not this classifier.
    Protocol,
    /// The type containing Lace's unique no-information value.
    Unit,
    /// The type containing Lace's two truth values.
    Bool,
    /// Lace's platform-default signed integer type.
    Int,
    /// The fixed-width signed 32-bit integer type.
    Int32,
}

impl BuiltinType {
    fn source_name(self) -> &'static str {
        match self {
            Self::Type => "Type",
            Self::Protocol => "Protocol",
            Self::Unit => "Unit",
            Self::Bool => "Bool",
            Self::Int => "Int",
            Self::Int32 => "Int32",
        }
    }
}

/// The finite level carried by one semantic universe type.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct UniverseLevel(u32);

impl UniverseLevel {
    /// Creates a universe level from its mathematical index.
    pub const fn new(value: u32) -> Self {
        Self(value)
    }

    /// Returns the mathematical index of this universe level.
    pub const fn value(self) -> u32 {
        self.0
    }

    fn successor(self) -> Result<Self, UniverseLevelOverflow> {
        self.0
            .checked_add(1)
            .map(Self)
            .ok_or(UniverseLevelOverflow { level: self })
    }
}

/// Canonical semantic data addressed by a [`TypeID`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TypeData {
    /// Poisoned type knowledge retained after a source diagnostic.
    Error,
    /// One compiler-known type from the bootstrap vocabulary.
    Builtin(BuiltinType),
    /// A universe that classifies values at this meta-level and below.
    Universe(UniverseLevel),
    /// The type inhabited by witnesses of one specialized protocol.
    ProtocolProposition(ProtocolPropositionID),
    /// One structurally interned function type.
    ///
    /// The compact handle keeps [`TypeData`] copyable. Its referenced
    /// [`FunctionTypeData`] belongs to the same program and carries the
    /// recursive parameter and result structure.
    ///
    Function(FunctionTypeID),
    /// One structurally interned nonempty tuple type.
    ///
    /// The compact handle keeps [`TypeData`] copyable. Its referenced
    /// [`TupleTypeData`] carries the ordered element types that determine
    /// structural identity. The empty sequence is represented only by the
    /// canonical built-in Unit type.
    Tuple(TupleTypeID),
    /// One structurally interned application of authenticated `Core.Array`.
    ///
    /// The descriptor retains normalized count and element meaning only.
    /// Source declaration identity authenticates entry into this variant but is
    /// not an additional equality axis: one checked program has exactly one
    /// admitted array family.
    Array(ArrayTypeID),
    /// The authenticated target-independent `Core.Byte` scalar.
    ///
    /// This is ordinary Lace value identity, not a target carrier. Its exact
    /// 256-value range is enforced during contextual literal checking, while
    /// physical octet storage remains a private backend choice.
    CoreByte,
    /// The permanent authenticated `Core.String` value type.
    ///
    /// This semantic identity is independent of literal backing. Its initial
    /// executable subset is copyable and observable as canonical UTF-8, while
    /// storage strategy and the deferred Unicode API remain unrepresented.
    CoreString,
    /// One nominal struct application in this semantic program.
    ///
    /// The compact descriptor retains both the source definition and the exact
    /// selected declaration environment. Stored fields, source order, and
    /// eventual runtime layout remain in the struct store and later lowering
    /// stages rather than this type identity.
    ///
    Struct(StructTypeData),
    /// One nominal enum template or application in this semantic program.
    ///
    /// Case identities and source order remain in the enum store. This compact
    /// descriptor joins their source owner with the exact selected declaration
    /// environment without creating application-local case identities.
    Enum(EnumTypeData),
    /// One target-owned carrier authenticated from a compiler environment module.
    ///
    /// This variant preserves semantic identity only. Its ABI layout remains a
    /// fact of the checked program's resolved target description.
    TargetCarrier(TargetCarrier),
    /// One application of the authenticated target-owned `C.Ptr` constructor.
    ///
    /// Both identities are canonical and program-owned. Physical pointer layout
    /// remains target evidence rather than semantic type data.
    TargetPointer(TargetPointerTypeData),
    /// One non-first-class byte-region capability authenticated from `C`.
    ///
    /// Region types describe a temporary foreign-call operand, not a Lace
    /// value with a representation. They are therefore deliberately excluded
    /// from the ordinary data-type and foreign-object classifications.
    ForeignByteRegion(ForeignByteRegionKind),
    /// The type denoted by a rigid generic parameter.
    ///
    /// This case exists only after checking has proven that the parameter's
    /// declared type classifies type values. Generic value parameters remain
    /// representable as [`CompileTimeTerm::RigidParameter`] without receiving
    /// a semantic type identity.
    RigidParameterType(DeclRef),
}

/// Canonical identity data for one target-owned checked pointer type.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TargetPointerTypeData {
    constructor: TargetPointerConstructorID,
    pointee: TypeID,
}

/// Canonical structural meaning of one fixed-array type.
///
/// `count` may remain neutral while checking a generic declaration. Concrete
/// counts have already been proven non-negative. `element` is a checked runtime
/// data type and preserves its own compile-time term so rigid type parameters
/// survive normalization and presentation without nominal expansion.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ArrayTypeData {
    count: CompileTimeNormalForm,
    element: CheckedTypeTerm,
}

impl ArrayTypeData {
    fn new(count: CompileTimeNormalForm, element: CheckedTypeTerm) -> Self {
        Self { count, element }
    }

    /// Returns the normalized compile-time element count.
    pub fn count(&self) -> &CompileTimeNormalForm {
        &self.count
    }

    /// Returns the canonical element type.
    pub fn element(&self) -> CheckedTypeTerm {
        self.element
    }
}

/// Canonical semantic identity of one nominal struct application.
///
/// `structure` identifies the source template and therefore owns field and
/// synthesized-constructor identities. `declaration` selects the inner struct
/// content under one canonical substitution environment. Two applications of
/// the same template are distinct types when those declaration references are
/// distinct, while repeated equivalent applications share one descriptor.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct StructTypeData {
    structure: StructID,
    declaration: DeclRef,
}

/// Canonical semantic identity of one nominal enum template or application.
///
/// `enumeration` identifies the source template and therefore owns all case and
/// payload-slot identities. `declaration` selects the inner enum content under
/// one canonical substitution environment.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct EnumTypeData {
    enumeration: EnumID,
    declaration: DeclRef,
}

impl EnumTypeData {
    fn new(enumeration: EnumID, declaration: DeclRef) -> Self {
        Self {
            enumeration,
            declaration,
        }
    }

    /// Returns the source nominal enum that owns the cases.
    pub fn enum_id(self) -> EnumID {
        self.enumeration
    }

    /// Returns the selected inner enum content and specialization environment.
    pub fn declaration(self) -> DeclRef {
        self.declaration
    }
}

impl StructTypeData {
    fn new(structure: StructID, declaration: DeclRef) -> Self {
        Self {
            structure,
            declaration,
        }
    }

    /// Returns the source nominal template that owns fields and construction.
    pub fn structure(self) -> StructID {
        self.structure
    }

    /// Returns the selected inner struct content and specialization environment.
    pub fn declaration(self) -> DeclRef {
        self.declaration
    }
}

impl TargetPointerTypeData {
    fn new(constructor: TargetPointerConstructorID, pointee: TypeID) -> Self {
        Self {
            constructor,
            pointee,
        }
    }

    /// Returns the exact authenticated constructor declaration identity.
    pub fn constructor(self) -> TargetPointerConstructorID {
        self.constructor
    }

    /// Returns the canonical semantic identity of the admitted pointee.
    pub fn pointee(self) -> TypeID {
        self.pointee
    }
}

/// Representation evidence carried by a successful foreign-object judgment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForeignObjectRepresentation {
    /// One authenticated C or POSIX scalar/raw-pointer carrier.
    TargetCarrier(TargetCarrier),
    /// One pointer application whose pointee was proved before interning.
    TargetPointer(TargetPointerTypeData),
}

/// Proof that one canonical checked type has a foreign object representation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ForeignObjectTypeWitness {
    checked_type: CheckedTypeTerm,
    representation: ForeignObjectRepresentation,
}

impl ForeignObjectTypeWitness {
    /// Returns the canonical checked type proved by this witness.
    pub fn checked_type(self) -> CheckedTypeTerm {
        self.checked_type
    }

    /// Returns the authenticated representation source behind the proof.
    pub fn representation(self) -> ForeignObjectRepresentation {
        self.representation
    }
}

/// Complete source-level outcome of a foreign-object representation judgment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForeignObjectTypeClassification {
    /// The checked type carries authenticated representation evidence.
    Proven(ForeignObjectTypeWitness),
    /// An earlier source diagnostic poisoned the candidate type.
    Poisoned,
    /// A rigid type parameter has no foreign-representation constraint evidence.
    UnprovenRigidParameter { declaration: DeclRef },
    /// The resolved concrete type is outside the admitted foreign object set.
    NotRepresentable,
}

/// The source-visible transfer contract of one callable parameter.
///
/// Passing mode is part of callable identity rather than a property inferred
/// from an argument expression. `Value` is source-implicit, while `Inout`
/// requires exact markers at both the declaration and every direct call. The
/// enum deliberately contains only the executable subset; later ownership
/// modes must extend this canonical contract instead of being represented as
/// ad-hoc syntax flags.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ParameterPassingMode {
    /// Transfers one ordinary value into the callee.
    Value,
    /// Grants one synchronous, exclusive read-write access to a caller place.
    Inout,
}

/// One canonical parameter slot shared by callable and function-type identity.
///
/// External labels, passing modes, and checked types participate in identity;
/// internal names and source spans do not. Declaration specialization and
/// function-type normalization therefore preserve `external_label` and
/// `passing_mode` exactly while substituting only `checked_type`.
///
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct CallableParameterSignature {
    external_label: Option<String>,
    passing_mode: ParameterPassingMode,
    checked_type: CheckedTypeTerm,
}

impl CallableParameterSignature {
    /// Builds one canonical parameter from its identity-bearing components.
    ///
    pub(crate) fn new(
        external_label: Option<String>,
        passing_mode: ParameterPassingMode,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            external_label,
            passing_mode,
            checked_type,
        }
    }

    /// Builds an unlabeled parameter for a compiler-provided callable.
    ///
    pub(crate) fn unlabeled(checked_type: CheckedTypeTerm) -> Self {
        Self::new(None, ParameterPassingMode::Value, checked_type)
    }

    /// Returns the external label spelling that a call must match.
    ///
    pub fn external_label(&self) -> Option<&str> {
        self.external_label.as_deref()
    }

    /// Returns the identity-bearing transfer contract of this parameter.
    ///
    pub fn passing_mode(&self) -> ParameterPassingMode {
        self.passing_mode
    }

    /// Returns the canonical checked parameter type.
    ///
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Canonical effects that govern where and how a callable may be invoked.
///
/// Effects participate in callable and structural function-type identity. The
/// representation is deliberately a value rather than a source token: syntax
/// records where an effect was written, while semantic consumers compare this
/// canonical contract. Keeping construction behind named constants also leaves
/// room for the effect vocabulary to grow without exposing representation bits
/// as a public language model.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CallableEffects {
    requires_unsafe_authorization: bool,
}

impl CallableEffects {
    /// The ordinary effect contract, which requires no explicit authorization.
    pub const SAFE: Self = Self {
        requires_unsafe_authorization: false,
    };

    /// A callable contract that requires an explicit `unsafe` call marker.
    pub const UNSAFE: Self = Self {
        requires_unsafe_authorization: true,
    };

    /// Reports whether calls require an explicit `unsafe` authorization marker.
    pub const fn requires_unsafe_authorization(self) -> bool {
        self.requires_unsafe_authorization
    }
}

/// Identity-bearing structure of one canonical function type.
///
/// Parameter order, optional external labels, parameter types, and the result
/// type all participate in structural identity, as do the effects governing
/// invocation. Internal binding names and source locations belong to
/// declarations rather than function types and are therefore absent. The
/// contained checked types may themselves denote function types, which makes
/// this descriptor the recursive semantic form for `Func (...) -> Result`.
///
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct FunctionTypeData {
    parameters: Box<[CallableParameterSignature]>,
    effects: CallableEffects,
    result_type: CheckedTypeTerm,
}

impl FunctionTypeData {
    fn new(
        parameters: impl Into<Box<[CallableParameterSignature]>>,
        effects: CallableEffects,
        result_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            parameters: parameters.into(),
            effects,
            result_type,
        }
    }

    /// Returns the ordered, label-bearing parameter types.
    ///
    pub fn parameters(&self) -> &[CallableParameterSignature] {
        &self.parameters
    }

    /// Returns the canonical invocation effects carried by this function type.
    pub fn effects(&self) -> CallableEffects {
        self.effects
    }

    /// Returns the function's result type.
    ///
    pub fn result_type(&self) -> CheckedTypeTerm {
        self.result_type
    }
}

/// Identity-bearing structure of one canonical nonempty tuple type.
///
/// A tuple is a structural product: arity, element order, and every element
/// type participate in identity. Element labels, declarations, and physical
/// layout are absent because none of them belong to the language-level tuple
/// type. The empty product is excluded from this representation and denotes
/// the built-in Unit type directly.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct TupleTypeData {
    elements: Box<[CheckedTypeTerm]>,
}

impl TupleTypeData {
    fn new(elements: impl Into<Box<[CheckedTypeTerm]>>) -> Self {
        let elements = elements.into();
        debug_assert!(
            !elements.is_empty(),
            "the empty product canonicalizes before tuple data is created"
        );
        Self { elements }
    }

    /// Returns the ordered element types that determine tuple identity.
    pub fn elements(&self) -> &[CheckedTypeTerm] {
        &self.elements
    }
}

/// Reports a type handle presented to a store with a different owner.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ForeignTypeID {
    type_id: TypeID,
}

impl ForeignTypeID {
    /// Returns the handle that failed the ownership check.
    pub fn type_id(self) -> TypeID {
        self.type_id
    }
}

impl fmt::Display for ForeignTypeID {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("semantic type belongs to another checked program")
    }
}

impl Error for ForeignTypeID {}

/// Reports exhaustion of the finite integer representation for universe levels.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UniverseLevelOverflow {
    level: UniverseLevel,
}

impl UniverseLevelOverflow {
    /// Returns the greatest level whose successor was requested.
    pub fn level(self) -> UniverseLevel {
        self.level
    }
}

impl fmt::Display for UniverseLevelOverflow {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "universe level {} has no representable successor",
            self.level.value()
        )
    }
}

impl Error for UniverseLevelOverflow {}

/// Failure to form or inspect a checked type term within one type store.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypeStoreError {
    /// The term contains a type identity from another checked program.
    ForeignTypeID(ForeignTypeID),
    /// The term names a rigid declaration from another checked program.
    ForeignRigidDeclaration { declaration: DeclRef },
    /// One tuple element belongs to this program but is not a data type.
    TupleElementIsNotDataType {
        /// The zero-based position of the invalid element.
        ordinal: usize,
        /// The checked type rejected at that position.
        element_type: Box<CheckedTypeTerm>,
    },
    /// The fixed-array element belongs to this program but is not runtime data.
    ArrayElementIsNotDataType {
        /// The checked type rejected as the element.
        element_type: Box<CheckedTypeTerm>,
    },
    /// The universe tower exceeded its finite level representation.
    UniverseLevelOverflow(UniverseLevelOverflow),
}

impl fmt::Display for TypeStoreError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignTypeID(error) => error.fmt(formatter),
            Self::ForeignRigidDeclaration { .. } => {
                formatter.write_str("rigid declaration belongs to another checked program")
            }
            Self::TupleElementIsNotDataType { ordinal, .. } => {
                write!(formatter, "tuple element {ordinal} is not a data type")
            }
            Self::ArrayElementIsNotDataType { .. } => {
                formatter.write_str("fixed-array element is not a data type")
            }
            Self::UniverseLevelOverflow(error) => error.fmt(formatter),
        }
    }
}

impl Error for TypeStoreError {}

impl From<ForeignTypeID> for TypeStoreError {
    fn from(error: ForeignTypeID) -> Self {
        Self::ForeignTypeID(error)
    }
}

impl From<UniverseLevelOverflow> for TypeStoreError {
    fn from(error: UniverseLevelOverflow) -> Self {
        Self::UniverseLevelOverflow(error)
    }
}

/// Failure to establish that a compile-time term denotes a semantic type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypeProjectionError {
    /// The term contains a type identity from another checked program.
    ForeignTypeID(ForeignTypeID),
    /// The term names a rigid declaration from another checked program.
    ForeignRigidDeclaration { declaration: DeclRef },
    /// Poison was incorrectly presented as a concrete type value.
    PoisonedConcreteType,
    /// The compile-time term is not known to denote a type.
    NotAType,
}

impl fmt::Display for TypeProjectionError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignTypeID(error) => error.fmt(formatter),
            Self::ForeignRigidDeclaration { .. } => {
                formatter.write_str("rigid declaration belongs to another checked program")
            }
            Self::PoisonedConcreteType => {
                formatter.write_str("poisoned type knowledge is not a concrete value")
            }
            Self::NotAType => formatter.write_str("compile-time term does not denote a type"),
        }
    }
}

impl Error for TypeProjectionError {}

/// Evidence that two checked type terms denote the identical semantic type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypeIdentityWitness {
    type_term: CheckedTypeTerm,
}

impl TypeIdentityWitness {
    /// Returns the type term shared by both sides of the identity judgment.
    pub fn type_term(self) -> CheckedTypeTerm {
        self.type_term
    }
}

/// Evidence for one proper, representation-preserving subtype relationship.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TrueSubtypeWitness {
    subtype: CheckedTypeTerm,
    supertype: CheckedTypeTerm,
}

impl TrueSubtypeWitness {
    /// Returns the properly included source type.
    pub fn subtype(self) -> CheckedTypeTerm {
        self.subtype
    }

    /// Returns the destination type whose values include the source values.
    pub fn supertype(self) -> CheckedTypeTerm {
        self.supertype
    }
}

/// The result of comparing two types under the true-subtyping relation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TrueSubtypeRelation {
    /// Both terms denote the same type; no proper-subtype evidence is needed.
    Identity(TypeIdentityWitness),
    /// The first term denotes a proper true subtype of the second.
    ProperSubtype(TrueSubtypeWitness),
    /// Neither identity nor a supported true-subtype relationship holds.
    Unrelated,
    /// An earlier diagnostic poisoned at least one side of the judgment.
    Poisoned,
}

/// Canonical type knowledge owned by one checked semantic program.
///
/// Most construction happens while the semantic checker exclusively owns the
/// store. Structural function and tuple formation can also discover a
/// specialized type through a shared [`TypeStore`] reference. `TypeInterner`
/// therefore uses interior mutability for canonicalization caches only. This
/// does not mutate source declarations or publish semantic facts, and every
/// inserted entry is fully immutable once constructed.
///
/// Speculative clients must nevertheless use the read-only `find_*` operations:
/// even cache-only insertion gives a rejected candidate observable canonical
/// identity. The interning operations are reserved for durable checking and
/// the selected-candidate materialization seam.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypeStore {
    program: SemanticProgramID,
    interner: RefCell<TypeInterner>,
    rigid_parameter_names: HashMap<DeclRef, String>,
    struct_type_terms: HashMap<StructTypeData, CompileTimeTerm>,
    struct_types_by_term: HashMap<CompileTimeTerm, StructTypeData>,
    struct_types_by_normal_form: HashMap<CompileTimeNormalForm, StructTypeData>,
    struct_type_names: HashMap<StructTypeData, CanonicalTypeName>,
    enum_type_terms: HashMap<EnumTypeData, CompileTimeTerm>,
    enum_types_by_term: HashMap<CompileTimeTerm, EnumTypeData>,
    enum_types_by_normal_form: HashMap<CompileTimeNormalForm, EnumTypeData>,
    enum_type_names: HashMap<EnumTypeData, CanonicalTypeName>,
    array_types_by_term: HashMap<CompileTimeTerm, ArrayTypeID>,
    array_types_by_normal_form: HashMap<CompileTimeNormalForm, ArrayTypeID>,
}

/// Mutually indexed storage for canonical type identities and descriptors.
///
/// Recursive structural descriptors have dedicated arenas so [`TypeData`]
/// stays small and copyable. The outer type interner still supplies the unique
/// `TypeID` for each descriptor handle; paired reverse maps make repeated
/// construction idempotent at both layers.
///
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct TypeInterner {
    data: Vec<TypeData>,
    addresses: HashMap<TypeData, usize>,
    function_types: Vec<FunctionTypeData>,
    function_type_addresses: HashMap<FunctionTypeData, FunctionTypeID>,
    tuple_types: Vec<TupleTypeData>,
    tuple_type_addresses: HashMap<TupleTypeData, TupleTypeID>,
    array_types: Vec<ArrayTypeData>,
    array_type_addresses: HashMap<ArrayTypeData, ArrayTypeID>,
}

impl TypeStore {
    pub(crate) fn new(program: SemanticProgramID) -> Self {
        Self {
            program,
            interner: RefCell::new(TypeInterner::default()),
            rigid_parameter_names: HashMap::new(),
            struct_type_terms: HashMap::new(),
            struct_types_by_term: HashMap::new(),
            struct_types_by_normal_form: HashMap::new(),
            struct_type_names: HashMap::new(),
            enum_type_terms: HashMap::new(),
            enum_types_by_term: HashMap::new(),
            enum_types_by_normal_form: HashMap::new(),
            enum_type_names: HashMap::new(),
            array_types_by_term: HashMap::new(),
            array_types_by_normal_form: HashMap::new(),
        }
    }

    /// Returns whether this canonical type store belongs to the given semantic revision.
    pub(crate) fn belongs_to_program(&self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the poisoned checked type term for this program.
    pub fn error(&self) -> CheckedTypeTerm {
        let error_type_id = self.type_id(TypeAddress::Error);
        let recovery_type_id = self.type_classifier().type_id();

        CheckedTypeTerm::new(
            CompileTimeTerm::Error {
                type_id: recovery_type_id,
            },
            error_type_id,
        )
    }

    /// Returns the built-in `Type` classifier as a checked type term.
    pub fn type_classifier(&self) -> CheckedTypeTerm {
        self.checked_builtin_type(BuiltinType::Type)
    }

    /// Returns the kernel-only classifier for protocol propositions.
    pub fn protocol_classifier(&self) -> CheckedTypeTerm {
        self.checked_builtin_type(BuiltinType::Protocol)
    }

    /// Returns the built-in `Unit` type as a checked type term.
    pub fn unit(&self) -> CheckedTypeTerm {
        self.checked_builtin_type(BuiltinType::Unit)
    }

    /// Returns the built-in `Bool` type as a checked type term.
    pub fn bool_type(&self) -> CheckedTypeTerm {
        self.checked_builtin_type(BuiltinType::Bool)
    }

    /// Returns the built-in `Int` type as a checked type term.
    pub fn int(&self) -> CheckedTypeTerm {
        self.checked_builtin_type(BuiltinType::Int)
    }

    /// Returns the built-in `Int32` type as a checked type term.
    pub fn int32(&self) -> CheckedTypeTerm {
        self.checked_builtin_type(BuiltinType::Int32)
    }

    /// Returns the canonical authenticated `Core.Byte` type, when interned.
    ///
    /// Only Core-role binding may create this identity. Later consumers use
    /// this read-only projection instead of inferring Byte from a spelling.
    pub fn core_byte(&self) -> Option<CheckedTypeTerm> {
        let interner = self.interner.borrow();
        let index = *interner.addresses.get(&TypeData::CoreByte)?;
        Some(self.checked_type(self.type_id(TypeAddress::Interned(index))))
    }

    /// Returns the canonical authenticated `Core.String` type, when interned.
    pub fn core_string(&self) -> Option<CheckedTypeTerm> {
        let interner = self.interner.borrow();
        let index = *interner.addresses.get(&TypeData::CoreString)?;
        Some(self.checked_type(self.type_id(TypeAddress::Interned(index))))
    }

    /// Returns one concrete signed 32-bit integer owned by this program.
    ///
    /// Concrete primitive values retain their semantic type identity so that
    /// normalization can reject values copied across checked-program owners and
    /// can distinguish future integer widths without consulting source syntax.
    pub fn int32_value(&self, value: i32) -> ConcreteValue {
        ConcreteValue::signed_integer_32(self.int32().type_id(), value)
    }

    /// Returns one concrete target-selected Lace `Int`, when representable.
    ///
    /// The caller must supply the language layout retained by the checked
    /// target description. The type store contributes only semantic identity;
    /// it must never infer `Int` width from Rust, a foreign ABI, pointers, or a
    /// backend representation.
    pub(crate) fn int_value(
        &self,
        value: i128,
        layout: LaceIntegerLayout,
    ) -> Option<ConcreteValue> {
        layout
            .contains_i128(value)
            .then(|| ConcreteValue::signed_integer(self.int().type_id(), layout.bit_width(), value))
    }

    /// Returns one finitely represented universe as a checked type term.
    pub fn universe(&self, level: UniverseLevel) -> CheckedTypeTerm {
        self.checked_type(self.type_id(TypeAddress::Universe(level)))
    }

    /// Creates the symbolic type denoted by a proven type-valued binder.
    ///
    /// The caller must first establish that the parameter's declared type
    /// classifies type values. Merely constructing a
    /// [`CompileTimeTerm::RigidParameter`] does not make a value binder into a
    /// type. Repeated calls for the same declaration return the same canonical
    /// semantic type identity.
    pub(crate) fn rigid_parameter_type(
        &mut self,
        declaration: DeclRef,
        source_name: &str,
    ) -> Result<CheckedTypeTerm, TypeProjectionError> {
        self.register_rigid_parameter_name(declaration, source_name)?;

        let type_id = self.intern(TypeData::RigidParameterType(declaration));
        Ok(CheckedTypeTerm::new(
            CompileTimeTerm::RigidParameter(declaration),
            type_id,
        ))
    }

    /// Retains source presentation for one checked rigid value parameter.
    ///
    /// Registration alone does not classify the parameter as a type. Fixed
    /// arrays need this narrower operation because their count may be a rigid
    /// `Int` value whose canonical diagnostic spelling still needs its source
    /// name. [`Self::rigid_parameter_type`] layers type-valued meaning on top
    /// only after its caller has separately proven that classifier.
    pub(crate) fn register_rigid_parameter_name(
        &mut self,
        declaration: DeclRef,
        source_name: &str,
    ) -> Result<(), TypeProjectionError> {
        self.validate_declaration(declaration)
            .map_err(|declaration| TypeProjectionError::ForeignRigidDeclaration { declaration })?;

        match self.rigid_parameter_names.entry(declaration) {
            std::collections::hash_map::Entry::Occupied(entry) => {
                debug_assert_eq!(entry.get(), source_name);
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(source_name.to_owned());
            }
        }
        Ok(())
    }

    /// Returns whether a raw type identity belongs to this store's program.
    pub fn owns(&self, type_id: TypeID) -> bool {
        type_id.belongs_to(self.program)
    }

    /// Resolves an owned type identity to its canonical semantic data.
    ///
    /// A foreign identity returns `None`; it is never reinterpreted at an
    /// accidentally matching structural address or arena index.
    pub fn data(&self, type_id: TypeID) -> Option<TypeData> {
        if !self.owns(type_id) {
            return None;
        }

        match type_id.address() {
            TypeAddress::Error => Some(TypeData::Error),
            TypeAddress::Builtin(builtin) => Some(TypeData::Builtin(builtin)),
            TypeAddress::Universe(level) => Some(TypeData::Universe(level)),
            TypeAddress::Interned(index) => self.interner.borrow().data.get(index).copied(),
        }
    }

    /// Canonicalizes one function type from its complete identity.
    ///
    /// Every contained type must belong to this store. Poisoned children
    /// collapse to the store's ordinary error type instead of creating a
    /// composite identity that would preserve already-invalid structure.
    /// Repeating the same ordered labels, checked types, effects, and result
    /// returns the same `TypeID`, including when the request arises during
    /// normalization.
    ///
    pub(crate) fn intern_function_type(
        &self,
        parameters: impl Into<Box<[CallableParameterSignature]>>,
        effects: CallableEffects,
        result_type: CheckedTypeTerm,
    ) -> Result<CheckedTypeTerm, TypeStoreError> {
        let data = FunctionTypeData::new(parameters, effects, result_type);
        for parameter in data.parameters() {
            self.validate_checked_type(parameter.checked_type())?;
        }
        self.validate_checked_type(data.result_type())?;

        if data
            .parameters()
            .iter()
            .any(|parameter| self.is_error(parameter.checked_type()))
            || self.is_error(data.result_type())
        {
            return Ok(self.error());
        }

        let function_type = {
            let mut interner = self.interner.borrow_mut();
            if let Some(function_type) = interner.function_type_addresses.get(&data) {
                *function_type
            } else {
                let function_type =
                    FunctionTypeID::new(self.program, interner.function_types.len());
                interner.function_types.push(data.clone());
                interner.function_type_addresses.insert(data, function_type);
                function_type
            }
        };
        let type_id = self.intern(TypeData::Function(function_type));

        Ok(self.checked_type(type_id))
    }

    /// Finds an already-canonical function type without extending the interner.
    ///
    /// Speculative callable preparation uses this projection after recursively
    /// normalizing a generic signature. A miss is a healthy pending structural
    /// type, not permission to populate the interior-mutable cache before
    /// overload selection.
    pub(crate) fn find_function_type(
        &self,
        parameters: impl Into<Box<[CallableParameterSignature]>>,
        effects: CallableEffects,
        result_type: CheckedTypeTerm,
    ) -> Option<CheckedTypeTerm> {
        let data = FunctionTypeData::new(parameters, effects, result_type);
        let interner = self.interner.borrow();
        let function_type = *interner.function_type_addresses.get(&data)?;
        let index = *interner.addresses.get(&TypeData::Function(function_type))?;
        Some(self.checked_type(self.type_id(TypeAddress::Interned(index))))
    }

    /// Canonicalizes one structural tuple from its ordered element types.
    ///
    /// Empty input returns the exact built-in Unit type instead of allocating a
    /// second representation for the empty product. Every child is validated
    /// against this store before semantic classification, so a foreign handle
    /// can never be reinterpreted through an accidentally matching arena
    /// index. Poisoned input then collapses to the ordinary error type to avoid
    /// retaining invalid structure. Every remaining element must be a data
    /// type; successful repeated requests for the same ordered sequence return
    /// the same canonical identity.
    pub fn intern_tuple_type(
        &self,
        elements: impl Into<Box<[CheckedTypeTerm]>>,
    ) -> Result<CheckedTypeTerm, TypeStoreError> {
        let elements = elements.into();
        for element in &elements {
            self.validate_checked_type(*element)?;
        }

        if elements.is_empty() {
            return Ok(self.unit());
        }
        if elements.iter().any(|element| self.is_error(*element)) {
            return Ok(self.error());
        }
        if let Some((ordinal, element_type)) = elements
            .iter()
            .copied()
            .enumerate()
            .find(|(_, element)| !self.is_data_type(*element))
        {
            return Err(TypeStoreError::TupleElementIsNotDataType {
                ordinal,
                element_type: Box::new(element_type),
            });
        }

        let data = TupleTypeData::new(elements);
        let tuple_type = {
            let mut interner = self.interner.borrow_mut();
            if let Some(tuple_type) = interner.tuple_type_addresses.get(&data) {
                *tuple_type
            } else {
                let tuple_type = TupleTypeID::new(self.program, interner.tuple_types.len());
                interner.tuple_types.push(data.clone());
                interner.tuple_type_addresses.insert(data, tuple_type);
                tuple_type
            }
        };
        let type_id = self.intern(TypeData::Tuple(tuple_type));

        Ok(self.checked_type(type_id))
    }

    /// Finds an already-canonical tuple type without extending the interner.
    ///
    /// Unit is the canonical empty tuple and therefore succeeds without an
    /// interner lookup. Nonempty misses remain pending until the selected
    /// callable crosses its commit boundary.
    pub(crate) fn find_tuple_type(
        &self,
        elements: impl Into<Box<[CheckedTypeTerm]>>,
    ) -> Option<CheckedTypeTerm> {
        let elements = elements.into();
        if elements.is_empty() {
            return Some(self.unit());
        }

        let data = TupleTypeData::new(elements);
        let interner = self.interner.borrow();
        let tuple_type = *interner.tuple_type_addresses.get(&data)?;
        let index = *interner.addresses.get(&TypeData::Tuple(tuple_type))?;
        Some(self.checked_type(self.type_id(TypeAddress::Interned(index))))
    }

    /// Canonicalizes one selected type of a nominal struct declaration.
    ///
    /// The source identity owns the field vocabulary, while the selected inner
    /// declaration reference carries generic substitutions. The sealed
    /// selection also carries the exact canonical generic application, from
    /// which this operation constructs the symbolic compile-time term. A
    /// non-generic struct instead receives the ordinary concrete type-value
    /// term.
    ///
    /// Presentation is deliberately opaque at this boundary. The semantic
    /// nominal presenter derives `canonical_name` from declaration/module
    /// identity and canonical arguments before interning begins. Repeating one
    /// application must provide that same name; a mismatch is a compiler
    /// invariant violation rather than a first-demand tie breaker.
    ///
    pub(crate) fn intern_struct_type(
        &mut self,
        selection: StructTypeSelection,
        canonical_name: CanonicalTypeName,
        terms: &mut CompileTimeTermStore,
    ) -> CheckedTypeTerm {
        let structure = selection.structure();
        let declaration = selection.declaration();
        assert!(
            structure.belongs_to(self.program),
            "a nominal struct type must share its type store's semantic owner"
        );
        self.validate_declaration(declaration)
            .expect("a nominal struct application requires a same-program declaration reference");

        let data = StructTypeData::new(structure, declaration);
        let type_id = self.intern(TypeData::Struct(data));
        let application_normal_form = selection.application().map(|application| {
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration: application.generic(),
                arguments: application.arguments().into(),
            })
        });
        let term = application_normal_form
            .as_ref()
            .map(|normal| {
                terms
                    .intern_normal_form(normal)
                    .expect("a declaration-sealed struct application forms a valid term DAG")
            })
            .unwrap_or_else(|| CompileTimeTerm::Concrete(ConcreteValue::type_value(type_id)));
        let canonical_term = *self.struct_type_terms.entry(data).or_insert(term);
        match self.struct_types_by_term.entry(canonical_term) {
            Entry::Occupied(existing) => assert_eq!(
                *existing.get(),
                data,
                "one canonical applied-type term cannot denote two nominal applications"
            ),
            Entry::Vacant(entry) => {
                entry.insert(data);
            }
        }
        if let Some(normal) = application_normal_form {
            match self.struct_types_by_normal_form.entry(normal) {
                Entry::Occupied(existing) => assert_eq!(
                    *existing.get(),
                    data,
                    "one canonical normal form cannot denote two nominal applications"
                ),
                Entry::Vacant(entry) => {
                    entry.insert(data);
                }
            }
        }
        match self.struct_type_names.entry(data) {
            Entry::Occupied(existing) => assert_eq!(
                existing.get(),
                &canonical_name,
                "one nominal struct application cannot acquire two canonical names",
            ),
            Entry::Vacant(entry) => {
                entry.insert(canonical_name);
            }
        }
        CheckedTypeTerm::new(canonical_term, type_id)
    }

    /// Resolves a previously registered nominal application by exact selection.
    ///
    /// Declaration lookup and generic specialization establish the selected
    /// inner `DeclRef`; this operation recovers the canonical checked term
    /// without searching by source spelling or reconstructing arguments.
    pub fn struct_type_for_declaration(
        &self,
        structure: StructID,
        declaration: DeclRef,
    ) -> Option<CheckedTypeTerm> {
        let data = StructTypeData::new(structure, declaration);
        let type_id = self
            .interner
            .borrow()
            .addresses
            .get(&TypeData::Struct(data))
            .copied()
            .map(|index| self.type_id(TypeAddress::Interned(index)))?;
        let term = *self.struct_type_terms.get(&data)?;
        Some(CheckedTypeTerm::new(term, type_id))
    }

    /// Canonicalizes one selected type of a nominal enum declaration.
    ///
    /// Generic selections receive the symbolic specialization term proven by
    /// their declaration environment. Direct enums retain the ordinary
    /// concrete type-value term. Both forms reuse the source enum's cases.
    pub(crate) fn intern_enum_type(
        &mut self,
        selection: EnumTypeSelection,
        canonical_name: CanonicalTypeName,
        terms: &mut CompileTimeTermStore,
    ) -> CheckedTypeTerm {
        let enumeration = selection.enum_id();
        let declaration = selection.declaration();
        assert!(
            enumeration.belongs_to(self.program),
            "a nominal enum type must share its type store's semantic owner"
        );
        self.validate_declaration(declaration)
            .expect("a nominal enum requires a same-program declaration reference");

        let data = EnumTypeData::new(enumeration, declaration);
        let type_id = self.intern(TypeData::Enum(data));
        let application_normal_form = selection.application().map(|application| {
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration: application.generic(),
                arguments: application.arguments().into(),
            })
        });
        let term = application_normal_form
            .as_ref()
            .map(|normal| {
                terms
                    .intern_normal_form(normal)
                    .expect("a declaration-sealed enum application forms a valid term DAG")
            })
            .unwrap_or_else(|| CompileTimeTerm::Concrete(ConcreteValue::type_value(type_id)));
        let canonical_term = *self.enum_type_terms.entry(data).or_insert(term);
        match self.enum_types_by_term.entry(canonical_term) {
            Entry::Occupied(existing) => assert_eq!(
                *existing.get(),
                data,
                "one canonical applied-type term cannot denote two enum applications",
            ),
            Entry::Vacant(entry) => {
                entry.insert(data);
            }
        }
        if let Some(normal) = application_normal_form {
            match self.enum_types_by_normal_form.entry(normal) {
                Entry::Occupied(existing) => assert_eq!(
                    *existing.get(),
                    data,
                    "one canonical normal form cannot denote two enum applications",
                ),
                Entry::Vacant(entry) => {
                    entry.insert(data);
                }
            }
        }
        match self.enum_type_names.entry(data) {
            Entry::Occupied(existing) => assert_eq!(
                existing.get(),
                &canonical_name,
                "one nominal enum type cannot acquire two canonical names",
            ),
            Entry::Vacant(entry) => {
                entry.insert(canonical_name);
            }
        }
        CheckedTypeTerm::new(canonical_term, type_id)
    }

    /// Resolves one already-registered enum type by exact declaration.
    pub fn enum_type_for_declaration(
        &self,
        enumeration: EnumID,
        declaration: DeclRef,
    ) -> Option<CheckedTypeTerm> {
        let data = EnumTypeData::new(enumeration, declaration);
        let index = *self
            .interner
            .borrow()
            .addresses
            .get(&TypeData::Enum(data))?;
        let term = *self.enum_type_terms.get(&data)?;
        Some(CheckedTypeTerm::new(
            term,
            self.type_id(TypeAddress::Interned(index)),
        ))
    }

    /// Projects an already-normalized type value to its canonical checked type.
    ///
    /// Concrete type values carry their semantic identity directly. Structural
    /// and nominal applications use the reverse maps populated when they were
    /// interned. A non-type value, rigid value parameter, unknown application,
    /// or foreign identity returns `None`; this operation never extends the
    /// store. Speculative checking and downstream representation-readiness
    /// analysis can therefore inspect normalized arguments without repeating
    /// elaboration.
    pub fn project_type_normal_form(
        &self,
        normal: &CompileTimeNormalForm,
    ) -> Option<CheckedTypeTerm> {
        if let CompileTimeNormalForm::Concrete(value) = normal {
            let type_id = value.as_type_value()?;
            self.data(type_id)?;
            return Some(CheckedTypeTerm::new(
                CompileTimeTerm::Concrete(*value),
                type_id,
            ));
        }
        if let Some(array) = self.array_types_by_normal_form.get(normal).copied() {
            let index = *self
                .interner
                .borrow()
                .addresses
                .get(&TypeData::Array(array))?;
            let term = self
                .array_types_by_term
                .iter()
                .find_map(|(term, candidate)| (*candidate == array).then_some(*term))?;
            return Some(CheckedTypeTerm::new(
                term,
                self.type_id(TypeAddress::Interned(index)),
            ));
        }
        if let Some(data) = self.struct_types_by_normal_form.get(normal).copied() {
            let index = *self
                .interner
                .borrow()
                .addresses
                .get(&TypeData::Struct(data))?;
            let term = *self.struct_type_terms.get(&data)?;
            return Some(CheckedTypeTerm::new(
                term,
                self.type_id(TypeAddress::Interned(index)),
            ));
        }
        let data = *self.enum_types_by_normal_form.get(normal)?;
        let index = *self
            .interner
            .borrow()
            .addresses
            .get(&TypeData::Enum(data))?;
        let term = *self.enum_type_terms.get(&data)?;
        Some(CheckedTypeTerm::new(
            term,
            self.type_id(TypeAddress::Interned(index)),
        ))
    }

    /// Creates a direct nominal type for store/struct representation tests.
    #[cfg(test)]
    pub(crate) fn intern_test_struct_type(
        &mut self,
        structure: StructID,
        declaration: DeclRef,
        source_name: &str,
    ) -> CheckedTypeTerm {
        let mut terms = CompileTimeTermStore::new();
        self.intern_struct_type(
            StructTypeSelection::for_test(structure, declaration),
            CanonicalTypeName::for_test(source_name),
            &mut terms,
        )
    }

    /// Returns an owned snapshot of one canonical function-type descriptor.
    ///
    /// `None` means the checked term is foreign, poisoned, or denotes another
    /// kind of type. Returning a snapshot prevents the interner's cache-only
    /// interior mutability from exposing unstable borrows to semantic clients.
    ///
    pub fn function_type_data(&self, type_term: CheckedTypeTerm) -> Option<FunctionTypeData> {
        if type_term.contains_error() {
            return None;
        }
        let TypeData::Function(function_type) = self.data(type_term.type_id())? else {
            return None;
        };

        self.function_type(function_type)
    }

    /// Resolves an owner-qualified descriptor handle to canonical structure.
    ///
    /// This lower-level accessor supports representations that have already
    /// inspected [`TypeData`] and therefore hold the descriptor handle rather
    /// than a complete checked type term. Foreign or unknown handles return
    /// `None`; callers never receive an arena index they could reinterpret.
    ///
    pub fn function_type(&self, function_type: FunctionTypeID) -> Option<FunctionTypeData> {
        if !function_type.belongs_to(self.program) {
            return None;
        }

        self.interner
            .borrow()
            .function_types
            .get(function_type.index())
            .cloned()
    }

    /// Returns an owned snapshot of one canonical tuple descriptor.
    ///
    /// `None` means the checked term is foreign, poisoned, Unit, or denotes
    /// another kind of type. The empty product intentionally follows the Unit
    /// path rather than presenting an empty tuple descriptor.
    pub fn tuple_type_data(&self, type_term: CheckedTypeTerm) -> Option<TupleTypeData> {
        if type_term.contains_error() {
            return None;
        }
        let TypeData::Tuple(tuple_type) = self.data(type_term.type_id())? else {
            return None;
        };

        self.tuple_type(tuple_type)
    }

    /// Returns an owned snapshot of one canonical fixed-array descriptor.
    ///
    /// The complete checked term, rather than a raw descriptor handle, is the
    /// public query boundary so callers cannot combine an Array identity from
    /// one semantic program with another program's type store. `None` denotes
    /// poison, a foreign term, or any non-Array type.
    pub fn array_type_data(&self, type_term: CheckedTypeTerm) -> Option<ArrayTypeData> {
        if type_term.contains_error() {
            return None;
        }
        let TypeData::Array(array_type) = self.data(type_term.type_id())? else {
            return None;
        };

        self.array_type(array_type)
    }

    /// Resolves an owner-qualified tuple handle to its immutable structure.
    ///
    /// Returning a snapshot keeps cache-only interior mutability private and
    /// lets callers recurse through element types without retaining an arena
    /// borrow. Foreign or unknown handles return `None`.
    pub fn tuple_type(&self, tuple_type: TupleTypeID) -> Option<TupleTypeData> {
        if !tuple_type.belongs_to(self.program) {
            return None;
        }

        self.interner
            .borrow()
            .tuple_types
            .get(tuple_type.index())
            .cloned()
    }

    /// Canonicalizes one authenticated fixed-array application.
    ///
    /// The caller has already established the exact Core constructor identity
    /// and count category. This boundary validates program ownership and the
    /// element's data-type contract, then interns only normalized structural
    /// meaning. The source constructor remains in the reified compile-time term
    /// so normalization can substitute rigid arguments without treating Array
    /// as nominal or constructible.
    pub(crate) fn intern_array_type(
        &mut self,
        constructor: CoreArrayConstructorID,
        count: CompileTimeNormalForm,
        element: CheckedTypeTerm,
        terms: &mut CompileTimeTermStore,
    ) -> Result<CheckedTypeTerm, TypeStoreError> {
        if !constructor.belongs_to_program(self.program) {
            return Err(TypeStoreError::ForeignRigidDeclaration {
                declaration: constructor.declaration(),
            });
        }
        let constructor = constructor.declaration();
        self.validate_declaration(constructor)
            .map_err(|declaration| TypeStoreError::ForeignRigidDeclaration { declaration })?;
        self.validate_checked_type(element)?;
        if !self.is_data_type(element) {
            return Err(TypeStoreError::ArrayElementIsNotDataType {
                element_type: Box::new(element),
            });
        }

        let data = ArrayTypeData::new(count.clone(), element);
        let array = {
            let mut interner = self.interner.borrow_mut();
            if let Some(array) = interner.array_type_addresses.get(&data) {
                *array
            } else {
                let array = ArrayTypeID::new(self.program, interner.array_types.len());
                interner.array_types.push(data);
                interner
                    .array_type_addresses
                    .insert(ArrayTypeData::new(count.clone(), element), array);
                array
            }
        };
        let type_id = self.intern(TypeData::Array(array));
        let count_term = terms
            .intern_normal_form(&count)
            .expect("a checked array count forms a valid compile-time term");
        let term = terms
            .specialization(constructor, [count_term, element.as_compile_time_term()])
            .expect("an authenticated Array application has fixed arity");
        let normal = CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration: constructor,
            arguments: [
                count,
                self.normal_form_for_registered_type(element)
                    .expect("a checked array element retains canonical normal form"),
            ]
            .into(),
        });
        match self.array_types_by_term.entry(term) {
            Entry::Occupied(existing) => assert_eq!(*existing.get(), array),
            Entry::Vacant(entry) => {
                entry.insert(array);
            }
        }
        match self.array_types_by_normal_form.entry(normal) {
            Entry::Occupied(existing) => assert_eq!(*existing.get(), array),
            Entry::Vacant(entry) => {
                entry.insert(array);
            }
        }

        Ok(CheckedTypeTerm::new(term, type_id))
    }

    /// Resolves one owner-qualified fixed-array descriptor.
    pub fn array_type(&self, array: ArrayTypeID) -> Option<ArrayTypeData> {
        if !array.belongs_to(self.program) {
            return None;
        }
        self.interner
            .borrow()
            .array_types
            .get(array.index())
            .cloned()
    }

    /// Recovers the authenticated constructor that formed one checked array.
    ///
    /// Array descriptors intentionally contain only structural meaning. The
    /// exact Core provenance remains in the registered specialization normal
    /// form, where this read-only query can recover it without manufacturing
    /// authority from a declaration name. Callable specialization uses this
    /// proof when a selected substitution needs to publish a new closed array.
    pub(crate) fn array_constructor(
        &self,
        checked: CheckedTypeTerm,
    ) -> Option<CoreArrayConstructorID> {
        let TypeData::Array(expected_array) = self.data(checked.type_id())? else {
            return None;
        };
        let normal = self.normal_form_for_registered_type(checked)?;
        let CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
            declaration,
            arguments,
        }) = normal
        else {
            return None;
        };
        if arguments.len() != 2
            || self
                .array_types_by_normal_form
                .get(&CompileTimeNormalForm::Neutral(
                    NeutralCompileTimeTerm::Specialization {
                        declaration,
                        arguments,
                    },
                ))
                != Some(&expected_array)
        {
            return None;
        }
        Some(CoreArrayConstructorID::new(declaration))
    }

    fn normal_form_for_registered_type(
        &self,
        checked: CheckedTypeTerm,
    ) -> Option<CompileTimeNormalForm> {
        match checked.as_compile_time_term() {
            CompileTimeTerm::Concrete(value) => Some(CompileTimeNormalForm::Concrete(value)),
            CompileTimeTerm::RigidParameter(declaration) => Some(CompileTimeNormalForm::Neutral(
                NeutralCompileTimeTerm::RigidParameter(declaration),
            )),
            term @ CompileTimeTerm::Compound(_) => self
                .array_types_by_term
                .get(&term)
                .and_then(|array| {
                    self.array_types_by_normal_form
                        .iter()
                        .find_map(|(normal, candidate)| {
                            (*candidate == *array).then(|| normal.clone())
                        })
                })
                .or_else(|| {
                    self.struct_types_by_term.get(&term).and_then(|structure| {
                        self.struct_types_by_normal_form
                            .iter()
                            .find_map(|(normal, candidate)| {
                                (*candidate == *structure).then(|| normal.clone())
                            })
                    })
                })
                .or_else(|| {
                    self.enum_types_by_term.get(&term).and_then(|enumeration| {
                        self.enum_types_by_normal_form
                            .iter()
                            .find_map(|(normal, candidate)| {
                                (*candidate == *enumeration).then(|| normal.clone())
                            })
                    })
                }),
            CompileTimeTerm::Error { type_id } => Some(CompileTimeNormalForm::Poisoned { type_id }),
        }
    }

    /// Returns whether a checked term denotes a canonical function type.
    ///
    pub fn is_function_type(&self, type_term: CheckedTypeTerm) -> bool {
        self.function_type_data(type_term).is_some()
    }

    /// Returns whether a checked term denotes this compiler-known type.
    pub fn is_builtin(&self, type_term: CheckedTypeTerm, builtin: BuiltinType) -> bool {
        !type_term.contains_error()
            && self.data(type_term.type_id()) == Some(TypeData::Builtin(builtin))
    }

    /// Returns whether a checked type term contains poisoned type knowledge.
    pub fn is_error(&self, type_term: CheckedTypeTerm) -> bool {
        type_term.contains_error() || self.data(type_term.type_id()) == Some(TypeData::Error)
    }

    /// Returns whether this semantic type describes values that may be stored in a place.
    ///
    /// Data-ness is a property of the denoted type, not of place access. The
    /// bootstrap scalar types, structural tuples and fixed arrays, nominal
    /// structs and enums, authenticated target carriers, and a rigid parameter
    /// proven to denote a type are data types. Function values do not enter
    /// this storage-capable set until the prototype has a first-class
    /// representation. Classifiers, universes, and protocol propositions
    /// instead describe compile-time or evidence terms and cannot become a
    /// local's stored type merely by appearing in a binding initializer.
    ///
    pub fn is_data_type(&self, type_term: CheckedTypeTerm) -> bool {
        if type_term.contains_error() {
            return false;
        }

        matches!(
            self.data(type_term.type_id()),
            Some(
                TypeData::Builtin(
                    BuiltinType::Unit | BuiltinType::Bool | BuiltinType::Int | BuiltinType::Int32
                ) | TypeData::Tuple(_)
                    | TypeData::Array(_)
                    | TypeData::CoreByte
                    | TypeData::CoreString
                    | TypeData::Struct(_)
                    | TypeData::Enum(_)
                    | TypeData::TargetCarrier(_)
                    | TypeData::TargetPointer(_)
                    | TypeData::RigidParameterType(_)
            )
        )
    }

    /// Formats an owned checked type term for diagnostics and debug dumps.
    pub fn display(&self, type_term: CheckedTypeTerm) -> TypeDisplay<'_> {
        TypeDisplay {
            store: self,
            type_term,
        }
    }

    /// Projects the most specific type of the value denoted by a type term.
    ///
    /// Universe successors are synthesized structurally. `Type` remains
    /// distinct from `Universe(1)` and projects to `Universe(2)`.
    pub fn most_specific_type_of(
        &self,
        type_term: CheckedTypeTerm,
    ) -> Result<CheckedTypeTerm, TypeStoreError> {
        self.validate_checked_type(type_term)?;

        if self.is_error(type_term) {
            return Ok(self.error());
        }

        match self
            .data(type_term.type_id())
            .expect("an owner-validated type should resolve")
        {
            TypeData::Error => Ok(self.error()),
            TypeData::Builtin(BuiltinType::Type | BuiltinType::Protocol) => {
                Ok(self.universe(UniverseLevel::new(2)))
            }
            TypeData::Builtin(
                BuiltinType::Unit | BuiltinType::Bool | BuiltinType::Int | BuiltinType::Int32,
            ) => Ok(self.type_classifier()),
            TypeData::Universe(level) => Ok(self.universe(level.successor()?)),
            TypeData::ProtocolProposition(_) => Ok(self.protocol_classifier()),
            TypeData::Function(_) => Ok(self.type_classifier()),
            TypeData::Tuple(_) => Ok(self.type_classifier()),
            TypeData::Array(_) => Ok(self.type_classifier()),
            TypeData::CoreByte => Ok(self.type_classifier()),
            TypeData::CoreString => Ok(self.type_classifier()),
            TypeData::Struct(_) => Ok(self.type_classifier()),
            TypeData::Enum(_) => Ok(self.type_classifier()),
            TypeData::TargetCarrier(_) => Ok(self.type_classifier()),
            TypeData::TargetPointer(_) => Ok(self.type_classifier()),
            TypeData::ForeignByteRegion(_) => Ok(self.type_classifier()),
            TypeData::RigidParameterType(_) => Ok(self.type_classifier()),
        }
    }

    /// Checks whether a compile-time term denotes a type in this program.
    ///
    /// Error terms project to poisoned checked type terms so callers can
    /// suppress cascades without manufacturing a concrete error value.
    pub fn project_type_term(
        &self,
        term: CompileTimeTerm,
    ) -> Result<CheckedTypeTerm, TypeProjectionError> {
        match term {
            CompileTimeTerm::Concrete(value) => {
                let Some(type_id) = value.as_type_value() else {
                    return Err(TypeProjectionError::NotAType);
                };
                self.validate_type_id(type_id)
                    .map_err(TypeProjectionError::ForeignTypeID)?;

                if self.data(type_id) == Some(TypeData::Error) {
                    return Err(TypeProjectionError::PoisonedConcreteType);
                }

                Ok(CheckedTypeTerm::new(term, type_id))
            }
            CompileTimeTerm::RigidParameter(declaration) => {
                self.validate_declaration(declaration)
                    .map_err(|declaration| TypeProjectionError::ForeignRigidDeclaration {
                        declaration,
                    })?;

                let Some(index) = self
                    .interner
                    .borrow()
                    .addresses
                    .get(&TypeData::RigidParameterType(declaration))
                    .copied()
                else {
                    return Err(TypeProjectionError::NotAType);
                };

                Ok(CheckedTypeTerm::new(
                    term,
                    self.type_id(TypeAddress::Interned(index)),
                ))
            }
            CompileTimeTerm::Compound(_) => {
                if let Some(array) = self.array_types_by_term.get(&term).copied() {
                    let Some(index) = self
                        .interner
                        .borrow()
                        .addresses
                        .get(&TypeData::Array(array))
                        .copied()
                    else {
                        return Err(TypeProjectionError::NotAType);
                    };
                    return Ok(CheckedTypeTerm::new(
                        term,
                        self.type_id(TypeAddress::Interned(index)),
                    ));
                }
                if let Some(application) = self.struct_types_by_term.get(&term).copied() {
                    let Some(index) = self
                        .interner
                        .borrow()
                        .addresses
                        .get(&TypeData::Struct(application))
                        .copied()
                    else {
                        return Err(TypeProjectionError::NotAType);
                    };
                    return Ok(CheckedTypeTerm::new(
                        term,
                        self.type_id(TypeAddress::Interned(index)),
                    ));
                }
                let Some(application) = self.enum_types_by_term.get(&term).copied() else {
                    return Err(TypeProjectionError::NotAType);
                };
                let Some(index) = self
                    .interner
                    .borrow()
                    .addresses
                    .get(&TypeData::Enum(application))
                    .copied()
                else {
                    return Err(TypeProjectionError::NotAType);
                };
                Ok(CheckedTypeTerm::new(
                    term,
                    self.type_id(TypeAddress::Interned(index)),
                ))
            }
            CompileTimeTerm::Error { type_id } => {
                self.validate_type_id(type_id)
                    .map_err(TypeProjectionError::ForeignTypeID)?;

                Ok(CheckedTypeTerm::new(term, self.error().type_id()))
            }
        }
    }

    /// Compares two checked type terms using only true subtyping.
    ///
    /// Identity and proper inclusion remain distinct evidence. This initial
    /// lattice includes universe nesting and the proper `Type <:
    /// Universe(1)` relationship; it does not treat term membership,
    /// convertibility, or conformance as subtyping.
    pub fn classify_true_subtyping(
        &self,
        subtype: CheckedTypeTerm,
        supertype: CheckedTypeTerm,
    ) -> Result<TrueSubtypeRelation, TypeStoreError> {
        self.validate_checked_type(subtype)?;
        self.validate_checked_type(supertype)?;

        if self.is_error(subtype) || self.is_error(supertype) {
            return Ok(TrueSubtypeRelation::Poisoned);
        }

        if subtype.type_id() == supertype.type_id() {
            return Ok(TrueSubtypeRelation::Identity(TypeIdentityWitness {
                type_term: subtype,
            }));
        }

        let is_proper_subtype = match (self.data(subtype.type_id()), self.data(supertype.type_id()))
        {
            (
                Some(TypeData::Builtin(BuiltinType::Type | BuiltinType::Protocol)),
                Some(TypeData::Universe(level)),
            ) => level.value() >= 1,
            (
                Some(TypeData::Universe(subtype_level)),
                Some(TypeData::Universe(supertype_level)),
            ) => subtype_level < supertype_level,
            _ => false,
        };

        if is_proper_subtype {
            Ok(TrueSubtypeRelation::ProperSubtype(TrueSubtypeWitness {
                subtype,
                supertype,
            }))
        } else {
            Ok(TrueSubtypeRelation::Unrelated)
        }
    }

    /// Returns one built-in descriptor as this program's canonical checked term.
    ///
    /// Compiler-role and intrinsic registries use this common operation so
    /// their exhaustive `BuiltinType` mappings cannot drift from the public
    /// convenience accessors above.
    pub(crate) fn checked_builtin_type(&self, builtin: BuiltinType) -> CheckedTypeTerm {
        self.checked_type(self.type_id(TypeAddress::Builtin(builtin)))
    }

    /// Interns the canonical semantic type for one authenticated target carrier.
    pub(crate) fn intern_target_carrier_type(&self, carrier: TargetCarrier) -> CheckedTypeTerm {
        let type_id = self.intern(TypeData::TargetCarrier(carrier));
        self.checked_type(type_id)
    }

    /// Interns one authenticated non-first-class C byte-region capability.
    pub(crate) fn intern_foreign_byte_region_type(
        &self,
        kind: ForeignByteRegionKind,
    ) -> CheckedTypeTerm {
        let type_id = self.intern(TypeData::ForeignByteRegion(kind));
        self.checked_type(type_id)
    }

    /// Returns the capability kind when this is an authenticated region type.
    pub fn foreign_byte_region_kind(
        &self,
        checked_type: CheckedTypeTerm,
    ) -> Option<ForeignByteRegionKind> {
        self.validate_checked_type(checked_type).ok()?;
        match self.data(checked_type.type_id())? {
            TypeData::ForeignByteRegion(kind) => Some(kind),
            _ => None,
        }
    }

    /// Finds the first byte-region capability in one structural type tree.
    ///
    /// A region is never a first-class value, so wrapping one in a function,
    /// tuple, Array, or target pointer cannot make it storable or callable.
    /// Nominal applications are intentionally opaque here: source generic
    /// argument checking rejects capability-bearing arguments before such an
    /// application can be interned, while field and payload checking owns the
    /// nominal declaration graph. Structural descriptors are acyclic and
    /// finite, so this query can recurse without a visited set.
    pub(crate) fn structurally_contained_foreign_byte_region_kind(
        &self,
        checked_type: CheckedTypeTerm,
    ) -> Option<ForeignByteRegionKind> {
        self.validate_checked_type(checked_type).ok()?;
        self.structurally_contained_foreign_byte_region_type(checked_type.type_id())
    }

    fn structurally_contained_foreign_byte_region_type(
        &self,
        type_id: TypeID,
    ) -> Option<ForeignByteRegionKind> {
        match self.data(type_id)? {
            TypeData::ForeignByteRegion(kind) => Some(kind),
            TypeData::Function(function) => {
                let function = self.function_type(function)?;
                function
                    .parameters()
                    .iter()
                    .find_map(|parameter| {
                        self.structurally_contained_foreign_byte_region_kind(
                            parameter.checked_type(),
                        )
                    })
                    .or_else(|| {
                        self.structurally_contained_foreign_byte_region_kind(function.result_type())
                    })
            }
            TypeData::Tuple(tuple) => self
                .tuple_type(tuple)?
                .elements()
                .iter()
                .find_map(|element| self.structurally_contained_foreign_byte_region_kind(*element)),
            TypeData::Array(array) => self
                .structurally_contained_foreign_byte_region_kind(self.array_type(array)?.element()),
            TypeData::TargetPointer(pointer) => {
                self.structurally_contained_foreign_byte_region_type(pointer.pointee())
            }
            TypeData::Error
            | TypeData::Builtin(_)
            | TypeData::Universe(_)
            | TypeData::ProtocolProposition(_)
            | TypeData::CoreByte
            | TypeData::CoreString
            | TypeData::Struct(_)
            | TypeData::Enum(_)
            | TypeData::TargetCarrier(_)
            | TypeData::RigidParameterType(_) => None,
        }
    }

    /// Interns Byte after exact Core source authentication.
    pub(crate) fn intern_core_byte_type(&self) -> CheckedTypeTerm {
        let type_id = self.intern(TypeData::CoreByte);
        self.checked_type(type_id)
    }

    /// Interns String after exact Core source authentication.
    pub(crate) fn intern_core_string_type(&self) -> CheckedTypeTerm {
        let type_id = self.intern(TypeData::CoreString);
        self.checked_type(type_id)
    }

    /// Classifies whether a canonical type may occupy one C object slot.
    ///
    /// This judgment deliberately excludes ordinary Lace data types. A target
    /// carrier is authenticated before its `TypeData` can be interned, while a
    /// target pointer is interned only by consuming an earlier pointee witness.
    /// The latter therefore forms an inductive proof without reopening an
    /// arbitrary type graph. Foreign program handles remain invariant errors,
    /// distinct from valid source types that simply lack representation.
    pub fn classify_foreign_object_type(
        &self,
        checked_type: CheckedTypeTerm,
    ) -> Result<ForeignObjectTypeClassification, TypeStoreError> {
        self.validate_checked_type(checked_type)?;
        if self.is_error(checked_type) {
            return Ok(ForeignObjectTypeClassification::Poisoned);
        }

        let representation = match self
            .data(checked_type.type_id())
            .expect("an owner-validated type should resolve")
        {
            TypeData::TargetCarrier(carrier) => ForeignObjectRepresentation::TargetCarrier(carrier),
            TypeData::TargetPointer(pointer) => ForeignObjectRepresentation::TargetPointer(pointer),
            TypeData::ForeignByteRegion(_) => {
                return Ok(ForeignObjectTypeClassification::NotRepresentable);
            }
            TypeData::RigidParameterType(declaration) => {
                return Ok(ForeignObjectTypeClassification::UnprovenRigidParameter { declaration });
            }
            TypeData::Error => return Ok(ForeignObjectTypeClassification::Poisoned),
            TypeData::Builtin(_)
            | TypeData::Universe(_)
            | TypeData::ProtocolProposition(_)
            | TypeData::Function(_)
            | TypeData::Tuple(_)
            | TypeData::Array(_)
            | TypeData::CoreByte
            | TypeData::CoreString
            | TypeData::Struct(_)
            | TypeData::Enum(_) => {
                return Ok(ForeignObjectTypeClassification::NotRepresentable);
            }
        };
        Ok(ForeignObjectTypeClassification::Proven(
            ForeignObjectTypeWitness {
                checked_type,
                representation,
            },
        ))
    }

    /// Interns one pointer application after foreign-object evidence is known.
    pub(crate) fn intern_target_pointer_type(
        &self,
        constructor: TargetPointerConstructorID,
        pointee: ForeignObjectTypeWitness,
    ) -> Result<CheckedTypeTerm, TypeStoreError> {
        assert!(
            constructor.belongs_to_program(self.program),
            "a target pointer constructor must share its type store's semantic owner",
        );
        self.validate_checked_type(pointee.checked_type())?;
        let type_id = self.intern(TypeData::TargetPointer(TargetPointerTypeData::new(
            constructor,
            pointee.checked_type().type_id(),
        )));
        Ok(self.checked_type(type_id))
    }

    fn checked_type(&self, type_id: TypeID) -> CheckedTypeTerm {
        CheckedTypeTerm::new(
            CompileTimeTerm::Concrete(ConcreteValue::type_value(type_id)),
            type_id,
        )
    }

    /// Installs the unique type-system projection of one protocol proposition.
    #[allow(
        dead_code,
        reason = "later implementation establishes protocol identity before declaration indexing consumes it"
    )]
    pub(crate) fn intern_protocol_proposition(
        &mut self,
        proposition: ProtocolPropositionID,
    ) -> CheckedTypeTerm {
        assert!(
            proposition.belongs_to(self.program),
            "a protocol proposition type must share its type store's semantic owner"
        );
        let type_id = self.intern(TypeData::ProtocolProposition(proposition));
        self.checked_type(type_id)
    }

    fn type_id(&self, address: TypeAddress) -> TypeID {
        TypeID::new(self.program, address)
    }

    fn intern(&self, data: TypeData) -> TypeID {
        let mut interner = self.interner.borrow_mut();
        let index = if let Some(index) = interner.addresses.get(&data) {
            *index
        } else {
            let index = interner.data.len();
            interner.data.push(data);
            interner.addresses.insert(data, index);
            index
        };

        self.type_id(TypeAddress::Interned(index))
    }

    fn owns_declaration(&self, declaration: DeclRef) -> bool {
        declaration.content().belongs_to(self.program)
            && declaration.substitutions().belongs_to(self.program)
    }

    fn validate_declaration(&self, declaration: DeclRef) -> Result<(), DeclRef> {
        if self.owns_declaration(declaration) {
            Ok(())
        } else {
            Err(declaration)
        }
    }

    fn validate_type_id(&self, type_id: TypeID) -> Result<(), ForeignTypeID> {
        if self.owns(type_id) && self.data(type_id).is_some() {
            Ok(())
        } else {
            Err(ForeignTypeID { type_id })
        }
    }

    fn validate_checked_type(&self, type_term: CheckedTypeTerm) -> Result<(), TypeStoreError> {
        self.validate_type_id(type_term.type_id())?;

        match type_term.as_compile_time_term() {
            CompileTimeTerm::Concrete(value) => self.validate_type_id(
                value
                    .as_type_value()
                    .expect("a checked type term must denote a concrete type value"),
            )?,
            CompileTimeTerm::RigidParameter(declaration) => {
                self.validate_declaration(declaration)
                    .map_err(|declaration| TypeStoreError::ForeignRigidDeclaration {
                        declaration,
                    })?;
                debug_assert_eq!(
                    self.data(type_term.type_id()),
                    Some(TypeData::RigidParameterType(declaration)),
                    "a checked rigid type term must denote its own parameter"
                );
            }
            CompileTimeTerm::Compound(_) => match self.data(type_term.type_id()) {
                Some(TypeData::Array(array)) => assert_eq!(
                    self.array_types_by_term
                        .get(&type_term.as_compile_time_term()),
                    Some(&array),
                    "an array checked type carries its canonical structural application term",
                ),
                Some(TypeData::Struct(application)) => assert_eq!(
                    self.struct_type_terms.get(&application),
                    Some(&type_term.as_compile_time_term()),
                    "an applied struct checked type carries its canonical specialization term",
                ),
                Some(TypeData::Enum(application)) => assert_eq!(
                    self.enum_type_terms.get(&application),
                    Some(&type_term.as_compile_time_term()),
                    "an applied enum checked type carries its canonical specialization term",
                ),
                _ => unreachable!("only canonical applied types may retain compound type terms"),
            },
            CompileTimeTerm::Error { type_id } => self.validate_type_id(type_id)?,
        }

        Ok(())
    }
}

/// Store-backed diagnostic rendering for one checked semantic type.
#[derive(Clone, Copy)]
pub struct TypeDisplay<'store> {
    store: &'store TypeStore,
    type_term: CheckedTypeTerm,
}

impl TypeDisplay<'_> {
    fn fmt_array_count(&self, formatter: &mut dyn fmt::Write) -> fmt::Result {
        let Some(TypeData::Array(array)) = self.store.data(self.type_term.type_id()) else {
            return formatter.write_str("<foreign-count>");
        };
        let Some(array) = self.store.array_type(array) else {
            return formatter.write_str("<foreign-count>");
        };
        match array.count() {
            CompileTimeNormalForm::Concrete(value) => {
                let Some((_, _, value)) = value.as_signed_integer() else {
                    return formatter.write_str("<invalid-count>");
                };
                write!(formatter, "{value}")
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(parameter)) => {
                formatter.write_str(
                    self.store
                        .rigid_parameter_names
                        .get(parameter)
                        .map(String::as_str)
                        .unwrap_or("<rigid-count>"),
                )
            }
            CompileTimeNormalForm::Neutral(_) => formatter.write_str("<symbolic-count>"),
            CompileTimeNormalForm::Poisoned { .. } => formatter.write_str("<error>"),
        }
    }

    /// Renders recursive function structure through the diagnostic formatter.
    ///
    /// The descriptor is cloned before recursion so no interner borrow remains
    /// active while nested function types inspect the same cache.
    ///
    fn fmt_function_type_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
        let Some(data) = self.store.function_type_data(self.type_term) else {
            return formatter.write_str("<foreign-type>");
        };

        formatter.write_str("Func (")?;
        for (ordinal, parameter) in data.parameters().iter().enumerate() {
            if ordinal != 0 {
                formatter.write_str(", ")?;
            }
            if let Some(label) = parameter.external_label() {
                formatter.write_fmt(format_args!("{label}: "))?;
            }
            if parameter.passing_mode() == ParameterPassingMode::Inout {
                formatter.write_str("inout ")?;
            }
            self.store
                .display(parameter.checked_type())
                .fmt_diagnostic(formatter)?;
        }
        formatter.write_str(")")?;
        if data.effects().requires_unsafe_authorization() {
            formatter.write_str(" unsafe")?;
        }
        formatter.write_str(" -> ")?;
        self.store
            .display(data.result_type())
            .fmt_diagnostic(formatter)
    }

    /// Renders recursive function structure through ordinary formatting.
    ///
    fn fmt_function_type(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(data) = self.store.function_type_data(self.type_term) else {
            return formatter.write_str("<foreign-type>");
        };

        formatter.write_str("Func (")?;
        for (ordinal, parameter) in data.parameters().iter().enumerate() {
            if ordinal != 0 {
                formatter.write_str(", ")?;
            }
            if let Some(label) = parameter.external_label() {
                write!(formatter, "{label}: ")?;
            }
            if parameter.passing_mode() == ParameterPassingMode::Inout {
                formatter.write_str("inout ")?;
            }
            write!(
                formatter,
                "{}",
                self.store.display(parameter.checked_type())
            )?;
        }
        formatter.write_str(")")?;
        if data.effects().requires_unsafe_authorization() {
            formatter.write_str(" unsafe")?;
        }
        formatter.write_str(" -> ")?;
        write!(formatter, "{}", self.store.display(data.result_type()))
    }

    /// Renders an ordered tuple shape through the diagnostic formatter.
    ///
    /// The empty product cannot reach this path because it is represented by
    /// Unit. Cloning the descriptor before recursion leaves the interner free
    /// for nested tuple and function-type inspection.
    fn fmt_tuple_type_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
        let Some(data) = self.store.tuple_type_data(self.type_term) else {
            return formatter.write_str("<foreign-type>");
        };

        formatter.write_str("Tuple<")?;
        for (ordinal, element) in data.elements().iter().enumerate() {
            if ordinal != 0 {
                formatter.write_str(", ")?;
            }
            self.store.display(*element).fmt_diagnostic(formatter)?;
        }
        formatter.write_str(">")
    }

    /// Renders an ordered tuple shape through ordinary formatting.
    fn fmt_tuple_type(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(data) = self.store.tuple_type_data(self.type_term) else {
            return formatter.write_str("<foreign-type>");
        };

        formatter.write_str("Tuple<")?;
        for (ordinal, element) in data.elements().iter().enumerate() {
            if ordinal != 0 {
                formatter.write_str(", ")?;
            }
            write!(formatter, "{}", self.store.display(*element))?;
        }
        formatter.write_str(">")
    }
}

impl DiagnosticDisplay for TypeDisplay<'_> {
    fn fmt_diagnostic(&self, formatter: &mut DiagnosticFormatter<'_>) -> fmt::Result {
        if self.type_term.contains_error() {
            return formatter.write_str("<error>");
        }

        match self.store.data(self.type_term.type_id()) {
            Some(TypeData::Error) => formatter.write_str("<error>"),
            Some(TypeData::Builtin(builtin)) => formatter.write_str(builtin.source_name()),
            Some(TypeData::Universe(level)) => {
                formatter.write_fmt(format_args!("Universe({})", level.value()))
            }
            Some(TypeData::ProtocolProposition(_)) => formatter.write_str("<protocol-proposition>"),
            Some(TypeData::Function(_)) => self.fmt_function_type_diagnostic(formatter),
            Some(TypeData::Tuple(_)) => self.fmt_tuple_type_diagnostic(formatter),
            Some(TypeData::Array(array)) => {
                formatter.write_str("Core.Array<")?;
                let mut count = String::new();
                self.fmt_array_count(&mut count)?;
                formatter.write_str(&count)?;
                formatter.write_str(", ")?;
                let data = self
                    .store
                    .array_type(array)
                    .expect("a same-program array descriptor resolves");
                self.store
                    .display(data.element())
                    .fmt_diagnostic(formatter)?;
                formatter.write_str(">")
            }
            Some(TypeData::Struct(structure)) => formatter.write_str(
                self.store
                    .struct_type_names
                    .get(&structure)
                    .map(CanonicalTypeName::as_str)
                    .unwrap_or("<struct>"),
            ),
            Some(TypeData::Enum(enumeration)) => formatter.write_str(
                self.store
                    .enum_type_names
                    .get(&enumeration)
                    .map(CanonicalTypeName::as_str)
                    .unwrap_or("<enum>"),
            ),
            Some(TypeData::TargetCarrier(carrier)) => formatter.write_str(carrier.qualified_name()),
            Some(TypeData::CoreByte) => formatter.write_str("Core.Byte"),
            Some(TypeData::CoreString) => formatter.write_str("Core.String"),
            Some(TypeData::TargetPointer(pointer)) => {
                formatter.write_str(pointer.constructor().qualified_name())?;
                formatter.write_str("<")?;
                self.store
                    .display(self.store.checked_type(pointer.pointee()))
                    .fmt_diagnostic(formatter)?;
                formatter.write_str(">")
            }
            Some(TypeData::ForeignByteRegion(kind)) => formatter.write_str(kind.qualified_name()),
            Some(TypeData::RigidParameterType(declaration)) => formatter.write_str(
                self.store
                    .rigid_parameter_names
                    .get(&declaration)
                    .map(String::as_str)
                    .unwrap_or("<rigid-type-parameter>"),
            ),
            None => formatter.write_str("<foreign-type>"),
        }
    }
}

impl fmt::Display for TypeDisplay<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.store.data(self.type_term.type_id()) {
            _ if self.type_term.contains_error() => formatter.write_str("<error>"),
            Some(TypeData::Error) => formatter.write_str("<error>"),
            Some(TypeData::Builtin(builtin)) => formatter.write_str(builtin.source_name()),
            Some(TypeData::Universe(level)) => write!(formatter, "Universe({})", level.value()),
            Some(TypeData::ProtocolProposition(_)) => formatter.write_str("<protocol-proposition>"),
            Some(TypeData::Function(_)) => self.fmt_function_type(formatter),
            Some(TypeData::Tuple(_)) => self.fmt_tuple_type(formatter),
            Some(TypeData::Array(array)) => {
                formatter.write_str("Core.Array<")?;
                self.fmt_array_count(formatter)?;
                formatter.write_str(", ")?;
                let data = self
                    .store
                    .array_type(array)
                    .expect("a same-program array descriptor resolves");
                write!(formatter, "{}", self.store.display(data.element()))?;
                formatter.write_str(">")
            }
            Some(TypeData::Struct(structure)) => formatter.write_str(
                self.store
                    .struct_type_names
                    .get(&structure)
                    .map(CanonicalTypeName::as_str)
                    .unwrap_or("<struct>"),
            ),
            Some(TypeData::Enum(enumeration)) => formatter.write_str(
                self.store
                    .enum_type_names
                    .get(&enumeration)
                    .map(CanonicalTypeName::as_str)
                    .unwrap_or("<enum>"),
            ),
            Some(TypeData::TargetCarrier(carrier)) => formatter.write_str(carrier.qualified_name()),
            Some(TypeData::CoreByte) => formatter.write_str("Core.Byte"),
            Some(TypeData::CoreString) => formatter.write_str("Core.String"),
            Some(TypeData::TargetPointer(pointer)) => write!(
                formatter,
                "{}<{}>",
                pointer.constructor().qualified_name(),
                self.store
                    .display(self.store.checked_type(pointer.pointee())),
            ),
            Some(TypeData::ForeignByteRegion(kind)) => formatter.write_str(kind.qualified_name()),
            Some(TypeData::RigidParameterType(declaration)) => formatter.write_str(
                self.store
                    .rigid_parameter_names
                    .get(&declaration)
                    .map(String::as_str)
                    .unwrap_or("<rigid-type-parameter>"),
            ),
            None => formatter.write_str("<foreign-type>"),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::declarations::DeclRef;
    use crate::identity::{DeclContentID, SemanticProgramID, StructID, SubstitutionEnvironmentID};

    use super::{
        BuiltinType, CallableEffects, CallableParameterSignature, CompileTimeTerm,
        ParameterPassingMode, StructTypeData, TypeData, TypeProjectionError, TypeStore,
        TypeStoreError,
    };

    #[test]
    fn unit_is_a_named_bootstrap_type_classified_by_type() {
        let program = SemanticProgramID::fresh();
        let store = TypeStore::new(program);
        let unit = store.unit();

        assert_eq!(
            store.data(unit.type_id()),
            Some(TypeData::Builtin(BuiltinType::Unit))
        );
        assert_eq!(
            store
                .most_specific_type_of(unit)
                .expect("a bootstrap type has a finite classifier"),
            store.type_classifier()
        );
        assert_eq!(format!("{}", store.display(unit)), "Unit");
    }

    #[test]
    fn nominal_struct_types_are_distinct_named_data_types() {
        let program = SemanticProgramID::fresh();
        let mut store = TypeStore::new(program);
        let first_identity = StructID::new(program, 0);
        let second_identity = StructID::new(program, 1);
        let first_declaration = declaration_reference(program, 0);
        let second_declaration = declaration_reference(program, 1);
        let first = store.intern_test_struct_type(first_identity, first_declaration, "Point");
        let repeated = store.intern_test_struct_type(first_identity, first_declaration, "Point");
        let second = store.intern_test_struct_type(second_identity, second_declaration, "Point");

        assert_eq!(first, repeated);
        assert_ne!(first, second);
        assert_eq!(
            store.data(first.type_id()),
            Some(TypeData::Struct(StructTypeData::new(
                first_identity,
                first_declaration,
            )))
        );
        assert!(store.is_data_type(first));
        assert_eq!(
            store
                .most_specific_type_of(first)
                .expect("a nominal data type has the ordinary type classifier"),
            store.type_classifier()
        );
        assert_eq!(format!("{}", store.display(first)), "Point");
    }

    #[test]
    #[should_panic(expected = "one nominal struct application cannot acquire two canonical names")]
    fn nominal_struct_reinterning_rejects_competing_presentations() {
        let program = SemanticProgramID::fresh();
        let mut store = TypeStore::new(program);
        let structure = StructID::new(program, 0);
        let declaration = declaration_reference(program, 0);

        store.intern_test_struct_type(structure, declaration, "Point");
        store.intern_test_struct_type(structure, declaration, "geometry.Point");
    }

    #[test]
    fn proven_rigid_type_parameters_are_canonical_and_projectable() {
        let program = SemanticProgramID::fresh();
        let declaration = declaration_reference(program, 0);
        let mut store = TypeStore::new(program);

        let first = store
            .rigid_parameter_type(declaration, "T")
            .expect("the parameter belongs to the type store's program");
        let second = store
            .rigid_parameter_type(declaration, "T")
            .expect("the parameter belongs to the type store's program");

        assert_eq!(first, second);
        assert_eq!(
            store.data(first.type_id()),
            Some(TypeData::RigidParameterType(declaration))
        );
        assert_eq!(
            store
                .project_type_term(CompileTimeTerm::RigidParameter(declaration))
                .expect("the registered binder has been proven to denote a type"),
            first
        );
        assert_eq!(
            store
                .most_specific_type_of(first)
                .expect("a rigid type parameter is classified by Type"),
            store.type_classifier()
        );
        assert_eq!(format!("{}", store.display(first)), "T");
    }

    #[test]
    fn an_unregistered_rigid_value_parameter_does_not_project_as_a_type() {
        let program = SemanticProgramID::fresh();
        let declaration = declaration_reference(program, 0);
        let store = TypeStore::new(program);

        assert_eq!(
            store.project_type_term(CompileTimeTerm::RigidParameter(declaration)),
            Err(TypeProjectionError::NotAType)
        );
    }

    #[test]
    fn a_foreign_rigid_parameter_reports_its_declaration_boundary() {
        let local_program = SemanticProgramID::fresh();
        let foreign_program = SemanticProgramID::fresh();
        let declaration = declaration_reference(foreign_program, 0);
        let mut store = TypeStore::new(local_program);

        assert_eq!(
            store.project_type_term(CompileTimeTerm::RigidParameter(declaration)),
            Err(TypeProjectionError::ForeignRigidDeclaration { declaration })
        );
        assert_eq!(
            store.rigid_parameter_type(declaration, "Foreign"),
            Err(TypeProjectionError::ForeignRigidDeclaration { declaration })
        );
    }

    #[test]
    fn function_type_formation_rejects_a_foreign_child_type() {
        let local = TypeStore::new(SemanticProgramID::fresh());
        let foreign = TypeStore::new(SemanticProgramID::fresh());
        let result = local.intern_function_type(
            [CallableParameterSignature::unlabeled(foreign.int32())],
            CallableEffects::SAFE,
            local.unit(),
        );

        assert!(matches!(result, Err(TypeStoreError::ForeignTypeID(_))));
    }

    #[test]
    fn function_type_identity_does_not_imply_runtime_storage_capability() {
        let store = TypeStore::new(SemanticProgramID::fresh());
        let function_type = store
            .intern_function_type(
                [CallableParameterSignature::new(
                    Some("in".to_owned()),
                    ParameterPassingMode::Value,
                    store.int32(),
                )],
                CallableEffects::SAFE,
                store.unit(),
            )
            .expect("all component types belong to this store");

        assert_eq!(
            store
                .most_specific_type_of(function_type)
                .expect("a function type is classified by Type"),
            store.type_classifier()
        );
        assert!(!store.is_data_type(function_type));
        assert_eq!(
            format!("{}", store.display(function_type)),
            "Func (in: Int32) -> Unit"
        );
    }

    fn declaration_reference(program: SemanticProgramID, index: usize) -> DeclRef {
        DeclRef::new(
            DeclContentID::new(program, index),
            SubstitutionEnvironmentID::new(program, 0),
        )
    }
}
