//! Program-owned semantic types, universe projection, and true subtyping.
//!
//! A semantic type handle is meaningful only within the checked program that
//! created it. [`TypeStore`] supplies that owner boundary and gives canonical
//! meaning to each [`TypeID`](crate::TypeID). Builtin types and universes use
//! structural addresses because their identity is already determined by a
//! small value. Interned indexes give symbolic generic-parameter types a
//! canonical identity and leave room for later composite types.
//!
//! This module deliberately separates three questions that superficially look
//! similar. A checked type term *denotes* a type. Projecting the most specific
//! type *of* that term classifies the denoted value. True-subtype comparison
//! asks whether the values classified by one type are included in another.
//! In particular, `Type` denotes a type, has `Universe(2)` as its own type, and
//! is a proper true subtype of `Universe(1)`.

use std::collections::HashMap;
use std::error::Error;
use std::fmt;

use lace_diagnostics::{DiagnosticDisplay, DiagnosticFormatter};

use crate::compile_time::{CheckedTypeTerm, CompileTimeTerm, ConcreteValue};
use crate::declarations::DeclRef;
use crate::identity::{ProtocolPropositionID, SemanticProgramID, TypeAddress, TypeID};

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

/// Canonical semantic data addressed by a [`TypeID`](crate::TypeID).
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
    /// The type denoted by a rigid generic parameter.
    ///
    /// This case exists only after checking has proven that the parameter's
    /// declared type classifies type values. Generic value parameters remain
    /// representable as [`CompileTimeTerm::RigidParameter`] without receiving
    /// a semantic type identity.
    RigidParameterType(DeclRef),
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

/// Failure to inspect a checked type term within one type store.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypeStoreError {
    /// The term contains a type identity from another checked program.
    ForeignTypeID(ForeignTypeID),
    /// The term names a rigid declaration from another checked program.
    ForeignRigidDeclaration { declaration: DeclRef },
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
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypeStore {
    program: SemanticProgramID,
    interned: Vec<TypeData>,
    interned_addresses: HashMap<TypeData, usize>,
    rigid_parameter_names: HashMap<DeclRef, String>,
}

impl TypeStore {
    pub(crate) fn new(program: SemanticProgramID) -> Self {
        Self {
            program,
            interned: Vec::new(),
            interned_addresses: HashMap::new(),
            rigid_parameter_names: HashMap::new(),
        }
    }

    #[allow(
        dead_code,
        reason = "later implementation establishes protocol identity before declaration indexing consumes it"
    )]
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
        self.builtin(BuiltinType::Type)
    }

    /// Returns the kernel-only classifier for protocol propositions.
    pub fn protocol_classifier(&self) -> CheckedTypeTerm {
        self.builtin(BuiltinType::Protocol)
    }

    /// Returns the built-in `Unit` type as a checked type term.
    pub fn unit(&self) -> CheckedTypeTerm {
        self.builtin(BuiltinType::Unit)
    }

    /// Returns the built-in `Bool` type as a checked type term.
    pub fn bool_type(&self) -> CheckedTypeTerm {
        self.builtin(BuiltinType::Bool)
    }

    /// Returns the built-in `Int` type as a checked type term.
    pub fn int(&self) -> CheckedTypeTerm {
        self.builtin(BuiltinType::Int)
    }

    /// Returns the built-in `Int32` type as a checked type term.
    pub fn int32(&self) -> CheckedTypeTerm {
        self.builtin(BuiltinType::Int32)
    }

    /// Returns one concrete signed 32-bit integer owned by this program.
    ///
    /// Concrete primitive values retain their semantic type identity so that
    /// normalization can reject values copied across checked-program owners and
    /// can distinguish future integer widths without consulting source syntax.
    pub fn int32_value(&self, value: i32) -> ConcreteValue {
        ConcreteValue::signed_integer_32(self.int32().type_id(), value)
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

        let type_id = self.intern(TypeData::RigidParameterType(declaration));
        Ok(CheckedTypeTerm::new(
            CompileTimeTerm::RigidParameter(declaration),
            type_id,
        ))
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
            TypeAddress::Interned(index) => self.interned.get(index).copied(),
        }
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
    /// bootstrap scalar types and a rigid parameter proven to denote a type
    /// are data types. Classifiers, universes, and protocol propositions
    /// instead describe compile-time or evidence terms and cannot become a
    /// local's stored type merely by appearing in a binding initializer.
    pub fn is_data_type(&self, type_term: CheckedTypeTerm) -> bool {
        if type_term.contains_error() {
            return false;
        }

        matches!(
            self.data(type_term.type_id()),
            Some(
                TypeData::Builtin(
                    BuiltinType::Unit | BuiltinType::Bool | BuiltinType::Int | BuiltinType::Int32
                ) | TypeData::RigidParameterType(_)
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
                    .interned_addresses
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
            CompileTimeTerm::Compound(_) => Err(TypeProjectionError::NotAType),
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

    fn builtin(&self, builtin: BuiltinType) -> CheckedTypeTerm {
        self.checked_type(self.type_id(TypeAddress::Builtin(builtin)))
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

    fn intern(&mut self, data: TypeData) -> TypeID {
        let index = if let Some(index) = self.interned_addresses.get(&data) {
            *index
        } else {
            let index = self.interned.len();
            self.interned.push(data);
            self.interned_addresses.insert(data, index);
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
            CompileTimeTerm::Compound(_) => {
                unreachable!(
                    "compound compile-time terms cannot construct checked type terms before \
                     compound type projection is implemented"
                )
            }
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
    use crate::identity::{DeclContentID, SemanticProgramID, SubstitutionEnvironmentID};

    use super::{BuiltinType, CompileTimeTerm, TypeData, TypeProjectionError, TypeStore};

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

    fn declaration_reference(program: SemanticProgramID, index: usize) -> DeclRef {
        DeclRef::new(
            DeclContentID::new(program, index),
            SubstitutionEnvironmentID::new(program, 0),
        )
    }
}
