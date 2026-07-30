//! Semantic terms and normalization for Lace's compile-time language.
//!
//! Lace uses one source-expression language for runtime values, types, and
//! other compile-time entities. Semantic representations nevertheless keep
//! their evaluation categories explicit. A [`ConcreteValue`] denotes one
//! canonical known value. A [`CompileTimeTerm`] admits those values and rigid
//! symbolic terms over generic parameters. A [`CheckedTypeTerm`] adds the
//! proof that such a term denotes a type.
//!
//! Compound terms form an immutable DAG owned by a [`CompileTimeTermStore`].
//! The opaque DAG handles keep terms and checked type terms cheap and `Copy`
//! while still allowing recursive intrinsic applications and specializations.
//! Normalization evaluates that DAG under an explicit environment and then
//! reifies any unresolved computation as structural neutral syntax. It does
//! not apply algebraic laws: operand order remains semantically observable.

use std::collections::HashMap;
use std::error::Error;
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::{
    BuiltinType, ConformanceWitnessID, DeclContentKind, DeclRef, DeclarationIndex,
    GenericParameterSignature, GenericSignature, ProtocolConstructorID, ProtocolStore,
    ProtocolStoreError, SemanticDatabase, SemanticFact, SemanticQuery,
    SubstitutionEnvironmentError, SubstitutionEnvironmentID, TypeData, TypeID, TypeProjectionError,
    TypeStore, TypeStoreError, UniverseLevel,
};

/// One exact semantic value known during compilation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ConcreteValue {
    kind: ConcreteValueKind,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum ConcreteValueKind {
    /// A concrete type value represented by its canonical semantic identity.
    Type(TypeID),
    /// One signed integer together with the type and width that interpret it.
    SignedInteger(SignedIntegerValue),
    /// A nominal constructor for specialized protocol propositions.
    ProtocolConstructor(ProtocolConstructorID),
    /// A concrete value proving one specialized protocol proposition.
    ConformanceWitness(ConformanceWitnessID),
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct SignedIntegerValue {
    type_id: TypeID,
    bit_width: u16,
    value: i128,
}

impl ConcreteValue {
    pub(crate) fn type_value(type_id: TypeID) -> Self {
        Self {
            kind: ConcreteValueKind::Type(type_id),
        }
    }

    /// Creates one concrete signed integer with authenticated semantic type.
    ///
    /// The type store owns the relationship among `type_id`, `bit_width`, and
    /// the represented source type. Keeping this constructor crate-visible
    /// prevents external clients from combining unrelated identities and
    /// layouts while still giving normalization an explicit width.
    pub(crate) fn signed_integer(type_id: TypeID, bit_width: u16, value: i128) -> Self {
        Self {
            kind: ConcreteValueKind::SignedInteger(SignedIntegerValue {
                type_id,
                bit_width,
                value,
            }),
        }
    }

    /// Creates a concrete value of the built-in signed `Int32` type.
    pub(crate) fn signed_integer_32(type_id: TypeID, value: i32) -> Self {
        Self::signed_integer(type_id, 32, i128::from(value))
    }

    pub(crate) fn protocol_constructor(constructor: ProtocolConstructorID) -> Self {
        Self {
            kind: ConcreteValueKind::ProtocolConstructor(constructor),
        }
    }

    pub(crate) fn conformance_witness(witness: ConformanceWitnessID) -> Self {
        Self {
            kind: ConcreteValueKind::ConformanceWitness(witness),
        }
    }

    /// Projects the canonical identity from a concrete type value.
    pub fn as_type_value(self) -> Option<TypeID> {
        match self.kind {
            ConcreteValueKind::Type(type_id) => Some(type_id),
            ConcreteValueKind::SignedInteger(_)
            | ConcreteValueKind::ProtocolConstructor(_)
            | ConcreteValueKind::ConformanceWitness(_) => None,
        }
    }

    /// Projects a signed integer as `(type, width, mathematical value)`.
    pub fn as_signed_integer(self) -> Option<(TypeID, u16, i128)> {
        match self.kind {
            ConcreteValueKind::Type(_)
            | ConcreteValueKind::ProtocolConstructor(_)
            | ConcreteValueKind::ConformanceWitness(_) => None,
            ConcreteValueKind::SignedInteger(integer) => {
                Some((integer.type_id, integer.bit_width, integer.value))
            }
        }
    }

    /// Projects the nominal identity from a protocol-constructor value.
    pub fn as_protocol_constructor(self) -> Option<ProtocolConstructorID> {
        match self.kind {
            ConcreteValueKind::ProtocolConstructor(constructor) => Some(constructor),
            ConcreteValueKind::Type(_)
            | ConcreteValueKind::SignedInteger(_)
            | ConcreteValueKind::ConformanceWitness(_) => None,
        }
    }

    /// Projects the proof identity from a conformance-witness value.
    pub fn as_conformance_witness(self) -> Option<ConformanceWitnessID> {
        match self.kind {
            ConcreteValueKind::ConformanceWitness(witness) => Some(witness),
            ConcreteValueKind::Type(_)
            | ConcreteValueKind::SignedInteger(_)
            | ConcreteValueKind::ProtocolConstructor(_) => None,
        }
    }
}

/// A compiler-known operation whose compile-time behavior is specified.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CompileTimeIntrinsic {
    /// Checked addition of two same-typed signed integers.
    IntegerAdd,
}

impl CompileTimeIntrinsic {
    pub(crate) fn arity(self) -> usize {
        match self {
            Self::IntegerAdd => 2,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct CompileTimeTermStoreID(u64);

/// Opaque address of one compound node in a compile-time term store.
///
/// Clients may copy this address as part of a [`CompileTimeTerm`], but only the
/// originating store can resolve it. The private fields prevent construction
/// of forward edges, so every successfully allocated compound term belongs to
/// an acyclic append-only graph.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CompoundCompileTimeTermID {
    store: CompileTimeTermStoreID,
    index: usize,
}

/// An ordinary term whose value is available for compile-time use.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum CompileTimeTerm {
    /// A term reduced to one exact value.
    Concrete(ConcreteValue),
    /// The value bound by one generic parameter in an unspecialized context.
    ///
    /// Generic type and value parameters use the same representation. Whether
    /// a parameter denotes a type follows from its declared type, not from a
    /// special term variant.
    RigidParameter(DeclRef),
    /// An intrinsic application or generic specialization in an owned DAG.
    Compound(CompoundCompileTimeTermID),
    /// Poisoned knowledge retained after a source diagnostic.
    Error { type_id: TypeID },
}

impl CompileTimeTerm {
    /// Creates poisoned compile-time knowledge with a contextual recovery type.
    pub fn error(recovery_type: CheckedTypeTerm) -> Self {
        Self::Error {
            type_id: recovery_type.type_id(),
        }
    }

    /// Projects the canonical identity from a concrete type value.
    pub fn as_type_value(self) -> Option<TypeID> {
        match self {
            Self::Concrete(value) => value.as_type_value(),
            Self::RigidParameter(_) | Self::Compound(_) | Self::Error { .. } => None,
        }
    }

    /// Returns the contextual type assigned to directly poisoned knowledge.
    pub fn recovery_type(self) -> Option<TypeID> {
        match self {
            Self::Error { type_id } => Some(type_id),
            Self::Concrete(_) | Self::RigidParameter(_) | Self::Compound(_) => None,
        }
    }

    /// Returns whether this handle is directly poisoned.
    ///
    /// Poison nested in a compound DAG node is discovered by normalization,
    /// because resolving a compound handle requires its originating store.
    pub fn contains_error(self) -> bool {
        matches!(self, Self::Error { .. })
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum CompoundCompileTimeTerm {
    IntrinsicApplication {
        intrinsic: CompileTimeIntrinsic,
        arguments: Box<[CompileTimeTerm]>,
    },
    Specialization {
        declaration: DeclRef,
        arguments: Box<[CompileTimeTerm]>,
    },
}

/// Failure to construct a well-formed node in a compile-time term DAG.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CompileTimeTermStoreError {
    /// An intrinsic received a number of operands outside its contract.
    WrongIntrinsicArity {
        intrinsic: CompileTimeIntrinsic,
        expected: usize,
        actual: usize,
    },
    /// A child belongs to another independently owned term store.
    CompoundChildFromAnotherStore { child: CompoundCompileTimeTermID },
    /// A child does not resolve to an earlier node in this store.
    UnknownCompoundChild { child: CompoundCompileTimeTermID },
}

impl fmt::Display for CompileTimeTermStoreError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongIntrinsicArity {
                intrinsic,
                expected,
                actual,
            } => write!(
                formatter,
                "compile-time intrinsic {intrinsic:?} expects {expected} operands but received {actual}"
            ),
            Self::CompoundChildFromAnotherStore { .. } => {
                formatter.write_str("compound compile-time child belongs to another term store")
            }
            Self::UnknownCompoundChild { .. } => {
                formatter.write_str("compound compile-time child does not resolve in this term store")
            }
        }
    }
}

impl Error for CompileTimeTermStoreError {}

/// Unique append-only owner for compound compile-time terms.
#[derive(Debug, Eq, PartialEq)]
pub struct CompileTimeTermStore {
    id: CompileTimeTermStoreID,
    compounds: Vec<CompoundCompileTimeTerm>,
    compound_ids: HashMap<CompoundCompileTimeTerm, CompoundCompileTimeTermID>,
}

impl CompileTimeTermStore {
    /// Creates an empty, independently owned term DAG.
    pub fn new() -> Self {
        static NEXT_STORE_ID: AtomicU64 = AtomicU64::new(1);

        let id = NEXT_STORE_ID
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |next| {
                next.checked_add(1)
            })
            .expect("compile-time term-store identity space exhausted");

        Self {
            id: CompileTimeTermStoreID(id),
            compounds: Vec::new(),
            compound_ids: HashMap::new(),
        }
    }

    /// Returns the number of canonical compound nodes owned by this store.
    ///
    /// Candidate-preparation tests observe this count to prove that speculative
    /// normalization did not intern a compound term before selection.
    #[cfg(test)]
    pub(crate) fn compound_term_count(&self) -> usize {
        self.compounds.len()
    }

    /// Allocates a compiler-known intrinsic application.
    pub fn intrinsic_application(
        &mut self,
        intrinsic: CompileTimeIntrinsic,
        arguments: impl IntoIterator<Item = CompileTimeTerm>,
    ) -> Result<CompileTimeTerm, CompileTimeTermStoreError> {
        let arguments = arguments.into_iter().collect::<Vec<_>>();
        let expected = intrinsic.arity();
        let actual = arguments.len();
        if actual != expected {
            return Err(CompileTimeTermStoreError::WrongIntrinsicArity {
                intrinsic,
                expected,
                actual,
            });
        }

        self.allocate(CompoundCompileTimeTerm::IntrinsicApplication {
            intrinsic,
            arguments: arguments.into_boxed_slice(),
        })
    }

    /// Allocates a symbolic specialization without performing generic checking.
    ///
    /// The semantic checker is responsible for establishing arity and argument
    /// types before calling this shape-level constructor. Normalization only
    /// substitutes and reifies the already-checked arguments.
    pub fn specialization(
        &mut self,
        declaration: DeclRef,
        arguments: impl IntoIterator<Item = CompileTimeTerm>,
    ) -> Result<CompileTimeTerm, CompileTimeTermStoreError> {
        self.allocate(CompoundCompileTimeTerm::Specialization {
            declaration,
            arguments: arguments.into_iter().collect::<Vec<_>>().into_boxed_slice(),
        })
    }

    /// Reifies canonical normal-form structure into this store's term DAG.
    ///
    /// The operation is structural and idempotent: equal normal forms select
    /// the same interned compound nodes. Type interning uses it after the
    /// declaration layer has sealed an applied nominal selection, so the term
    /// cannot drift from the specialization frame that owns the type identity.
    pub(crate) fn intern_normal_form(
        &mut self,
        normal: &CompileTimeNormalForm,
    ) -> Result<CompileTimeTerm, CompileTimeTermStoreError> {
        match normal {
            CompileTimeNormalForm::Concrete(value) => Ok(CompileTimeTerm::Concrete(*value)),
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(parameter)) => {
                Ok(CompileTimeTerm::RigidParameter(*parameter))
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic,
                arguments,
            }) => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.intern_normal_form(argument))
                    .collect::<Result<Vec<_>, _>>()?;
                self.intrinsic_application(*intrinsic, arguments)
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            }) => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.intern_normal_form(argument))
                    .collect::<Result<Vec<_>, _>>()?;
                self.specialization(*declaration, arguments)
            }
            CompileTimeNormalForm::Poisoned { type_id } => {
                Ok(CompileTimeTerm::Error { type_id: *type_id })
            }
        }
    }

    fn allocate(
        &mut self,
        compound: CompoundCompileTimeTerm,
    ) -> Result<CompileTimeTerm, CompileTimeTermStoreError> {
        for child in compound.children() {
            let CompileTimeTerm::Compound(child) = child else {
                continue;
            };
            if child.store != self.id {
                return Err(CompileTimeTermStoreError::CompoundChildFromAnotherStore {
                    child: *child,
                });
            }
            if child.index >= self.compounds.len() {
                return Err(CompileTimeTermStoreError::UnknownCompoundChild { child: *child });
            }
        }
        if let Some(existing) = self.compound_ids.get(&compound) {
            return Ok(CompileTimeTerm::Compound(*existing));
        }

        let id = CompoundCompileTimeTermID {
            store: self.id,
            index: self.compounds.len(),
        };
        self.compounds.push(compound.clone());
        let previous = self.compound_ids.insert(compound, id);
        debug_assert!(previous.is_none());
        Ok(CompileTimeTerm::Compound(id))
    }

    fn resolve(
        &self,
        id: CompoundCompileTimeTermID,
    ) -> Result<&CompoundCompileTimeTerm, CompileTimeNormalizationError> {
        if id.store != self.id {
            return Err(CompileTimeNormalizationError::CompoundTermFromAnotherStore { term: id });
        }

        self.compounds
            .get(id.index)
            .ok_or(CompileTimeNormalizationError::UnknownCompoundTerm { term: id })
    }
}

impl Default for CompileTimeTermStore {
    fn default() -> Self {
        Self::new()
    }
}

impl CompoundCompileTimeTerm {
    fn children(&self) -> &[CompileTimeTerm] {
        match self {
            Self::IntrinsicApplication { arguments, .. }
            | Self::Specialization { arguments, .. } => arguments,
        }
    }
}

/// A compile-time term checked to denote one semantic type.
///
/// `type_id` is the type denoted by the term, not the type *of* the term.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CheckedTypeTerm {
    term: CompileTimeTerm,
    type_id: TypeID,
}

impl CheckedTypeTerm {
    pub(crate) fn new(term: CompileTimeTerm, type_id: TypeID) -> Self {
        Self { term, type_id }
    }

    /// Returns the semantic identity of the type denoted by this term.
    pub fn type_id(self) -> TypeID {
        self.type_id
    }

    /// Returns the checked term in the enclosing compile-time category.
    pub fn as_compile_time_term(self) -> CompileTimeTerm {
        self.term
    }

    /// Returns whether this is recovery knowledge rather than a valid type.
    pub fn contains_error(self) -> bool {
        self.term.contains_error()
    }
}

/// Canonical result of normalizing one compile-time term.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum CompileTimeNormalForm {
    /// One exact value.
    Concrete(ConcreteValue),
    /// Well-formed symbolic structure blocked on rigid knowledge.
    Neutral(NeutralCompileTimeTerm),
    /// Recovery knowledge propagated after an earlier diagnostic.
    Poisoned { type_id: TypeID },
}

/// Unresolved structure retained by normalization.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum NeutralCompileTimeTerm {
    /// A generic parameter not replaced by the active environment.
    RigidParameter(DeclRef),
    /// An intrinsic application with at least one symbolic operand.
    IntrinsicApplication {
        intrinsic: CompileTimeIntrinsic,
        arguments: Box<[CompileTimeNormalForm]>,
    },
    /// A specialization retained in declaration and argument order.
    Specialization {
        declaration: DeclRef,
        arguments: Box<[CompileTimeNormalForm]>,
    },
}

/// Explicit substitutions used for one normalization request.
///
/// `base` identifies the canonical declaration-specialization context. The
/// overlay maps complete declaration references to values that are already in
/// normal form. Exact `DeclRef` keys ensure equally spelled parameters from
/// different binders, or from different enclosing specializations, cannot
/// capture one another.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NormalizationEnvironment {
    base: SubstitutionEnvironmentID,
    substitutions: HashMap<DeclRef, CompileTimeNormalForm>,
}

impl NormalizationEnvironment {
    /// Returns the canonical specialization environment beneath this overlay.
    pub fn base(&self) -> SubstitutionEnvironmentID {
        self.base
    }

    /// Returns a derived environment with one exact-identity substitution.
    pub fn with_substitution(&self, declaration: DeclRef, value: CompileTimeNormalForm) -> Self {
        let mut derived = self.clone();
        derived.substitutions.insert(declaration, value);
        derived
    }

    fn replacement(&self, declaration: DeclRef) -> Option<&CompileTimeNormalForm> {
        self.substitutions.get(&declaration)
    }
}

/// Outcome of crossing from normalized compile-time knowledge to a value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConcreteRecovery {
    Concrete(ConcreteValue),
    NonConcrete,
    Poisoned,
}

/// Structural definitional-equality result after normalization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DefinitionalEquality {
    Equal,
    Distinct,
    Poisoned,
}

/// Structured failure of the compile-time normalization kernel.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompileTimeNormalizationError {
    ForeignType {
        type_id: TypeID,
    },
    ForeignDeclaration {
        declaration: DeclRef,
    },
    ForeignEnvironment {
        environment: SubstitutionEnvironmentID,
    },
    CompoundTermFromAnotherStore {
        term: CompoundCompileTimeTermID,
    },
    UnknownCompoundTerm {
        term: CompoundCompileTimeTermID,
    },
    WrongIntrinsicArity {
        intrinsic: CompileTimeIntrinsic,
        expected: usize,
        actual: usize,
    },
    WrongIntrinsicOperand {
        intrinsic: CompileTimeIntrinsic,
        operand_index: usize,
        operand: CompileTimeNormalForm,
    },
    IncompatibleIntegerOperands {
        intrinsic: CompileTimeIntrinsic,
        left_type: TypeID,
        right_type: TypeID,
    },
    IntegerOverflow {
        intrinsic: CompileTimeIntrinsic,
        type_id: TypeID,
        bit_width: u16,
        left: i128,
        right: i128,
    },
    InvalidSignedIntegerWidth {
        bit_width: u16,
    },
    ConcreteSpecializationUnsupported {
        declaration: DeclRef,
    },
    TypeClassification {
        term: CompileTimeTerm,
        source: TypeStoreError,
    },
    TypeProjection {
        term: CompileTimeTerm,
        source: TypeProjectionError,
    },
    TypeUnavailable {
        term: CompileTimeTerm,
    },
    SubstitutionEnvironment {
        source: SubstitutionEnvironmentError,
    },
    ProtocolValue {
        source: ProtocolStoreError,
    },
}

impl fmt::Display for CompileTimeNormalizationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignType { .. } => {
                formatter.write_str("compile-time value uses a type from another program")
            }
            Self::ForeignDeclaration { .. } => formatter
                .write_str("compile-time term uses a declaration outside the checked program"),
            Self::ForeignEnvironment { .. } => formatter
                .write_str("normalization environment does not belong to the checked program"),
            Self::CompoundTermFromAnotherStore { .. } => {
                formatter.write_str("compound term belongs to another compile-time term store")
            }
            Self::UnknownCompoundTerm { .. } => {
                formatter.write_str("compound term does not resolve in its term store")
            }
            Self::WrongIntrinsicArity {
                intrinsic,
                expected,
                actual,
            } => write!(
                formatter,
                "compile-time intrinsic {intrinsic:?} expects {expected} operands but received {actual}"
            ),
            Self::WrongIntrinsicOperand {
                intrinsic,
                operand_index,
                ..
            } => write!(
                formatter,
                "operand {operand_index} is not valid for compile-time intrinsic {intrinsic:?}"
            ),
            Self::IncompatibleIntegerOperands { intrinsic, .. } => write!(
                formatter,
                "integer operands have incompatible types for compile-time intrinsic {intrinsic:?}"
            ),
            Self::IntegerOverflow { intrinsic, .. } => write!(
                formatter,
                "checked integer overflow while evaluating compile-time intrinsic {intrinsic:?}"
            ),
            Self::InvalidSignedIntegerWidth { bit_width } => {
                write!(formatter, "invalid signed integer width {bit_width}")
            }
            Self::ConcreteSpecializationUnsupported { .. } => formatter.write_str(
                "normalization of a fully concrete declaration specialization is not implemented",
            ),
            Self::TypeClassification { source, .. } => source.fmt(formatter),
            Self::TypeProjection { source, .. } => source.fmt(formatter),
            Self::TypeUnavailable { .. } => {
                formatter.write_str("the compile-time term's semantic type is unavailable")
            }
            Self::SubstitutionEnvironment { source } => source.fmt(formatter),
            Self::ProtocolValue { source } => source.fmt(formatter),
        }
    }
}

impl Error for CompileTimeNormalizationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::TypeClassification { source, .. } => Some(source),
            Self::TypeProjection { source, .. } => Some(source),
            Self::SubstitutionEnvironment { source } => Some(source),
            Self::ProtocolValue { source } => Some(source),
            Self::ForeignType { .. }
            | Self::ForeignDeclaration { .. }
            | Self::ForeignEnvironment { .. }
            | Self::CompoundTermFromAnotherStore { .. }
            | Self::UnknownCompoundTerm { .. }
            | Self::WrongIntrinsicArity { .. }
            | Self::WrongIntrinsicOperand { .. }
            | Self::IncompatibleIntegerOperands { .. }
            | Self::IntegerOverflow { .. }
            | Self::InvalidSignedIntegerWidth { .. }
            | Self::ConcreteSpecializationUnsupported { .. }
            | Self::TypeUnavailable { .. } => None,
        }
    }
}

/// Failure to instantiate one already-checked type under substitutions.
///
/// Normalization and type projection are intentionally separate boundaries.
/// A normal form may be valid compile-time knowledge without being one of the
/// type forms the current [`TypeStore`] can represent. Keeping that capability
/// failure distinct lets callable-signature instantiation recover without
/// treating an unsupported neutral type computation as malformed evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CheckedTypeNormalizationError {
    /// Evaluation of the checked type term itself failed.
    Normalization(CompileTimeNormalizationError),
    /// Substitution made a previously rigid fixed-array count negative.
    NegativeArrayCount {
        count: i128,
        source_parameter: Option<DeclRef>,
    },
    /// Substitution made a previously abstract array element cease to be data.
    ArrayElementIsNotDataType { source_parameter: Option<DeclRef> },
    /// A concrete or rigid normal form did not denote a type in this owner.
    TypeProjection {
        normal: CompileTimeNormalForm,
        source: TypeProjectionError,
    },
    /// Rebuilding normalized structural type data violated its owner boundary.
    ///
    TypeConstruction { source: TypeStoreError },
    /// The normal form may denote a type, but the current type store cannot
    /// project this structural compile-time form into a checked type term.
    UnsupportedNormalForm { normal: CompileTimeNormalForm },
}

impl fmt::Display for CheckedTypeNormalizationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Normalization(source) => source.fmt(formatter),
            Self::NegativeArrayCount { .. } => {
                formatter.write_str("fixed-array element count must be non-negative")
            }
            Self::ArrayElementIsNotDataType { .. } => {
                formatter.write_str("fixed-array element must be a data type")
            }
            Self::TypeProjection { source, .. } => source.fmt(formatter),
            Self::TypeConstruction { source } => source.fmt(formatter),
            Self::UnsupportedNormalForm { .. } => formatter.write_str(
                "normalized compile-time structure cannot yet be represented as a checked type",
            ),
        }
    }
}

impl Error for CheckedTypeNormalizationError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Normalization(source) => Some(source),
            Self::NegativeArrayCount { .. } | Self::ArrayElementIsNotDataType { .. } => None,
            Self::TypeProjection { source, .. } => Some(source),
            Self::TypeConstruction { source } => Some(source),
            Self::UnsupportedNormalForm { .. } => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum EvaluationValue {
    Concrete(ConcreteValue),
    Neutral(NeutralCompileTimeTerm),
    Poisoned { type_id: TypeID },
}

/// Program-owned normalization service for the compile-time semantic kernel.
pub struct CompileTimeNormalizer<'a> {
    types: &'a TypeStore,
    declarations: &'a DeclarationIndex,
    protocols: &'a ProtocolStore,
    semantic_database: &'a SemanticDatabase,
    terms: &'a CompileTimeTermStore,
}

impl<'a> CompileTimeNormalizer<'a> {
    pub(crate) fn new(
        types: &'a TypeStore,
        declarations: &'a DeclarationIndex,
        protocols: &'a ProtocolStore,
        semantic_database: &'a SemanticDatabase,
        terms: &'a CompileTimeTermStore,
    ) -> Self {
        assert!(
            protocols.shares_program_with(types, declarations),
            "compile-time normalization requires one coherent semantic-program owner"
        );
        Self {
            types,
            declarations,
            protocols,
            semantic_database,
            terms,
        }
    }

    /// Returns the environment for an unspecialized program context.
    pub fn empty_environment(&self) -> NormalizationEnvironment {
        self.environment_for(self.declarations.empty_substitutions())
            .expect("the declaration index must retain its canonical empty environment")
    }

    /// Creates a normalization overlay above one canonical specialization.
    ///
    /// The base is semantically active: rigid generic parameters first consult
    /// explicit overlay entries and then walk the canonical parent-linked
    /// frames represented by this identity. Keeping construction checked makes
    /// a normalization environment safe to pass between independent semantic
    /// services without exposing its substitution map.
    pub fn environment_for(
        &self,
        base: SubstitutionEnvironmentID,
    ) -> Result<NormalizationEnvironment, CompileTimeNormalizationError> {
        if self.declarations.substitution_environment(base).is_none() {
            return Err(CompileTimeNormalizationError::ForeignEnvironment { environment: base });
        }

        Ok(NormalizationEnvironment {
            base,
            substitutions: HashMap::new(),
        })
    }

    /// Normalizes one term under explicit declaration substitutions.
    pub fn normalize(
        &self,
        term: CompileTimeTerm,
        environment: &NormalizationEnvironment,
    ) -> Result<CompileTimeNormalForm, CompileTimeNormalizationError> {
        self.validate_environment(environment)?;
        self.evaluate(term, environment).map(Self::reify)
    }

    /// Re-normalizes canonical knowledge beneath an additional environment.
    ///
    /// Protocol requirements are stored as normal forms because their generic
    /// declaration has already been checked parametrically. Applying that
    /// declaration must nevertheless replace its rigid telescope parameters
    /// before conformance lookup. Keeping that operation in the normalization
    /// kernel ensures nested neutral structure receives the same validation and
    /// reduction rules as an ordinary compile-time term.
    pub(crate) fn normalize_normal_form(
        &self,
        normal: &CompileTimeNormalForm,
        environment: &NormalizationEnvironment,
    ) -> Result<CompileTimeNormalForm, CompileTimeNormalizationError> {
        self.validate_environment(environment)?;
        self.evaluate_normal_form_in_environment(normal, environment)
            .map(Self::reify)
    }

    /// Instantiates a checked type under one normalization environment.
    ///
    /// Function and tuple types are canonical concrete values at their outer
    /// edge, but their descriptors can contain rigid children. They are
    /// recursively instantiated and re-interned before the atomic normalization
    /// path so a substitution cannot leave stale binders hidden behind a
    /// concrete `TypeID`. Authenticated fixed arrays and applied nominal types
    /// similarly normalize the arguments that determine their identity. An
    /// exact application already present in the type store projects back to its
    /// canonical type; otherwise its compound normal form remains a deliberate
    /// capability boundary until candidate selection can materialize it without
    /// publishing state for rejected overloads. Poison preserves the program's
    /// ordinary error type.
    ///
    pub(crate) fn normalize_checked_type(
        &self,
        checked_type: CheckedTypeTerm,
        environment: &NormalizationEnvironment,
    ) -> Result<CheckedTypeTerm, CheckedTypeNormalizationError> {
        if let Some(function_type) = self.types.function_type_data(checked_type) {
            let parameters = function_type
                .parameters()
                .iter()
                .map(|parameter| {
                    self.normalize_checked_type(parameter.checked_type(), environment)
                        .map(|checked_type| {
                            crate::CallableParameterSignature::new(
                                parameter.external_label().map(str::to_owned),
                                parameter.passing_mode(),
                                checked_type,
                            )
                        })
                })
                .collect::<Result<Vec<_>, _>>()?;
            let result_type =
                self.normalize_checked_type(function_type.result_type(), environment)?;

            return self
                .types
                .intern_function_type(parameters, function_type.effects(), result_type)
                .map_err(|source| CheckedTypeNormalizationError::TypeConstruction { source });
        }

        if let Some(tuple_type) = self.types.tuple_type_data(checked_type) {
            let elements = tuple_type
                .elements()
                .iter()
                .map(|element| self.normalize_checked_type(*element, environment))
                .collect::<Result<Vec<_>, _>>()?;

            return self
                .types
                .intern_tuple_type(elements)
                .map_err(|source| CheckedTypeNormalizationError::TypeConstruction { source });
        }

        let normal = if matches!(
            self.types.data(checked_type.type_id()),
            Some(TypeData::Array(_) | TypeData::Struct(_) | TypeData::Enum(_))
        ) {
            self.normalize_applied_checked_type(checked_type, environment)?
        } else {
            self.normalize(checked_type.as_compile_time_term(), environment)
                .map_err(CheckedTypeNormalizationError::Normalization)?
        };

        let term = match normal {
            CompileTimeNormalForm::Concrete(value) => CompileTimeTerm::Concrete(value),
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
                CompileTimeTerm::RigidParameter(declaration)
            }
            CompileTimeNormalForm::Poisoned { .. } => return Ok(self.types.error()),
            normal @ CompileTimeNormalForm::Neutral(
                NeutralCompileTimeTerm::IntrinsicApplication { .. }
                | NeutralCompileTimeTerm::Specialization { .. },
            ) => {
                if let Some(projected) = self.types.project_type_normal_form(&normal) {
                    return Ok(projected);
                }
                return Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal });
            }
        };

        self.types.project_type_term(term).map_err(|source| {
            let normal = match term {
                CompileTimeTerm::Concrete(value) => CompileTimeNormalForm::Concrete(value),
                CompileTimeTerm::RigidParameter(declaration) => CompileTimeNormalForm::Neutral(
                    NeutralCompileTimeTerm::RigidParameter(declaration),
                ),
                CompileTimeTerm::Compound(_) | CompileTimeTerm::Error { .. } => {
                    unreachable!("only projectable normal-form cases reach type projection")
                }
            };

            CheckedTypeNormalizationError::TypeProjection { normal, source }
        })
    }

    /// Normalizes type-valued arguments hidden beneath one applied type.
    ///
    /// A tuple or function type has a concrete outer `TypeID` even while its
    /// descriptor contains rigid children. When such a type is passed as a
    /// generic argument, ordinary compile-time evaluation correctly treats the
    /// concrete value as atomic and therefore cannot see those children. The
    /// checked-type boundary has the stronger proof needed to descend through
    /// them. Reifying each normalized type argument before rebuilding the
    /// specialization keeps that distinction local. A valid child normal form
    /// that has not yet acquired a canonical type remains nested in the outer
    /// normal form, allowing speculative clients to prepare dependencies
    /// without publishing either one. Non-type generic arguments continue
    /// through ordinary compile-time normalization.
    fn normalize_applied_checked_type(
        &self,
        checked_type: CheckedTypeTerm,
        environment: &NormalizationEnvironment,
    ) -> Result<CompileTimeNormalForm, CheckedTypeNormalizationError> {
        let CompileTimeTerm::Compound(compound) = checked_type.as_compile_time_term() else {
            return self
                .normalize(checked_type.as_compile_time_term(), environment)
                .map_err(CheckedTypeNormalizationError::Normalization);
        };
        let CompoundCompileTimeTerm::Specialization {
            declaration,
            arguments,
        } = self
            .terms
            .resolve(compound)
            .map_err(CheckedTypeNormalizationError::Normalization)?
        else {
            return self
                .normalize(checked_type.as_compile_time_term(), environment)
                .map_err(CheckedTypeNormalizationError::Normalization);
        };

        let empty_environment = self.empty_environment();
        let mut normalized_arguments = Vec::with_capacity(arguments.len());
        for argument in arguments.iter().copied() {
            let normal = match self.types.project_type_term(argument) {
                Ok(argument_type) => {
                    match self.normalize_checked_type(argument_type, environment) {
                        Ok(normalized_type) => self
                            .normalize(normalized_type.as_compile_time_term(), &empty_environment)
                            .map_err(CheckedTypeNormalizationError::Normalization)?,
                        Err(CheckedTypeNormalizationError::UnsupportedNormalForm { normal }) => {
                            normal
                        }
                        Err(source) => return Err(source),
                    }
                }
                Err(TypeProjectionError::NotAType) => self
                    .normalize(argument, environment)
                    .map_err(CheckedTypeNormalizationError::Normalization)?,
                Err(source) => {
                    let normal = self
                        .normalize(argument, environment)
                        .map_err(CheckedTypeNormalizationError::Normalization)?;
                    return Err(CheckedTypeNormalizationError::TypeProjection { normal, source });
                }
            };
            normalized_arguments.push(normal);
        }

        Ok(CompileTimeNormalForm::Neutral(
            NeutralCompileTimeTerm::Specialization {
                declaration: *declaration,
                arguments: normalized_arguments.into_boxed_slice(),
            },
        ))
    }

    /// Compares normalized structure without invoking any other type relation.
    pub fn definitionally_equal(
        &self,
        left: CompileTimeTerm,
        left_environment: &NormalizationEnvironment,
        right: CompileTimeTerm,
        right_environment: &NormalizationEnvironment,
    ) -> Result<DefinitionalEquality, CompileTimeNormalizationError> {
        let left = self.normalize(left, left_environment)?;
        if matches!(left, CompileTimeNormalForm::Poisoned { .. }) {
            return Ok(DefinitionalEquality::Poisoned);
        }
        let right = self.normalize(right, right_environment)?;

        if matches!(right, CompileTimeNormalForm::Poisoned { .. }) {
            Ok(DefinitionalEquality::Poisoned)
        } else if left == right {
            Ok(DefinitionalEquality::Equal)
        } else {
            Ok(DefinitionalEquality::Distinct)
        }
    }

    /// Attempts the explicit normal-form-to-concrete boundary crossing.
    pub fn recover_concrete(&self, normal: &CompileTimeNormalForm) -> ConcreteRecovery {
        match normal {
            CompileTimeNormalForm::Concrete(value) => ConcreteRecovery::Concrete(*value),
            CompileTimeNormalForm::Neutral(_) => ConcreteRecovery::NonConcrete,
            CompileTimeNormalForm::Poisoned { .. } => ConcreteRecovery::Poisoned,
        }
    }

    fn evaluate(
        &self,
        term: CompileTimeTerm,
        environment: &NormalizationEnvironment,
    ) -> Result<EvaluationValue, CompileTimeNormalizationError> {
        match term {
            CompileTimeTerm::Concrete(value) => {
                self.validate_concrete(value)?;
                Ok(EvaluationValue::Concrete(value))
            }
            CompileTimeTerm::RigidParameter(declaration) => {
                self.validate_declaration(declaration)?;
                if let Some(replacement) = environment.replacement(declaration) {
                    self.evaluate_normal_form(replacement)
                } else if let Some(replacement) = self
                    .declarations
                    .substitution_for_generic_parameter(environment.base, declaration)
                    .map_err(
                        |source| CompileTimeNormalizationError::SubstitutionEnvironment { source },
                    )?
                {
                    self.evaluate_normal_form(replacement)
                } else {
                    Ok(EvaluationValue::Neutral(
                        NeutralCompileTimeTerm::RigidParameter(declaration),
                    ))
                }
            }
            CompileTimeTerm::Compound(id) => match self.terms.resolve(id)? {
                CompoundCompileTimeTerm::IntrinsicApplication {
                    intrinsic,
                    arguments,
                } => self.evaluate_intrinsic(*intrinsic, arguments, environment),
                CompoundCompileTimeTerm::Specialization {
                    declaration,
                    arguments,
                } => self.evaluate_specialization(*declaration, arguments, environment),
            },
            CompileTimeTerm::Error { type_id } => {
                self.validate_type(type_id)?;
                Ok(EvaluationValue::Poisoned { type_id })
            }
        }
    }

    fn evaluate_intrinsic(
        &self,
        intrinsic: CompileTimeIntrinsic,
        arguments: &[CompileTimeTerm],
        environment: &NormalizationEnvironment,
    ) -> Result<EvaluationValue, CompileTimeNormalizationError> {
        let mut normal_arguments = Vec::with_capacity(arguments.len());
        for argument in arguments.iter().copied() {
            let value = self.evaluate(argument, environment)?;
            if let EvaluationValue::Poisoned { type_id } = value {
                return Ok(EvaluationValue::Poisoned { type_id });
            }

            normal_arguments.push(Self::reify(value));
        }
        self.evaluate_normal_intrinsic(intrinsic, normal_arguments.into_boxed_slice())
    }

    fn evaluate_normal_intrinsic(
        &self,
        intrinsic: CompileTimeIntrinsic,
        arguments: Box<[CompileTimeNormalForm]>,
    ) -> Result<EvaluationValue, CompileTimeNormalizationError> {
        let expected = intrinsic.arity();
        if arguments.len() != expected {
            return Err(CompileTimeNormalizationError::WrongIntrinsicArity {
                intrinsic,
                expected,
                actual: arguments.len(),
            });
        }

        for (operand_index, normal) in arguments.iter().enumerate() {
            self.validate_intrinsic_operand(intrinsic, operand_index, normal)?;
        }

        match intrinsic {
            CompileTimeIntrinsic::IntegerAdd => self.evaluate_integer_add(arguments),
        }
    }

    fn evaluate_integer_add(
        &self,
        arguments: Box<[CompileTimeNormalForm]>,
    ) -> Result<EvaluationValue, CompileTimeNormalizationError> {
        let [left, right] = arguments.as_ref() else {
            unreachable!("term-store construction enforces intrinsic arity");
        };
        let (
            CompileTimeNormalForm::Concrete(left_value),
            CompileTimeNormalForm::Concrete(right_value),
        ) = (left, right)
        else {
            return Ok(EvaluationValue::Neutral(
                NeutralCompileTimeTerm::IntrinsicApplication {
                    intrinsic: CompileTimeIntrinsic::IntegerAdd,
                    arguments,
                },
            ));
        };
        let left_integer = self
            .signed_integer(*left_value)
            .expect("integer operands were validated before intrinsic evaluation");
        let right_integer = self
            .signed_integer(*right_value)
            .expect("integer operands were validated before intrinsic evaluation");

        if left_integer.type_id != right_integer.type_id
            || left_integer.bit_width != right_integer.bit_width
        {
            return Err(CompileTimeNormalizationError::IncompatibleIntegerOperands {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                left_type: left_integer.type_id,
                right_type: right_integer.type_id,
            });
        }

        let Some(sum) = left_integer.value.checked_add(right_integer.value) else {
            return Err(self.integer_overflow(left_integer, right_integer));
        };
        if !signed_integer_contains(left_integer.bit_width, sum)? {
            return Err(self.integer_overflow(left_integer, right_integer));
        }

        Ok(EvaluationValue::Concrete(ConcreteValue {
            kind: ConcreteValueKind::SignedInteger(SignedIntegerValue {
                type_id: left_integer.type_id,
                bit_width: left_integer.bit_width,
                value: sum,
            }),
        }))
    }

    fn evaluate_specialization(
        &self,
        declaration: DeclRef,
        arguments: &[CompileTimeTerm],
        environment: &NormalizationEnvironment,
    ) -> Result<EvaluationValue, CompileTimeNormalizationError> {
        self.validate_declaration(declaration)?;
        let mut normal_arguments = Vec::with_capacity(arguments.len());
        for argument in arguments.iter().copied() {
            let value = self.evaluate(argument, environment)?;
            if let EvaluationValue::Poisoned { type_id } = value {
                return Ok(EvaluationValue::Poisoned { type_id });
            }
            normal_arguments.push(Self::reify(value));
        }

        self.evaluate_normal_specialization(declaration, normal_arguments.into_boxed_slice())
    }

    fn evaluate_normal_specialization(
        &self,
        declaration: DeclRef,
        arguments: Box<[CompileTimeNormalForm]>,
    ) -> Result<EvaluationValue, CompileTimeNormalizationError> {
        // A declaration specialization is canonical compile-time structure
        // even when all of its arguments are concrete. Whether that structure
        // denotes an applied nominal type is decided by the semantic layer
        // that owns declaration environments and type interning; normalization
        // must not erase it or reject the closed case before that layer can act.
        Ok(EvaluationValue::Neutral(
            NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            },
        ))
    }

    fn validate_environment(
        &self,
        environment: &NormalizationEnvironment,
    ) -> Result<(), CompileTimeNormalizationError> {
        if self
            .declarations
            .substitution_environment(environment.base)
            .is_none()
        {
            return Err(CompileTimeNormalizationError::ForeignEnvironment {
                environment: environment.base,
            });
        }

        for (declaration, value) in &environment.substitutions {
            self.validate_declaration(*declaration)?;
            self.evaluate_normal_form(value)?;
        }
        Ok(())
    }

    /// Re-evaluates an externally representable normal form at a trust boundary.
    ///
    /// Normal-form variants are public so clients can inspect and compose
    /// explicit substitution environments. That representation alone is not
    /// proof of canonicity: a client can spell a reducible intrinsic or nest
    /// poison beneath a neutral node. Re-evaluation both validates ownership
    /// and restores the invariants expected by the normalization kernel.
    fn evaluate_normal_form(
        &self,
        normal: &CompileTimeNormalForm,
    ) -> Result<EvaluationValue, CompileTimeNormalizationError> {
        match normal {
            CompileTimeNormalForm::Concrete(value) => {
                self.validate_concrete(*value)?;
                Ok(EvaluationValue::Concrete(*value))
            }
            CompileTimeNormalForm::Poisoned { type_id } => {
                self.validate_type(*type_id)?;
                Ok(EvaluationValue::Poisoned { type_id: *type_id })
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
                self.validate_declaration(*declaration)?;
                Ok(EvaluationValue::Neutral(
                    NeutralCompileTimeTerm::RigidParameter(*declaration),
                ))
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic,
                arguments,
            }) => {
                let mut canonical_arguments = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let value = self.evaluate_normal_form(argument)?;
                    if let EvaluationValue::Poisoned { type_id } = value {
                        return Ok(EvaluationValue::Poisoned { type_id });
                    }
                    canonical_arguments.push(Self::reify(value));
                }

                self.evaluate_normal_intrinsic(*intrinsic, canonical_arguments.into_boxed_slice())
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            }) => {
                self.validate_declaration(*declaration)?;
                let mut canonical_arguments = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let value = self.evaluate_normal_form(argument)?;
                    if let EvaluationValue::Poisoned { type_id } = value {
                        return Ok(EvaluationValue::Poisoned { type_id });
                    }
                    canonical_arguments.push(Self::reify(value));
                }

                self.evaluate_normal_specialization(
                    *declaration,
                    canonical_arguments.into_boxed_slice(),
                )
            }
        }
    }

    /// Evaluates externally representable knowledge while honoring one
    /// specialization environment.
    ///
    /// Values stored in an environment are already canonical in their parent
    /// context. We therefore validate and re-evaluate a replacement, but do not
    /// recursively reinterpret it through the child's telescope map. This is
    /// the same capture-avoiding boundary used when [`Self::evaluate`] replaces
    /// a rigid term.
    fn evaluate_normal_form_in_environment(
        &self,
        normal: &CompileTimeNormalForm,
        environment: &NormalizationEnvironment,
    ) -> Result<EvaluationValue, CompileTimeNormalizationError> {
        match normal {
            CompileTimeNormalForm::Concrete(_) | CompileTimeNormalForm::Poisoned { .. } => {
                self.evaluate_normal_form(normal)
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
                self.validate_declaration(*declaration)?;
                if let Some(replacement) = environment.replacement(*declaration) {
                    self.evaluate_normal_form(replacement)
                } else if let Some(replacement) = self
                    .declarations
                    .substitution_for_generic_parameter(environment.base, *declaration)
                    .map_err(
                        |source| CompileTimeNormalizationError::SubstitutionEnvironment { source },
                    )?
                {
                    self.evaluate_normal_form(replacement)
                } else {
                    Ok(EvaluationValue::Neutral(
                        NeutralCompileTimeTerm::RigidParameter(*declaration),
                    ))
                }
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic,
                arguments,
            }) => {
                let mut canonical_arguments = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let value = self.evaluate_normal_form_in_environment(argument, environment)?;
                    if let EvaluationValue::Poisoned { type_id } = value {
                        return Ok(EvaluationValue::Poisoned { type_id });
                    }
                    canonical_arguments.push(Self::reify(value));
                }
                self.evaluate_normal_intrinsic(*intrinsic, canonical_arguments.into_boxed_slice())
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            }) => {
                self.validate_declaration(*declaration)?;
                let mut canonical_arguments = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let value = self.evaluate_normal_form_in_environment(argument, environment)?;
                    if let EvaluationValue::Poisoned { type_id } = value {
                        return Ok(EvaluationValue::Poisoned { type_id });
                    }
                    canonical_arguments.push(Self::reify(value));
                }
                self.evaluate_normal_specialization(
                    *declaration,
                    canonical_arguments.into_boxed_slice(),
                )
            }
        }
    }

    fn validate_intrinsic_operand(
        &self,
        intrinsic: CompileTimeIntrinsic,
        operand_index: usize,
        operand: &CompileTimeNormalForm,
    ) -> Result<(), CompileTimeNormalizationError> {
        match (intrinsic, operand) {
            (CompileTimeIntrinsic::IntegerAdd, operand)
                if self.is_supported_integer_operand(operand) =>
            {
                Ok(())
            }
            (_, CompileTimeNormalForm::Poisoned { .. }) => {
                unreachable!("poison is propagated before operand validation")
            }
            _ => Err(CompileTimeNormalizationError::WrongIntrinsicOperand {
                intrinsic,
                operand_index,
                operand: operand.clone(),
            }),
        }
    }

    /// Returns whether a canonical operand carries the kernel's current
    /// compile-time integer type, including when its value remains symbolic.
    ///
    /// Neutral syntax deliberately does not manufacture a type. Rigid terms
    /// recover their checked declaration type from the durable generic
    /// signature fact, while intrinsic applications inherit the result type
    /// established by recursively validating their own operands. Generic
    /// specializations remain unsupported here until specialization checking
    /// can expose their instantiated result types.
    fn is_supported_integer_operand(&self, operand: &CompileTimeNormalForm) -> bool {
        match operand {
            CompileTimeNormalForm::Concrete(value) => {
                value
                    .as_signed_integer()
                    .is_some_and(|(type_id, bit_width, _)| {
                        type_id == self.types.int32().type_id() && bit_width == 32
                    })
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
                self.rigid_parameter_declared_type(*declaration)
                    .is_some_and(|declared_type| {
                        self.types.is_builtin(declared_type, BuiltinType::Int32)
                    })
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
                arguments,
            }) => arguments
                .iter()
                .all(|argument| self.is_supported_integer_operand(argument)),
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization { .. })
            | CompileTimeNormalForm::Poisoned { .. } => false,
        }
    }

    fn rigid_parameter_declared_type(&self, declaration: DeclRef) -> Option<CheckedTypeTerm> {
        self.rigid_parameter_signature(declaration)
            .map(|(_, parameter)| parameter.declared_type())
    }

    /// Finds the parametric signature slot behind one contextual parameter.
    ///
    /// Checked source stores one reusable signature template. Selecting that
    /// generic below an outer specialization changes complete `DeclRef`s but
    /// deliberately does not clone semantic facts. Content identity therefore
    /// locates the stable slot, while the caller's environment supplies its
    /// contextual substitutions.
    fn rigid_parameter_signature(
        &self,
        declaration: DeclRef,
    ) -> Option<(&GenericSignature, GenericParameterSignature)> {
        let parameter = self.declarations.content(declaration.content())?;
        let DeclContentKind::GenericParameter(parameter) = parameter.kind() else {
            return None;
        };
        let exact_generic = DeclRef::new(parameter.generic_content(), declaration.substitutions());
        let template_generic = self
            .declarations
            .reference_to_content(parameter.generic_content());

        [exact_generic, template_generic]
            .into_iter()
            .find_map(|generic| {
                let record = self
                    .semantic_database
                    .record(SemanticQuery::GenericSignature(generic))?;
                let SemanticFact::GenericSignature(signature) = record.fact() else {
                    return None;
                };

                let parameter =
                    signature.parameters().iter().copied().find(|candidate| {
                        candidate.declaration().content() == declaration.content()
                    })?;

                Some((signature, parameter))
            })
    }

    fn normalize_rigid_parameter_type(
        &self,
        declaration: DeclRef,
        environment: &NormalizationEnvironment,
    ) -> Result<CompileTimeNormalForm, CompileTimeNormalizationError> {
        let (signature, parameter) = self.rigid_parameter_signature(declaration).ok_or(
            CompileTimeNormalizationError::TypeUnavailable {
                term: CompileTimeTerm::RigidParameter(declaration),
            },
        )?;
        let mut type_environment = environment.clone();

        // A contextual parameter such as `V@Foo<Int32>` is found through the
        // reusable empty-context signature slot `V@Empty`. Rebind every slot
        // to the selected generic's parent, obtain any argument supplied by the
        // active canonical frame, and expose that value under the template key
        // used inside dependent declared types such as `V: T`.
        for template_parameter in signature.parameters().iter().copied() {
            let contextual_parameter = DeclRef::new(
                template_parameter.declaration().content(),
                declaration.substitutions(),
            );
            let Some(argument) = self
                .declarations
                .substitution_for_generic_parameter(environment.base, contextual_parameter)
                .map_err(
                    |source| CompileTimeNormalizationError::SubstitutionEnvironment { source },
                )?
            else {
                continue;
            };

            type_environment = type_environment
                .with_substitution(template_parameter.declaration(), argument.clone());
        }

        self.normalize(
            parameter.declared_type().as_compile_time_term(),
            &type_environment,
        )
    }

    /// Normalizes the semantic type of one already compile-time term.
    ///
    /// This is the typed boundary used by generic specialization. It does not
    /// infer whether an arbitrary runtime expression can become compile-time;
    /// callers must already have crossed that evaluation-category boundary.
    /// The result is itself a normal compile-time term because parameter types
    /// may depend on enclosing specialization arguments.
    pub(crate) fn normalize_type_of(
        &self,
        term: CompileTimeTerm,
        environment: &NormalizationEnvironment,
    ) -> Result<CompileTimeNormalForm, CompileTimeNormalizationError> {
        let normalized_value = self.normalize(term, environment)?;
        if let CompileTimeNormalForm::Poisoned { type_id } = &normalized_value {
            return Ok(CompileTimeNormalForm::Poisoned { type_id: *type_id });
        }

        let type_term = match term {
            CompileTimeTerm::Concrete(value) => {
                if let Some((type_id, _, _)) = value.as_signed_integer() {
                    CheckedTypeTerm::new(
                        CompileTimeTerm::Concrete(ConcreteValue::type_value(type_id)),
                        type_id,
                    )
                } else if value.as_protocol_constructor().is_some() {
                    self.types.universe(UniverseLevel::new(1))
                } else if let Some(witness) = value.as_conformance_witness() {
                    let witness = self.protocols.witness(witness).ok_or_else(|| {
                        CompileTimeNormalizationError::ProtocolValue {
                            source: self
                                .protocols
                                .witness_value(witness)
                                .expect_err("an unresolved witness value should be rejected"),
                        }
                    })?;
                    self.protocols
                        .proposition(witness.proposition())
                        .expect("an interned witness retains its proposition")
                        .checked_type()
                } else {
                    let denoted_type = self.types.project_type_term(term).map_err(|source| {
                        CompileTimeNormalizationError::TypeProjection { term, source }
                    })?;
                    self.types
                        .most_specific_type_of(denoted_type)
                        .map_err(|source| CompileTimeNormalizationError::TypeClassification {
                            term,
                            source,
                        })?
                }
            }
            CompileTimeTerm::RigidParameter(declaration) => {
                return self.normalize_rigid_parameter_type(declaration, environment);
            }
            CompileTimeTerm::Compound(id) => match self.terms.resolve(id)? {
                CompoundCompileTimeTerm::IntrinsicApplication {
                    intrinsic: CompileTimeIntrinsic::IntegerAdd,
                    ..
                } => self.types.int32(),
                CompoundCompileTimeTerm::Specialization { .. } => {
                    let denoted_type = self.types.project_type_term(term).map_err(|source| {
                        CompileTimeNormalizationError::TypeProjection { term, source }
                    })?;
                    self.types
                        .most_specific_type_of(denoted_type)
                        .map_err(|source| CompileTimeNormalizationError::TypeClassification {
                            term,
                            source,
                        })?
                }
            },
            CompileTimeTerm::Error { type_id } => {
                return Ok(CompileTimeNormalForm::Poisoned { type_id });
            }
        };

        self.normalize(type_term.as_compile_time_term(), environment)
    }

    fn validate_concrete(&self, value: ConcreteValue) -> Result<(), CompileTimeNormalizationError> {
        match value.kind {
            ConcreteValueKind::Type(type_id) => self.validate_type(type_id),
            ConcreteValueKind::SignedInteger(integer) => {
                self.validate_type(integer.type_id)?;
                if signed_integer_contains(integer.bit_width, integer.value)? {
                    Ok(())
                } else {
                    Err(CompileTimeNormalizationError::IntegerOverflow {
                        intrinsic: CompileTimeIntrinsic::IntegerAdd,
                        type_id: integer.type_id,
                        bit_width: integer.bit_width,
                        left: integer.value,
                        right: 0,
                    })
                }
            }
            ConcreteValueKind::ProtocolConstructor(constructor) => self
                .protocols
                .constructor_value(constructor)
                .map(|_| ())
                .map_err(|source| CompileTimeNormalizationError::ProtocolValue { source }),
            ConcreteValueKind::ConformanceWitness(witness) => self
                .protocols
                .witness_value(witness)
                .map(|_| ())
                .map_err(|source| CompileTimeNormalizationError::ProtocolValue { source }),
        }
    }

    fn validate_type(&self, type_id: TypeID) -> Result<(), CompileTimeNormalizationError> {
        if self.types.owns(type_id) && self.types.data(type_id).is_some() {
            Ok(())
        } else {
            Err(CompileTimeNormalizationError::ForeignType { type_id })
        }
    }

    fn validate_declaration(
        &self,
        declaration: DeclRef,
    ) -> Result<(), CompileTimeNormalizationError> {
        if self.declarations.contains_reference(declaration) {
            Ok(())
        } else {
            Err(CompileTimeNormalizationError::ForeignDeclaration { declaration })
        }
    }

    fn signed_integer(&self, value: ConcreteValue) -> Option<SignedIntegerValue> {
        match value.kind {
            ConcreteValueKind::SignedInteger(integer) => Some(integer),
            ConcreteValueKind::Type(_)
            | ConcreteValueKind::ProtocolConstructor(_)
            | ConcreteValueKind::ConformanceWitness(_) => None,
        }
    }

    fn integer_overflow(
        &self,
        left: SignedIntegerValue,
        right: SignedIntegerValue,
    ) -> CompileTimeNormalizationError {
        CompileTimeNormalizationError::IntegerOverflow {
            intrinsic: CompileTimeIntrinsic::IntegerAdd,
            type_id: left.type_id,
            bit_width: left.bit_width,
            left: left.value,
            right: right.value,
        }
    }

    fn reify(value: EvaluationValue) -> CompileTimeNormalForm {
        match value {
            EvaluationValue::Concrete(value) => CompileTimeNormalForm::Concrete(value),
            EvaluationValue::Neutral(neutral) => CompileTimeNormalForm::Neutral(neutral),
            EvaluationValue::Poisoned { type_id } => CompileTimeNormalForm::Poisoned { type_id },
        }
    }
}

fn signed_integer_contains(
    bit_width: u16,
    value: i128,
) -> Result<bool, CompileTimeNormalizationError> {
    match bit_width {
        0 | 129.. => Err(CompileTimeNormalizationError::InvalidSignedIntegerWidth { bit_width }),
        128 => Ok(true),
        _ => {
            let magnitude_bit = u32::from(bit_width - 1);
            let minimum = -(1_i128 << magnitude_bit);
            let maximum = (1_i128 << magnitude_bit) - 1;
            Ok((minimum..=maximum).contains(&value))
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::identity::{DeclContentID, SemanticProgramID, SubstitutionEnvironmentID};

    use super::{CompileTimeTermStore, CompileTimeTermStoreError, DeclRef};

    #[test]
    fn compound_allocation_rejects_a_child_from_another_store() {
        let program = SemanticProgramID::fresh();
        let declaration = DeclRef::new(
            DeclContentID::new(program, 0),
            SubstitutionEnvironmentID::new(program, 0),
        );
        let mut first = CompileTimeTermStore::new();
        let foreign_child = first
            .specialization(declaration, [])
            .expect("a leaf specialization should allocate");
        let mut second = CompileTimeTermStore::new();

        let error = second
            .specialization(declaration, [foreign_child])
            .expect_err("one term store must not acquire another store's DAG node");

        assert!(matches!(
            error,
            CompileTimeTermStoreError::CompoundChildFromAnotherStore { .. }
        ));
    }
}
