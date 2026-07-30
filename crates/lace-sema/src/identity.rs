//! Opaque identities owned by one semantic-program revision.
//!
//! Every handle carries a program identity plus either an append-only table
//! index or a compact structural address. The program component prevents an ID
//! copied from one compile input or checking request from accidentally
//! resolving to unrelated data in another semantic store. These identities
//! are process-local and deliberately do not persist across compiler runs.

use std::sync::atomic::{AtomicU64, Ordering};

use crate::types::{BuiltinType, UniverseLevel};

static NEXT_SEMANTIC_PROGRAM_ID: AtomicU64 = AtomicU64::new(1);

/// Identifies one semantic-program revision within the current compiler process.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SemanticProgramID(u64);

impl SemanticProgramID {
    pub(crate) fn fresh() -> Self {
        Self(NEXT_SEMANTIC_PROGRAM_ID.fetch_add(1, Ordering::Relaxed))
    }
}

// ## Semantic Type Identity
//
// Builtin types and universes already have compact canonical descriptions, so
// assigning them append-only indexes would add a mutable lookup to operations
// such as taking `Universe(N)` to `Universe(N + 1)`. Composite types instead
// need an interned address. `TypeID` combines both representations behind one
// owner-aware handle: structural addresses cover the closed bootstrap
// vocabulary, while arena indexes address canonical symbolic and composite
// data owned by the same
// [`crate::types::TypeStore`].
//

/// The canonical address of one semantic type within a program owner.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum TypeAddress {
    /// Poisoned type knowledge used after a source diagnostic.
    Error,
    /// One compiler-known type from the bootstrap vocabulary.
    Builtin(BuiltinType),
    /// One member of the finitely represented universe tower.
    Universe(UniverseLevel),
    /// One interned symbolic or composite type.
    ///
    Interned(usize),
}

/// Identifies one canonical semantic type in a semantic-program revision.
///
/// Equality includes the program owner. Two programs may describe structurally
/// identical types, but their handles cannot accidentally resolve through one
/// another's declaration or type store.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TypeID {
    program: SemanticProgramID,
    address: TypeAddress,
}

impl TypeID {
    pub(crate) fn new(program: SemanticProgramID, address: TypeAddress) -> Self {
        Self { program, address }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns whether two type identities belong to the same semantic revision.
    pub(crate) fn shares_program_with(self, other: Self) -> bool {
        self.program == other.program
    }

    pub(crate) fn address(self) -> TypeAddress {
        self.address
    }
}

/// Identifies one canonical function-type descriptor in a semantic revision.
///
/// This handle is intentionally separate from [`TypeID`]. A `TypeID` answers
/// which semantic type a term denotes, while `FunctionTypeID` addresses the
/// recursive structure used to inspect that type. Both carry the same program
/// owner so an arena position can never be reinterpreted by another checked
/// program.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FunctionTypeID {
    program: SemanticProgramID,
    index: usize,
}

impl FunctionTypeID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    pub(crate) fn index(self) -> usize {
        self.index
    }
}

/// Identifies one canonical structural tuple descriptor in a semantic revision.
///
/// Tuple identity is structural, but its ordered element sequence is not small
/// enough to embed in [`TypeID`]. This owner-qualified handle addresses the
/// immutable descriptor interned by the matching [`crate::types::TypeStore`].
/// The empty sequence has no `TupleTypeID`: it canonicalizes directly to Unit.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TupleTypeID {
    program: SemanticProgramID,
    index: usize,
}

/// Identifies one canonical fixed-array descriptor in a semantic revision.
///
/// Array identity is structural in its normalized count and element type, but
/// that recursive pair cannot be embedded directly in [`TypeID`]. This
/// owner-qualified handle addresses the immutable descriptor interned by the
/// matching type store; it confers no storage layout or executable readiness.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ArrayTypeID {
    program: SemanticProgramID,
    index: usize,
}

impl ArrayTypeID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    pub(crate) fn index(self) -> usize {
        self.index
    }
}

impl TupleTypeID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    pub(crate) fn index(self) -> usize {
        self.index
    }
}

/// Identifies one syntax occurrence in a semantic program's syntax inventory.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SyntaxID {
    program: SemanticProgramID,
    index: usize,
}

impl SyntaxID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

// ## Nominal Enum Identity
//
// An enum declaration, each case, and each typed payload slot have source-stable
// semantic identities before lowering chooses a runtime representation. The
// enum's append-only index provides nominal equality. A case is addressed by
// its owner and flattened source-order ordinal; a payload slot is addressed by
// that case plus its local ordinal. This keeps similarly shaped cases in
// unrelated enums distinct without creating lexical declarations or fields.
//

/// Identifies one nominal enum declaration in a semantic-program revision.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct EnumID {
    program: SemanticProgramID,
    index: usize,
}

impl EnumID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one case by its owning enum and flattened source-order ordinal.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct EnumCaseID {
    owner: EnumID,
    ordinal: usize,
}

impl EnumCaseID {
    pub(crate) fn new(owner: EnumID, ordinal: usize) -> Self {
        Self { owner, ordinal }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.owner.belongs_to(program)
    }

    /// Returns the nominal enum that owns this case.
    pub fn owner(self) -> EnumID {
        self.owner
    }

    /// Returns the case's zero-based position after scrap flattening.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// Identifies one typed payload slot by its case and declaration ordinal.
///
/// A slot identity denotes the semantic position initialized during enum
/// construction. It does not denote a field or introduce a projectable name.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct EnumCasePayloadSlotID {
    case: EnumCaseID,
    ordinal: usize,
}

impl EnumCasePayloadSlotID {
    pub(crate) fn new(case: EnumCaseID, ordinal: usize) -> Self {
        Self { case, ordinal }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.case.belongs_to(program)
    }

    /// Returns the exact enum case that owns this slot.
    pub fn case(self) -> EnumCaseID {
        self.case
    }

    /// Returns the nominal enum that transitively owns this slot.
    pub fn owner(self) -> EnumID {
        self.case.owner()
    }

    /// Returns the slot's zero-based position within its case payload.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }
}

// ## Nominal Struct Identity
//
// A struct is nominal: its source spelling and field shape do not determine
// equality. `StructID` therefore addresses the declaration itself. Fields use
// the structural address `(struct, ordinal)` because field order is part of a
// closed product declaration, while the synthetic memberwise constructor has
// exactly one identity derived from its owning struct. Keeping all three
// handles owner-qualified prevents similarly shaped declarations in different
// semantic programs from aliasing one another.
//

/// Identifies one nominal struct declaration in a semantic-program revision.
///
/// The append-only index names the declaration rather than its spelling or
/// shape. Consequently, two same-shaped structs intentionally have distinct
/// identities even when they share a source name in different scopes.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct StructID {
    program: SemanticProgramID,
    index: usize,
}

impl StructID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for directed debugging.
    ///
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one stored field by its owning struct and source-order ordinal.
///
/// Field names are lookup keys, not identities. The owner component permits
/// unrelated structs to use the same field spelling without collision, and
/// the ordinal preserves identity through later layout and specialization.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FieldID {
    owner: StructID,
    ordinal: usize,
}

impl FieldID {
    pub(crate) fn new(owner: StructID, ordinal: usize) -> Self {
        Self { owner, ordinal }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.owner.belongs_to(program)
    }

    /// Returns the nominal struct that owns this field.
    ///
    pub fn owner(self) -> StructID {
        self.owner
    }

    /// Returns the field's zero-based position in its owning declaration.
    ///
    pub fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// Identifies the synthetic memberwise constructor owned by one struct.
///
/// A struct has exactly one such constructor identity. It is deliberately not
/// a declaration or overload identity: later callable synthesis can expose the
/// constructor without pretending that the programmer wrote an ordinary
/// function declaration.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct StructConstructorID {
    owner: StructID,
}

impl StructConstructorID {
    pub(crate) fn new(owner: StructID) -> Self {
        Self { owner }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.owner.belongs_to(program)
    }

    /// Returns the nominal struct that owns this constructor.
    ///
    pub fn owner(self) -> StructID {
        self.owner
    }
}

// ## Operator Metadata Identity
//
// Operator metadata belongs to provider closures rather than lexical scopes.
// Separate owner-qualified handles keep that graph out of declaration lookup
// while retaining the same cross-program safety as every other semantic store.

/// Identifies one provider of operator metadata in a semantic program.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct OperatorMetadataProviderID {
    program: SemanticProgramID,
    index: usize,
}

impl OperatorMetadataProviderID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one named precedence-group declaration.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PrecedenceGroupID {
    program: SemanticProgramID,
    index: usize,
}

impl PrecedenceGroupID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one exact fixity-and-spelling operator declaration.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct OperatorDeclarationID {
    program: SemanticProgramID,
    index: usize,
}

impl OperatorDeclarationID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one logical module in a checked semantic program.
///
/// The arena position is meaningful only together with the private semantic
/// program owner. Two independent checks may both allocate module zero, but
/// their handles remain intentionally non-interchangeable.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ModuleID {
    program: SemanticProgramID,
    index: usize,
}

impl ModuleID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one transitive module-provider closure in a semantic program.
///
/// The closure itself is owned by the checked module inventory. Keeping its
/// identity distinct from [`ModuleID`] prevents a use site from confusing the
/// module that owns source syntax with the complete set of modules allowed to
/// contribute provider-sensitive semantics there.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ModuleProviderClosureID {
    program: SemanticProgramID,
    index: usize,
}

impl ModuleProviderClosureID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the dense table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one lexical declaration scope.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ScopeID {
    program: SemanticProgramID,
    index: usize,
}

impl ScopeID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies the logical declaration that binds a name.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DeclBindingID {
    program: SemanticProgramID,
    index: usize,
}

impl DeclBindingID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one semantic-content layer of a declaration.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DeclContentID {
    program: SemanticProgramID,
    index: usize,
}

impl DeclContentID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one interned declaration-specialization environment.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SubstitutionEnvironmentID {
    program: SemanticProgramID,
    index: usize,
}

/// Identifies one nominal protocol proposition constructor.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ProtocolConstructorID {
    program: SemanticProgramID,
    index: usize,
}

impl ProtocolConstructorID {
    #[allow(
        dead_code,
        reason = "later implementation establishes protocol identity before declaration indexing consumes it"
    )]
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one canonical application of a protocol constructor.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ProtocolPropositionID {
    program: SemanticProgramID,
    index: usize,
}

impl ProtocolPropositionID {
    #[allow(
        dead_code,
        reason = "later implementation establishes protocol identity before declaration indexing consumes it"
    )]
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Identifies one canonical value proving a protocol proposition.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ConformanceWitnessID {
    program: SemanticProgramID,
    index: usize,
}

impl ConformanceWitnessID {
    #[allow(
        dead_code,
        reason = "later implementation establishes protocol identity before declaration indexing consumes it"
    )]
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}

impl SubstitutionEnvironmentID {
    pub(crate) fn new(program: SemanticProgramID, index: usize) -> Self {
        Self { program, index }
    }

    pub(crate) fn belongs_to(self, program: SemanticProgramID) -> bool {
        self.program == program
    }

    /// Returns the table index used for diagnostics and directed debugging.
    pub fn index(self) -> usize {
        self.index
    }
}
