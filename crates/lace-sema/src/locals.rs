//! Durable binding-pattern, identity, and place meaning for function bodies.
//!
//! Source names answer a lexical question only while semantic checking is in
//! progress.  Once a binding has been selected, later compiler phases need a
//! link that cannot be confused by shadowing or by the same spelling in a
//! different function.  A [`LocalBindingID`] therefore combines the exact
//! checked function declaration with a source-order ordinal, and every local
//! place carries that identity forward.
//!
//! A place is not itself a value.  It designates typed storage with explicit
//! access capabilities; a value context records a [`HIRPlaceReadExpression`]
//! instead of discarding that distinction during name lookup. `let` and `var`
//! store the same kinds of data but authorize different operations on their
//! places, so mutability is durable semantic meaning rather than a parser-only
//! spelling.
//!
//! Stored-field places retain a flattened, local-rooted path rather than
//! collapsing member access into a value. Every root-to-leaf edge carries its
//! exact owner-qualified field, input and output types, source evidence, and
//! declared mutability. Applying access capabilities along that sequence makes
//! a path writable only when its root and every traversed field are writable.
//! Projections from parameters, calls, and other value bases remain expression
//! nodes instead, because a data value does not acquire storage identity merely
//! by containing a field.

use lace_source::Span;

use super::{
    local_scope::ReservedLocalBinding, stored_field_projection::CheckedStoredFieldSelection,
    CheckedTypeTerm, DeclRef, FieldID, HIRControlFlowSummary, HIRExpression, StoredFieldMutability,
};

/// Stable identity of one local binding within one checked function.
///
/// The ordinal counts identity-bearing bindings in source order. Wildcard
/// patterns do not introduce storage and therefore do not consume an ordinal.
/// A failed prospective binding may leave a gap, but an identity is never
/// reused within its owning function.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LocalBindingID {
    owner: DeclRef,
    ordinal: usize,
}

impl LocalBindingID {
    pub(super) fn new(owner: DeclRef, ordinal: usize) -> Self {
        Self { owner, ordinal }
    }

    /// Returns the exact checked function declaration that owns this local.
    pub fn owner(self) -> DeclRef {
        self.owner
    }

    /// Returns this local's identity-bearing source-order position.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// Access operations semantic checking has authorized for one place.
///
/// Capabilities describe storage access rather than the value's data type.
/// Two places may therefore store the same type while admitting different
/// operations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HIRPlaceCapabilities {
    readable: bool,
    writable: bool,
}

impl HIRPlaceCapabilities {
    pub(super) const READ_ONLY: Self = Self {
        readable: true,
        writable: false,
    };
    pub(super) const READ_WRITE: Self = Self {
        readable: true,
        writable: true,
    };

    /// Reports whether a value may be loaded from the place.
    pub fn is_readable(self) -> bool {
        self.readable
    }

    /// Reports whether a value may be stored into the place.
    pub fn is_writable(self) -> bool {
        self.writable
    }

    /// Derives the access retained through one stored-field projection.
    ///
    /// Reading follows base readability. Writing additionally requires both a
    /// writable base path and a field declared with `var`, so applying this
    /// operation successively implements the complete-path mutability rule.
    pub(super) fn projected_through(self, mutability: StoredFieldMutability) -> Self {
        Self {
            readable: self.readable,
            writable: self.writable && mutability.permits_replacement(),
        }
    }
}

/// Whether a named local permits replacement of its current value.
///
/// This is deliberately separate from the stored data type. Generic lowering
/// realizes either kind as an SSA value; mutable bindings acquire later SSA
/// versions when assignment is lowered rather than requiring addressable stack
/// storage merely because their source introducer is `var`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LocalBindingMutability {
    /// A `let` binding whose place can only be read.
    Immutable,
    /// A `var` binding whose place can be read and assigned.
    Mutable,
}

impl LocalBindingMutability {
    /// Returns the place operations authorized by this mutability contract.
    pub fn capabilities(self) -> HIRPlaceCapabilities {
        match self {
            Self::Immutable => HIRPlaceCapabilities::READ_ONLY,
            Self::Mutable => HIRPlaceCapabilities::READ_WRITE,
        }
    }

    /// Returns the canonical source introducer represented by this contract.
    pub fn introducer_spelling(self) -> &'static str {
        match self {
            Self::Immutable => "let",
            Self::Mutable => "var",
        }
    }
}

/// Checked metadata published by a named binding statement.
///
/// The source name remains useful for diagnostics and HIR dumps, but clients
/// must use [`Self::id`] to relate this declaration to local places and reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRLocalBinding {
    id: LocalBindingID,
    name: String,
    name_span: Span,
    pattern_span: Span,
    stored_type: CheckedTypeTerm,
    mutability: LocalBindingMutability,
}

impl HIRLocalBinding {
    pub(super) fn new(
        reserved: ReservedLocalBinding,
        pattern_span: Span,
        stored_type: CheckedTypeTerm,
        mutability: LocalBindingMutability,
    ) -> Self {
        Self {
            id: reserved.id,
            name: reserved.name,
            name_span: reserved.name_span,
            pattern_span,
            stored_type,
            mutability,
        }
    }

    /// Returns the stable function-owned identity of this binding.
    pub fn id(&self) -> LocalBindingID {
        self.id
    }

    /// Returns the source spelling introduced by this binding.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source extent of the introduced name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    fn pattern_span(&self) -> Span {
        self.pattern_span
    }

    /// Returns the data type stored in this local place.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        self.stored_type
    }

    /// Returns whether the source binding permits later assignment.
    pub fn mutability(&self) -> LocalBindingMutability {
        self.mutability
    }

    /// Returns the access operations authorized for this local place.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        self.mutability.capabilities()
    }
}

/// The checked pattern of one simple binding statement.
///
/// A named pattern contains the local storage introduced after its initializer
/// finishes. A wildcard pattern records only its source extent: it evaluates
/// the same kind of initializer but structurally cannot allocate local identity
/// or storage.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRBindingPattern {
    /// A source name that introduces one typed, identity-bearing local place.
    Named(HIRLocalBinding),
    /// An explicit request to evaluate an initializer without storing its value.
    Wildcard { span: Span },
}

impl HIRBindingPattern {
    /// Returns the source extent of the complete binding pattern.
    pub fn span(&self) -> Span {
        match self {
            Self::Named(binding) => binding.pattern_span(),
            Self::Wildcard { span } => *span,
        }
    }

    /// Returns the local introduced by this pattern, if it has a source name.
    pub fn introduced_local(&self) -> Option<&HIRLocalBinding> {
        match self {
            Self::Named(binding) => Some(binding),
            Self::Wildcard { .. } => None,
        }
    }
}

/// A checked simple binding pattern and initializer.
///
/// The pattern determines whether a data-valued initializer is stored or
/// discarded. A wildcard may also retain a checked compile-time term because
/// it creates no storage and therefore imposes no data-type requirement.
/// Named meaning is published to sequential lookup only after the initializer's
/// statement inference root has solved and this durable HIR has been formed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRBindingStatement {
    span: Span,
    pattern: HIRBindingPattern,
    initializer: HIRExpression,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRBindingStatement {
    pub(super) fn new(
        span: Span,
        pattern: HIRBindingPattern,
        initializer: HIRExpression,
        control_flow_summary: HIRControlFlowSummary,
    ) -> Self {
        Self {
            span,
            pattern,
            initializer,
            control_flow_summary,
        }
    }

    /// Returns the source extent of the complete binding statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the checked named or wildcard pattern applied to the initializer.
    pub fn pattern(&self) -> &HIRBindingPattern {
        &self.pattern
    }

    /// Returns the checked expression associated with this binding pattern.
    pub fn initializer(&self) -> &HIRExpression {
        &self.initializer
    }

    /// Returns the structural outcomes of evaluating the initializer.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// A checked write of one converted value into an existing local place.
///
/// The destination is retained as place meaning rather than turned into a
/// read expression. The value has already been checked against that place's
/// stored type, including any selected conversion evidence. Lowering can
/// therefore evaluate it while the old local version remains visible and
/// publish the replacement only after evaluation continues normally.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRAssignmentStatement {
    span: Span,
    destination: HIRPlace,
    value: HIRExpression,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRAssignmentStatement {
    /// Forms durable assignment HIR after place and conversion checking.
    pub(super) fn new(
        span: Span,
        destination: HIRPlace,
        value: HIRExpression,
        control_flow_summary: HIRControlFlowSummary,
    ) -> Self {
        assert!(
            destination.capabilities().is_writable(),
            "checked assignment HIR requires a writable destination place"
        );
        assert!(
            value.contains_error() || value.checked_type() == destination.stored_type(),
            "the assignment value must have the destination's stored type"
        );
        Self {
            span,
            destination,
            value,
            control_flow_summary,
        }
    }

    /// Returns the complete source extent of this assignment statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact writable place selected before value checking.
    pub fn destination(&self) -> &HIRPlace {
        &self.destination
    }

    /// Returns the checked and converted replacement value expression.
    pub fn value(&self) -> &HIRExpression {
        &self.value
    }

    /// Returns the structural outcomes of evaluating the replacement value.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// A typed storage designation retained in checked HIR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRPlace {
    /// Storage introduced by one function-local binding.
    Local(HIRLocalPlace),
    /// A nonempty root-to-leaf path through exact nominal stored fields.
    StoredField(Box<HIRStoredFieldPlace>),
}

impl HIRPlace {
    /// Returns the source extent that selected this place.
    pub fn span(&self) -> Span {
        match self {
            Self::Local(place) => place.span(),
            Self::StoredField(place) => place.span(),
        }
    }

    /// Returns the data type stored in this place.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Local(place) => place.stored_type(),
            Self::StoredField(place) => place.stored_type(),
        }
    }

    /// Returns the access operations authorized for this place.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        match self {
            Self::Local(place) => place.capabilities(),
            Self::StoredField(place) => place.capabilities(),
        }
    }

    /// Returns the function-local root underlying this place path.
    ///
    /// The current place vocabulary has local roots only. Field paths expose
    /// the root directly so lowering can read its current SSA aggregate and
    /// publish a rebuilt aggregate as the root's next version.
    pub fn root_local(&self) -> &HIRLocalPlace {
        match self {
            Self::Local(place) => place,
            Self::StoredField(place) => place.root_local(),
        }
    }

    /// Returns this place as an unprojected local, when it has no field path.
    pub fn as_local(&self) -> Option<&HIRLocalPlace> {
        match self {
            Self::Local(place) => Some(place),
            Self::StoredField(_) => None,
        }
    }

    /// Extends this place through one checked owner-qualified field.
    pub(super) fn project_stored_field(self, projection: HIRStoredFieldPlaceProjection) -> Self {
        assert_eq!(
            self.stored_type(),
            projection.base_type,
            "a stored-field place projection starts from its base place's exact type",
        );
        let capabilities = self
            .capabilities()
            .projected_through(projection.mutability());
        let (root, mut projections) = match self {
            Self::Local(root) => (root, Vec::new()),
            Self::StoredField(place) => {
                let place = *place;
                (place.root, place.projections.into_vec())
            }
        };
        projections.push(projection);
        Self::StoredField(Box::new(HIRStoredFieldPlace {
            root,
            projections: projections.into_boxed_slice(),
            capabilities,
        }))
    }
}

/// One exact edge in a local-rooted stored-field place path.
///
/// The base type is retained as redundant checked evidence. Together with the
/// result type and owner-qualified field identity, it lets path construction
/// assert nominal continuity without rediscovering meaning from source names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HIRStoredFieldPlaceProjection {
    span: Span,
    member_span: Span,
    field: FieldID,
    base_type: CheckedTypeTerm,
    stored_type: CheckedTypeTerm,
    mutability: StoredFieldMutability,
}

impl HIRStoredFieldPlaceProjection {
    pub(super) fn new(
        span: Span,
        member_span: Span,
        selection: CheckedStoredFieldSelection,
    ) -> Self {
        assert_eq!(
            span.source_id(),
            member_span.source_id(),
            "a field projection and its written member belong to one source",
        );
        assert!(
            span.start() <= member_span.start() && span.end() >= member_span.end(),
            "a field projection span covers its written member",
        );
        Self {
            span,
            member_span,
            field: selection.field(),
            base_type: selection.base_type(),
            stored_type: selection.stored_type(),
            mutability: selection.mutability(),
        }
    }

    /// Returns the complete source extent of this base-to-member edge.
    pub fn span(self) -> Span {
        self.span
    }

    /// Returns the exact source extent of the written member token.
    pub fn member_span(self) -> Span {
        self.member_span
    }

    /// Returns the selected owner-qualified stored field.
    pub fn field(self) -> FieldID {
        self.field
    }

    /// Returns the nominal aggregate type consumed by this edge.
    pub fn base_type(self) -> CheckedTypeTerm {
        self.base_type
    }

    /// Returns the data type stored by the selected field.
    pub fn stored_type(self) -> CheckedTypeTerm {
        self.stored_type
    }

    /// Returns whether this exact field permits replacing its stored value.
    pub fn mutability(self) -> StoredFieldMutability {
        self.mutability
    }
}

/// A nonempty stored-field path rooted at one function-local place.
///
/// Projections are flattened in root-to-leaf order. Generic lowering consumes
/// them forward to emit reads and in reverse to rebuild updated aggregates;
/// both operations start from or publish only the root local's current SSA
/// version.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStoredFieldPlace {
    root: HIRLocalPlace,
    projections: Box<[HIRStoredFieldPlaceProjection]>,
    capabilities: HIRPlaceCapabilities,
}

impl HIRStoredFieldPlace {
    /// Returns the complete source extent of the projected place.
    pub fn span(&self) -> Span {
        self.projections
            .last()
            .expect("a stored-field place has a nonempty projection path")
            .span()
    }

    /// Returns the local place whose current SSA value contains this path.
    pub fn root_local(&self) -> &HIRLocalPlace {
        &self.root
    }

    /// Returns exact projection edges in root-to-leaf order.
    pub fn projections(&self) -> &[HIRStoredFieldPlaceProjection] {
        &self.projections
    }

    /// Returns the terminal owner-qualified stored field.
    pub fn terminal_field(&self) -> FieldID {
        self.projections
            .last()
            .expect("a stored-field place has a terminal projection")
            .field()
    }

    /// Returns the data type stored at the end of this place path.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        self.projections
            .last()
            .expect("a stored-field place has a terminal type")
            .stored_type()
    }

    /// Returns access operations authorized by the complete root/field path.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        self.capabilities
    }
}

/// A use-site designation of one function-local place.
///
/// The span belongs to the use rather than the declaration, while identity,
/// stored type, and capabilities are copied from the selected binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRLocalPlace {
    span: Span,
    binding: LocalBindingID,
    stored_type: CheckedTypeTerm,
    capabilities: HIRPlaceCapabilities,
}

impl HIRLocalPlace {
    pub(super) fn at_use(binding: &HIRLocalBinding, span: Span) -> Self {
        Self {
            span,
            binding: binding.id(),
            stored_type: binding.stored_type(),
            capabilities: binding.capabilities(),
        }
    }

    /// Returns the source extent of this local use.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the stable binding selected by this local use.
    pub fn binding(&self) -> LocalBindingID {
        self.binding
    }

    /// Returns the data type stored in the selected local.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        self.stored_type
    }

    /// Returns the access operations authorized for the selected local.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        self.capabilities
    }
}

/// A value-producing load from a checked place.
///
/// This node is introduced only when expression elaboration encounters a
/// value-required context.  Its result type is consequently the selected
/// place's stored type, not an independently inferred annotation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRPlaceReadExpression {
    place: HIRPlace,
}

impl HIRPlaceReadExpression {
    pub(super) fn new(place: HIRPlace) -> Self {
        assert!(
            place.capabilities().is_readable(),
            "a place-read expression requires readable storage"
        );
        Self { place }
    }

    /// Returns the source extent of the place use being read.
    pub fn span(&self) -> Span {
        self.place.span()
    }

    /// Returns the storage designation from which the value is loaded.
    pub fn place(&self) -> &HIRPlace {
        &self.place
    }

    /// Returns the type of the value loaded from the place.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.place.stored_type()
    }
}
