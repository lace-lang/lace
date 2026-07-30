//! Durable binding-pattern, identity, and place meaning for function bodies.
//!
//! Source names answer a lexical question only while semantic checking is in
//! progress.  Once a binding has been selected, later compiler phases need a
//! link that cannot be confused by shadowing or by the same spelling in a
//! different function. A [`LocalBindingID`] therefore combines the exact
//! checked function declaration with a source-order ordinal. Direct `inout`
//! parameters instead retain their exact declaration reference. These two
//! identities form the closed [`HIRPlaceRootIdentity`] vocabulary used by
//! exclusivity analysis and later state-threaded lowering.
//!
//! A place is not itself a value.  It designates typed storage with explicit
//! access capabilities; a value context records a [`HIRPlaceReadExpression`]
//! instead of discarding that distinction during name lookup. `let` and `var`
//! store the same kinds of data but authorize different operations on their
//! places, so mutability is durable semantic meaning rather than a parser-only
//! spelling.
//!
//! A binding pattern retains the relationship between one evaluated
//! initializer and the local places extracted from it. Tuple patterns preserve
//! the structural product type and ordinal child order; named leaves preserve
//! their exact stored types and identities; wildcard leaves preserve only
//! source extent. Later phases can therefore traverse checked pattern meaning
//! without reconstructing it from source syntax or repeating type analysis.
//!
//! Aggregate places retain one flattened path rooted in either a local binding
//! or a direct mutable-borrow parameter rather than collapsing projection into
//! a value. Every root-to-leaf edge carries exact input and output types plus
//! the checked evidence specific to its operation: a nominal field identity, a
//! tuple ordinal, or one owned fixed-Array index and bounds proof. Applying
//! access capabilities along that sequence makes a path writable only when its
//! root and every traversed field are writable; tuple and Array edges preserve
//! the capabilities they receive. Projections from by-value parameters, calls,
//! and other value bases remain expression nodes, because a data value does not
//! acquire storage identity merely by containing an aggregate component.

use lace_source::Span;

use super::{
    local_scope::ReservedLocalBinding, named_member_projection::CheckedStoredFieldSelection,
    CheckedTypeTerm, DeclRef, FieldID, HIRArrayElementSelection, HIRControlFlowSummary,
    HIRExpression, StoredFieldMutability, TypeStore,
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

/// Stable identity of one root storage place within a checked function.
///
/// Identity deliberately excludes the use-site span, stored type, and access
/// capabilities carried by a particular [`HIRPlaceRoot`]. Those facts describe
/// one occurrence; this compact key answers whether two paths originate from
/// the same logical storage. Keeping the alternatives sum-typed prevents an
/// `inout` parameter from being assigned a fabricated local ordinal while
/// allowing exclusivity and SSA-state maps to use ordinary equality and
/// hashing.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum HIRPlaceRootIdentity {
    /// Storage introduced by one function-local binding.
    Local(LocalBindingID),
    /// Storage borrowed through one exact direct `inout` parameter.
    InoutParameter(DeclRef),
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

/// The checked pattern of one binding statement.
///
/// A named pattern contains the local storage introduced after its initializer
/// finishes. A wildcard pattern records only its source extent: it evaluates
/// the same kind of initializer but structurally cannot allocate local identity
/// or storage. A tuple pattern retains its canonical structural type and child
/// order so lowering can decompose one initializer value without re-running
/// source type analysis.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRBindingPattern {
    /// A source name that introduces one typed, identity-bearing local place.
    Named(HIRLocalBinding),
    /// An explicit request to evaluate an initializer without storing its value.
    Wildcard { span: Span },
    /// An irrefutable structural product decomposition.
    Tuple(HIRTupleBindingPattern),
}

impl HIRBindingPattern {
    /// Returns the source extent of the complete binding pattern.
    pub fn span(&self) -> Span {
        match self {
            Self::Named(binding) => binding.pattern_span(),
            Self::Wildcard { span } => *span,
            Self::Tuple(tuple) => tuple.span(),
        }
    }

    /// Returns the local introduced by this pattern when it is one named leaf.
    pub fn introduced_local(&self) -> Option<&HIRLocalBinding> {
        match self {
            Self::Named(binding) => Some(binding),
            Self::Wildcard { .. } | Self::Tuple(_) => None,
        }
    }

    /// Returns all named leaves in source pattern order.
    pub fn introduced_locals(&self) -> Vec<&HIRLocalBinding> {
        let mut locals = Vec::new();
        self.collect_introduced_locals(&mut locals);
        locals
    }

    fn collect_introduced_locals<'pattern>(
        &'pattern self,
        locals: &mut Vec<&'pattern HIRLocalBinding>,
    ) {
        match self {
            Self::Named(binding) => locals.push(binding),
            Self::Wildcard { .. } => {}
            Self::Tuple(tuple) => {
                for element in tuple.elements() {
                    element.collect_introduced_locals(locals);
                }
            }
        }
    }

    /// Returns the canonical data type demanded by a value-bearing pattern.
    ///
    /// Wildcards deliberately return `None`: they neither create storage nor
    /// need a projected runtime value when nested in a tuple.
    pub fn checked_type(&self) -> Option<CheckedTypeTerm> {
        match self {
            Self::Named(binding) => Some(binding.stored_type()),
            Self::Wildcard { .. } => None,
            Self::Tuple(tuple) => Some(tuple.checked_type()),
        }
    }
}

/// Checked structure of one tuple binding pattern.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRTupleBindingPattern {
    span: Span,
    checked_type: CheckedTypeTerm,
    elements: Vec<HIRBindingPattern>,
}

impl HIRTupleBindingPattern {
    pub(super) fn new(
        span: Span,
        checked_type: CheckedTypeTerm,
        elements: Vec<HIRBindingPattern>,
    ) -> Self {
        Self {
            span,
            checked_type,
            elements,
        }
    }

    /// Returns the source extent of the complete tuple pattern.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact canonical structural tuple type being decomposed.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }

    /// Returns checked child patterns in logical tuple order.
    pub fn elements(&self) -> &[HIRBindingPattern] {
        &self.elements
    }
}

/// A checked binding pattern and initializer.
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

    /// Returns the complete checked binding pattern applied to the initializer.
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

/// A checked write of one converted value into an existing writable place.
///
/// The destination is retained as place meaning rather than turned into a
/// read expression. The value has already been checked against that place's
/// stored type, including any selected conversion evidence. Lowering can
/// therefore evaluate it while the old root version remains visible and
/// publish the replacement only after evaluation continues normally, whether
/// the root is local storage or a direct `inout` parameter.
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
    /// Storage borrowed through one direct `inout` parameter.
    InoutParameter(HIRInoutParameterPlace),
    /// A nonempty root-to-leaf path through exact aggregate components.
    Projected(Box<HIRProjectedPlace>),
}

impl HIRPlace {
    /// Returns the source extent that selected this place.
    pub fn span(&self) -> Span {
        match self {
            Self::Local(place) => place.span(),
            Self::InoutParameter(place) => place.span(),
            Self::Projected(place) => place.span(),
        }
    }

    /// Returns the data type stored in this place.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Local(place) => place.stored_type(),
            Self::InoutParameter(place) => place.stored_type(),
            Self::Projected(place) => place.stored_type(),
        }
    }

    /// Returns the access operations authorized for this place.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        match self {
            Self::Local(place) => place.capabilities(),
            Self::InoutParameter(place) => place.capabilities(),
            Self::Projected(place) => place.capabilities(),
        }
    }

    /// Returns the stable storage identity underlying this place path.
    ///
    /// This key deliberately carries no occurrence-specific source or type
    /// information. Use [`Self::root`] when a consumer also needs those facts.
    pub fn root_identity(&self) -> HIRPlaceRootIdentity {
        self.root().identity()
    }

    /// Returns a borrowed view of the complete root occurrence.
    pub fn root(&self) -> HIRPlaceRootRef<'_> {
        match self {
            Self::Local(place) => HIRPlaceRootRef::Local(place),
            Self::InoutParameter(place) => HIRPlaceRootRef::InoutParameter(place),
            Self::Projected(place) => place.root().into(),
        }
    }

    /// Returns the local root when this place is local-rooted.
    pub fn try_root_local(&self) -> Option<&HIRLocalPlace> {
        self.root().as_local()
    }

    /// Returns the local root expected by a local-only consumer.
    ///
    /// Generic lowering historically consumed only local-rooted places. That
    /// contract remains convenient for those paths while newer consumers use
    /// [`Self::try_root_local`] or inspect [`Self::root`] explicitly.
    pub fn root_local(&self) -> &HIRLocalPlace {
        self.try_root_local()
            .expect("this consumer requires a local-rooted place")
    }

    /// Returns the `inout`-parameter root, or `None` for a local root.
    pub fn root_inout_parameter(&self) -> Option<&HIRInoutParameterPlace> {
        self.root().as_inout_parameter()
    }

    /// Returns this place as an unprojected local root.
    pub fn as_local(&self) -> Option<&HIRLocalPlace> {
        match self {
            Self::Local(place) => Some(place),
            Self::InoutParameter(_) | Self::Projected(_) => None,
        }
    }

    /// Returns this place as an unprojected `inout`-parameter root.
    pub fn as_inout_parameter(&self) -> Option<&HIRInoutParameterPlace> {
        match self {
            Self::InoutParameter(place) => Some(place),
            Self::Local(_) | Self::Projected(_) => None,
        }
    }

    /// Returns exact root-to-leaf projection edges.
    ///
    /// Unprojected roots return an empty path. Consumers can therefore walk
    /// place preparation and overlap evidence without reopening this enum or
    /// manufacturing a projected wrapper.
    pub fn projections(&self) -> &[HIRPlaceProjection] {
        match self {
            Self::Local(_) | Self::InoutParameter(_) => &[],
            Self::Projected(place) => place.projections(),
        }
    }

    /// Extends this place through one checked owner-qualified field.
    pub(super) fn project_stored_field(self, projection: HIRStoredFieldPlaceProjection) -> Self {
        self.project(HIRPlaceProjection::StoredField(projection))
    }

    /// Extends this place through one checked structural tuple element.
    pub(super) fn project_tuple_element(self, projection: HIRTupleElementPlaceProjection) -> Self {
        self.project(HIRPlaceProjection::TupleElement(projection))
    }

    /// Extends this place through one checked fixed-Array element.
    pub(super) fn project_array_element(self, selection: HIRArrayElementSelection) -> Self {
        self.project(HIRPlaceProjection::ArrayElement(selection))
    }

    /// Extends this place through one exact aggregate edge.
    fn project(self, projection: HIRPlaceProjection) -> Self {
        assert_eq!(
            self.stored_type(),
            projection.base_type(),
            "an aggregate place projection starts from its base place's exact type",
        );
        let capabilities = projection.project_capabilities(self.capabilities());
        let (root, mut projections) = match self {
            Self::Local(root) => (HIRPlaceRoot::Local(root), Vec::new()),
            Self::InoutParameter(root) => (HIRPlaceRoot::InoutParameter(root), Vec::new()),
            Self::Projected(place) => {
                let place = *place;
                (place.root, place.projections.into_vec())
            }
        };
        projections.push(projection);
        Self::Projected(Box::new(HIRProjectedPlace {
            root,
            projections: projections.into_boxed_slice(),
            capabilities,
        }))
    }
}

/// One exact edge in an aggregate place path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRPlaceProjection {
    /// An owner-qualified field of one nominal struct.
    StoredField(HIRStoredFieldPlaceProjection),
    /// A zero-based element of one structural tuple.
    TupleElement(HIRTupleElementPlaceProjection),
    /// One bounds-checked element of an authenticated fixed Array.
    ArrayElement(HIRArrayElementSelection),
}

impl HIRPlaceProjection {
    /// Returns the complete source extent of this aggregate edge.
    pub fn span(&self) -> Span {
        match self {
            Self::StoredField(projection) => projection.span(),
            Self::TupleElement(projection) => projection.span(),
            Self::ArrayElement(selection) => selection.span(),
        }
    }

    /// Returns the aggregate type consumed by this edge.
    pub fn base_type(&self) -> CheckedTypeTerm {
        match self {
            Self::StoredField(projection) => projection.base_type(),
            Self::TupleElement(projection) => projection.base_type(),
            Self::ArrayElement(selection) => selection.array_type(),
        }
    }

    /// Returns the data type stored after traversing this edge.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        match self {
            Self::StoredField(projection) => projection.stored_type(),
            Self::TupleElement(projection) => projection.stored_type(),
            Self::ArrayElement(selection) => selection.element_type(),
        }
    }

    /// Returns this edge's nominal field evidence when it has one.
    pub fn as_stored_field(&self) -> Option<HIRStoredFieldPlaceProjection> {
        match self {
            Self::StoredField(projection) => Some(*projection),
            Self::TupleElement(_) | Self::ArrayElement(_) => None,
        }
    }

    /// Returns this edge's structural tuple evidence when it has one.
    pub fn as_tuple_element(&self) -> Option<HIRTupleElementPlaceProjection> {
        match self {
            Self::StoredField(_) | Self::ArrayElement(_) => None,
            Self::TupleElement(projection) => Some(*projection),
        }
    }

    /// Returns this edge's checked Array selection when it has one.
    pub fn as_array_element(&self) -> Option<&HIRArrayElementSelection> {
        match self {
            Self::StoredField(_) | Self::TupleElement(_) => None,
            Self::ArrayElement(selection) => Some(selection),
        }
    }

    /// Refines root capabilities according to this exact aggregate edge.
    fn project_capabilities(&self, base: HIRPlaceCapabilities) -> HIRPlaceCapabilities {
        match self {
            Self::StoredField(projection) => base.projected_through(projection.mutability()),
            Self::TupleElement(_) | Self::ArrayElement(_) => base,
        }
    }
}

/// One exact edge in a stored-field place path.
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

/// One exact structural tuple edge in a place path.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HIRTupleElementPlaceProjection {
    span: Span,
    member_span: Span,
    ordinal: usize,
    base_type: CheckedTypeTerm,
    stored_type: CheckedTypeTerm,
}

impl HIRTupleElementPlaceProjection {
    pub(super) fn new(
        types: &TypeStore,
        span: Span,
        member_span: Span,
        ordinal: usize,
        base_type: CheckedTypeTerm,
        stored_type: CheckedTypeTerm,
    ) -> Self {
        assert_eq!(
            span.source_id(),
            member_span.source_id(),
            "a tuple projection and its written member belong to one source",
        );
        assert!(
            span.start() <= member_span.start() && span.end() >= member_span.end(),
            "a tuple projection span covers its written member",
        );
        let tuple = types
            .tuple_type_data(base_type)
            .expect("a checked tuple-place projection has a structural tuple base");
        assert_eq!(
            tuple.elements().get(ordinal),
            Some(&stored_type),
            "a checked tuple-place projection retains its ordinal's exact element type",
        );
        Self {
            span,
            member_span,
            ordinal,
            base_type,
            stored_type,
        }
    }

    /// Returns the complete source extent of this base-to-element edge.
    pub fn span(self) -> Span {
        self.span
    }

    /// Returns the exact source extent of the written integer member.
    pub fn member_span(self) -> Span {
        self.member_span
    }

    /// Returns the selected zero-based tuple ordinal.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }

    /// Returns the structural tuple type consumed by this edge.
    pub fn base_type(self) -> CheckedTypeTerm {
        self.base_type
    }

    /// Returns the data type stored by the selected tuple element.
    pub fn stored_type(self) -> CheckedTypeTerm {
        self.stored_type
    }
}

/// A nonempty aggregate-projection path rooted in checked storage.
///
/// Nominal-field, structural-tuple, and fixed-Array-element edges coexist in
/// one flattened root-to-leaf sequence. Generic lowering consumes them forward
/// to evaluate selections and emit reads, then in reverse to rebuild updated
/// aggregates. Both operations start from or publish only the selected local
/// or `inout` parameter's current SSA version.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRProjectedPlace {
    root: HIRPlaceRoot,
    projections: Box<[HIRPlaceProjection]>,
    capabilities: HIRPlaceCapabilities,
}

impl HIRProjectedPlace {
    /// Returns the complete source extent of the projected place.
    pub fn span(&self) -> Span {
        self.projections
            .last()
            .expect("a projected place has a nonempty aggregate path")
            .span()
    }

    /// Returns the root place whose current SSA value contains this path.
    pub fn root(&self) -> &HIRPlaceRoot {
        &self.root
    }

    /// Returns the local root when this path is local-rooted.
    pub fn try_root_local(&self) -> Option<&HIRLocalPlace> {
        self.root.as_local()
    }

    /// Returns the local root expected by a local-only consumer.
    pub fn root_local(&self) -> &HIRLocalPlace {
        self.try_root_local()
            .expect("this consumer requires a local-rooted projection")
    }

    /// Returns the `inout`-parameter root, or `None` for a local root.
    pub fn root_inout_parameter(&self) -> Option<&HIRInoutParameterPlace> {
        self.root.as_inout_parameter()
    }

    /// Returns exact projection edges in root-to-leaf order.
    pub fn projections(&self) -> &[HIRPlaceProjection] {
        &self.projections
    }

    /// Returns the data type stored at the end of this place path.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        self.projections
            .last()
            .expect("a projected place has a terminal type")
            .stored_type()
    }

    /// Returns access operations authorized by the complete root/aggregate path.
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

/// A use-site designation of storage borrowed by one `inout` parameter.
///
/// The declaration reference is the root's durable identity under enclosing
/// substitutions. The span belongs to this use, while the stored type is copied
/// from the checked parameter contract so consumers never reopen syntax or
/// declaration lookup. Direct `inout` always grants read-write access for its
/// synchronous nonescaping interval; future borrow modes need distinct root
/// variants rather than weakening this invariant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRInoutParameterPlace {
    span: Span,
    declaration: DeclRef,
    stored_type: CheckedTypeTerm,
}

impl HIRInoutParameterPlace {
    /// Forms one use after callable checking has authenticated the parameter mode.
    pub(super) fn at_use(declaration: DeclRef, span: Span, stored_type: CheckedTypeTerm) -> Self {
        Self {
            span,
            declaration,
            stored_type,
        }
    }

    /// Returns the source extent of this parameter use.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact parameter declaration under enclosing substitutions.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the data type stored in the borrowed place.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        self.stored_type
    }

    /// Returns direct `inout`'s invariant read-write capability.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        HIRPlaceCapabilities::READ_WRITE
    }
}

/// One owned root occurrence underlying an aggregate place path.
///
/// Projected places store this sum so flattening never loses whether the root
/// came from caller-owned `inout` storage or a function-local binding.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRPlaceRoot {
    /// One occurrence of a function-local root.
    Local(HIRLocalPlace),
    /// One occurrence of a direct `inout` parameter root.
    InoutParameter(HIRInoutParameterPlace),
}

impl HIRPlaceRoot {
    /// Returns the identity used by exclusivity and current-value maps.
    pub fn identity(&self) -> HIRPlaceRootIdentity {
        match self {
            Self::Local(place) => HIRPlaceRootIdentity::Local(place.binding()),
            Self::InoutParameter(place) => {
                HIRPlaceRootIdentity::InoutParameter(place.declaration())
            }
        }
    }

    /// Returns the source extent of this root occurrence.
    pub fn span(&self) -> Span {
        match self {
            Self::Local(place) => place.span(),
            Self::InoutParameter(place) => place.span(),
        }
    }

    /// Returns the data type stored at the root.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Local(place) => place.stored_type(),
            Self::InoutParameter(place) => place.stored_type(),
        }
    }

    /// Returns operations authorized on the unprojected root.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        match self {
            Self::Local(place) => place.capabilities(),
            Self::InoutParameter(place) => place.capabilities(),
        }
    }

    /// Returns the local occurrence when this root has local identity.
    pub fn as_local(&self) -> Option<&HIRLocalPlace> {
        match self {
            Self::Local(place) => Some(place),
            Self::InoutParameter(_) => None,
        }
    }

    /// Returns the parameter occurrence when this root has `inout` identity.
    pub fn as_inout_parameter(&self) -> Option<&HIRInoutParameterPlace> {
        match self {
            Self::InoutParameter(place) => Some(place),
            Self::Local(_) => None,
        }
    }
}

/// Borrowed root view returned uniformly by projected and unprojected places.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HIRPlaceRootRef<'place> {
    /// A borrowed function-local root occurrence.
    Local(&'place HIRLocalPlace),
    /// A borrowed direct `inout` parameter root occurrence.
    InoutParameter(&'place HIRInoutParameterPlace),
}

impl<'place> From<&'place HIRPlaceRoot> for HIRPlaceRootRef<'place> {
    fn from(root: &'place HIRPlaceRoot) -> Self {
        match root {
            HIRPlaceRoot::Local(place) => Self::Local(place),
            HIRPlaceRoot::InoutParameter(place) => Self::InoutParameter(place),
        }
    }
}

impl<'place> HIRPlaceRootRef<'place> {
    /// Returns the identity used by exclusivity and current-value maps.
    pub fn identity(self) -> HIRPlaceRootIdentity {
        match self {
            Self::Local(place) => HIRPlaceRootIdentity::Local(place.binding()),
            Self::InoutParameter(place) => {
                HIRPlaceRootIdentity::InoutParameter(place.declaration())
            }
        }
    }

    /// Returns the source extent of this root occurrence.
    pub fn span(self) -> Span {
        match self {
            Self::Local(place) => place.span(),
            Self::InoutParameter(place) => place.span(),
        }
    }

    /// Returns the data type stored at the root.
    pub fn stored_type(self) -> CheckedTypeTerm {
        match self {
            Self::Local(place) => place.stored_type(),
            Self::InoutParameter(place) => place.stored_type(),
        }
    }

    /// Returns operations authorized on the unprojected root.
    pub fn capabilities(self) -> HIRPlaceCapabilities {
        match self {
            Self::Local(place) => place.capabilities(),
            Self::InoutParameter(place) => place.capabilities(),
        }
    }

    /// Returns the local occurrence when this root has local identity.
    pub fn as_local(self) -> Option<&'place HIRLocalPlace> {
        match self {
            Self::Local(place) => Some(place),
            Self::InoutParameter(_) => None,
        }
    }

    /// Returns the parameter occurrence when this root has `inout` identity.
    pub fn as_inout_parameter(self) -> Option<&'place HIRInoutParameterPlace> {
        match self {
            Self::InoutParameter(place) => Some(place),
            Self::Local(_) => None,
        }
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

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use lace_source::{BytePosition, SourceManager, Span};

    use super::{
        HIRInoutParameterPlace, HIRLocalPlace, HIRPlace, HIRPlaceCapabilities, HIRPlaceProjection,
        HIRPlaceRootIdentity, HIRTupleElementPlaceProjection, LocalBindingID,
    };
    use crate::{DeclContentID, DeclRef, SemanticProgramID, SubstitutionEnvironmentID, TypeStore};

    /// Supplies same-program semantic identities and source extents without
    /// involving declaration lookup, which is intentionally outside the place
    /// representation's responsibility.
    struct TestContext {
        program: SemanticProgramID,
        types: TypeStore,
        use_span: Span,
        projection_span: Span,
        member_span: Span,
    }

    impl TestContext {
        fn new() -> Self {
            let program = SemanticProgramID::fresh();
            let types = TypeStore::new(program);
            let mut sources = SourceManager::new();
            let source = sources.add_source("places.lace", "value.0");
            let use_span = sources
                .span(source, BytePosition::new(0), BytePosition::new(5))
                .expect("test use span lies within its source");
            let projection_span = sources
                .span(source, BytePosition::new(0), BytePosition::new(7))
                .expect("test projection span lies within its source");
            let member_span = sources
                .span(source, BytePosition::new(6), BytePosition::new(7))
                .expect("test member span lies within its source");
            Self {
                program,
                types,
                use_span,
                projection_span,
                member_span,
            }
        }

        fn parameter(&self, ordinal: usize) -> DeclRef {
            DeclRef::new(
                DeclContentID::new(self.program, ordinal),
                SubstitutionEnvironmentID::new(self.program, 0),
            )
        }
    }

    #[test]
    fn root_identity_distinguishes_locals_and_inout_parameters() {
        let context = TestContext::new();
        let type_ = context.types.int32();
        let declaration = context.parameter(0);
        let local = HIRPlace::Local(HIRLocalPlace {
            span: context.use_span,
            binding: LocalBindingID::new(declaration, 0),
            stored_type: type_,
            capabilities: HIRPlaceCapabilities::READ_WRITE,
        });
        let parameter = HIRPlace::InoutParameter(HIRInoutParameterPlace::at_use(
            declaration,
            context.use_span,
            type_,
        ));

        let roots = HashSet::from([local.root_identity(), parameter.root_identity()]);
        assert_eq!(roots.len(), 2);
        assert!(matches!(
            local.root_identity(),
            HIRPlaceRootIdentity::Local(_)
        ));
        assert_eq!(
            parameter.root_identity(),
            HIRPlaceRootIdentity::InoutParameter(declaration)
        );
        assert!(local.try_root_local().is_some());
        assert!(local.root_inout_parameter().is_none());
        assert!(parameter.try_root_local().is_none());
        assert!(parameter.root_inout_parameter().is_some());
    }

    #[test]
    fn projection_flattens_an_inout_parameter_without_losing_root_meaning() {
        let context = TestContext::new();
        let element = context.types.int32();
        let inner_tuple = context
            .types
            .intern_tuple_type([element, element])
            .expect("two data types form a tuple");
        let outer_tuple = context
            .types
            .intern_tuple_type([inner_tuple, element])
            .expect("two data types form a tuple");
        let declaration = context.parameter(0);
        let place = HIRPlace::InoutParameter(HIRInoutParameterPlace::at_use(
            declaration,
            context.use_span,
            outer_tuple,
        ))
        .project_tuple_element(HIRTupleElementPlaceProjection::new(
            &context.types,
            context.projection_span,
            context.member_span,
            0,
            outer_tuple,
            inner_tuple,
        ))
        .project_tuple_element(HIRTupleElementPlaceProjection::new(
            &context.types,
            context.projection_span,
            context.member_span,
            1,
            inner_tuple,
            element,
        ));

        assert_eq!(
            place.root_identity(),
            HIRPlaceRootIdentity::InoutParameter(declaration)
        );
        assert_eq!(place.root().span(), context.use_span);
        assert_eq!(place.root().stored_type(), outer_tuple);
        assert!(place.root().capabilities().is_readable());
        assert!(place.root().capabilities().is_writable());
        assert_eq!(place.stored_type(), element);
        assert!(place.capabilities().is_writable());
        let HIRPlace::Projected(projected) = place else {
            panic!("one projection produces a projected place");
        };
        assert!(projected.try_root_local().is_none());
        assert!(projected.root_inout_parameter().is_some());
        assert!(matches!(
            projected.projections(),
            [
                HIRPlaceProjection::TupleElement(_),
                HIRPlaceProjection::TupleElement(_)
            ]
        ));
    }
}
