//! Durable identity and place meaning for function-local storage.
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
//! instead of discarding that distinction during name lookup.  Immutable
//! locals currently expose readable, non-writable places.  Mutable locals can
//! extend the capability vocabulary without changing the meaning of the data
//! type stored in a place.

use lace_source::Span;

use super::{CheckedTypeTerm, DeclRef, HIRControlFlowSummary, HIRExpression};

/// Stable identity of one local binding within one checked function.
///
/// The ordinal counts identity-bearing bindings in source order.  Wildcard
/// discards do not introduce storage and therefore do not consume an ordinal.
/// A failed prospective binding may leave a gap, but an identity is never
/// reused within its owning function.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LocalBindingID {
    owner: DeclRef,
    ordinal: usize,
}

impl LocalBindingID {
    fn new(owner: DeclRef, ordinal: usize) -> Self {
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
    const READ_ONLY: Self = Self {
        readable: true,
        writable: false,
    };

    /// Reports whether a value may be loaded from the place.
    pub fn is_readable(self) -> bool {
        self.readable
    }

    /// Reports whether a value may be stored into the place.
    pub fn is_writable(self) -> bool {
        self.writable
    }
}

/// Checked metadata published by an immutable named binding statement.
///
/// The source name remains useful for diagnostics and HIR dumps, but clients
/// must use [`Self::id`] to relate this declaration to local places and reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRLocalBinding {
    id: LocalBindingID,
    name: String,
    name_span: Span,
    stored_type: CheckedTypeTerm,
    capabilities: HIRPlaceCapabilities,
}

impl HIRLocalBinding {
    pub(super) fn new(reserved: ReservedLocalBinding, stored_type: CheckedTypeTerm) -> Self {
        Self {
            id: reserved.id,
            name: reserved.name,
            name_span: reserved.name_span,
            stored_type,
            capabilities: HIRPlaceCapabilities::READ_ONLY,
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

    /// Returns the data type stored in this local place.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        self.stored_type
    }

    /// Returns the access operations authorized for this local place.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        self.capabilities
    }
}

/// A checked immutable local declaration and its value-producing initializer.
///
/// The binding is published to sequential lookup only after the initializer's
/// statement inference root has solved and this durable HIR has been formed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRBindingStatement {
    span: Span,
    binding: HIRLocalBinding,
    initializer: HIRExpression,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRBindingStatement {
    pub(super) fn new(
        span: Span,
        binding: HIRLocalBinding,
        initializer: HIRExpression,
        control_flow_summary: HIRControlFlowSummary,
    ) -> Self {
        Self {
            span,
            binding,
            initializer,
            control_flow_summary,
        }
    }

    /// Returns the source extent of the complete binding statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the local introduced after the initializer completes.
    pub fn binding(&self) -> &HIRLocalBinding {
        &self.binding
    }

    /// Returns the checked expression evaluated to initialize this binding.
    pub fn initializer(&self) -> &HIRExpression {
        &self.initializer
    }

    /// Returns the structural outcomes of evaluating the initializer.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// A typed storage designation retained in checked HIR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRPlace {
    /// Storage introduced by one function-local binding.
    Local(HIRLocalPlace),
}

impl HIRPlace {
    /// Returns the source extent that selected this place.
    pub fn span(&self) -> Span {
        match self {
            Self::Local(place) => place.span(),
        }
    }

    /// Returns the data type stored in this place.
    pub fn stored_type(&self) -> CheckedTypeTerm {
        match self {
            Self::Local(place) => place.stored_type(),
        }
    }

    /// Returns the access operations authorized for this place.
    pub fn capabilities(&self) -> HIRPlaceCapabilities {
        match self {
            Self::Local(place) => place.capabilities(),
        }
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
    fn at_use(binding: &HIRLocalBinding, span: Span) -> Self {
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

/// Identity reserved before an initializer is checked but not yet in scope.
///
/// Reservation advances the owner's ordinal even if checking later fails.
/// Keeping this state distinct from [`HIRLocalBinding`] makes it impossible to
/// publish a solver-owned or non-data stored type to sequential lookup.
#[derive(Debug)]
pub(super) struct ReservedLocalBinding {
    id: LocalBindingID,
    name: String,
    name_span: Span,
}

/// Mutable lexical state threaded through one effective function-body sequence.
///
/// Statement scrap definitions receive this same environment, so their
/// bindings and uses participate in the surrounding source order.  Expression
/// checking only borrows the active prefix; mutation occurs at the statement
/// boundary after inference finishes.
#[derive(Debug)]
pub(super) struct LocalBindingEnvironment {
    owner: DeclRef,
    next_ordinal: usize,
    active: Vec<HIRLocalBinding>,
}

impl LocalBindingEnvironment {
    pub(super) fn new(owner: DeclRef) -> Self {
        Self {
            owner,
            next_ordinal: 0,
            active: Vec::new(),
        }
    }

    /// Reserves a never-reused identity without making the name visible.
    pub(super) fn reserve(
        &mut self,
        name: impl Into<String>,
        name_span: Span,
    ) -> ReservedLocalBinding {
        let id = LocalBindingID::new(self.owner, self.next_ordinal);
        self.next_ordinal += 1;
        ReservedLocalBinding {
            id,
            name: name.into(),
            name_span,
        }
    }

    /// Publishes one fully checked binding to subsequent statements.
    pub(super) fn commit(&mut self, binding: HIRLocalBinding) {
        assert_eq!(
            binding.id().owner(),
            self.owner,
            "a local environment accepts bindings owned by its function only"
        );
        self.active.push(binding);
    }

    /// Resolves the innermost active local with this spelling at one use site.
    pub(super) fn lookup_place(&self, name: &str, span: Span) -> Option<HIRPlace> {
        let binding = self
            .active
            .iter()
            .rev()
            .find(|binding| binding.name() == name)?;
        Some(HIRPlace::Local(HIRLocalPlace::at_use(binding, span)))
    }
}
