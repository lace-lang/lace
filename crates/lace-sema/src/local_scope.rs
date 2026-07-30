//! Sequential lexical scope for function-local bindings.
//!
//! Every Lace statement block has one **effective statement sequence**: direct
//! statements and recursively expanded statement-scrap definitions contribute
//! bindings in the exact order in which the checker visits them. Nested blocks
//! add nested sequences owned by the same function. A single ordinary symbol
//! table is not enough to model those cursors. An earlier use may need to
//! distinguish an actually unknown name from a binding introduced later, while
//! a failed introduction must remain visible to recovery without masquerading
//! as valid checked HIR.
//!
//! The local environment therefore gives every sequential statement scope two
//! deliberately separate views:
//!
//! - the *future plan* is an owned ordered description whose remaining suffix
//!   is consumed from the front as checking advances; and
//! - the *active prefix* contains only durable checked bindings or private
//!   poisoned recovery entries.
//!
//! Scope frames form one function-owned stack. Active lookup walks that stack
//! from the innermost frame outward, while duplicate detection considers only
//! the current frame so a nested block can shadow an enclosing local. Future
//! lookup follows the same lexical order without making any planned binding
//! active. Entering a sibling arm pushes a fresh frame and leaving it discards
//! that arm's active bindings; no map is cloned or merged across alternatives.
//! Stable local identity remains function-wide because one ordinal allocator
//! sits outside the frames.
//!
//! A binding statement claims all of its named leaves and reserves their stable
//! identities before checking its initializer. The claimed group is passed
//! separately to lookup, which lets every self- or sibling-reference identify
//! its own later introduction without corrupting the remaining suffix. After
//! inference closes, all unique leaves publish either checked HIR meaning or
//! recovery entries whose types are already durable. A valid written
//! ascription can therefore keep canonical recovery types after initializer
//! failure, while inferred failures remain error-typed. Solver-owned drafts
//! never cross that publication boundary.

use std::{cell::Cell, collections::VecDeque};

use lace_source::Span;

use super::{
    CheckedTypeTerm, DeclRef, HIRLocalBinding, HIRLocalPlace, HIRPlace, LocalBindingID,
    LocalBindingMutability,
};

/// One named introduction in the not-yet-checked sequence suffix.
///
/// The plan carries only lexical presentation data.  Stable identity belongs
/// to the checking traversal and is reserved when that traversal reaches the
/// introduction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct FutureLocalBinding {
    name: String,
    name_span: Span,
}

impl FutureLocalBinding {
    /// Records one named binder in effective statement order.
    pub(super) fn new(name: impl Into<String>, name_span: Span) -> Self {
        Self {
            name: name.into(),
            name_span,
        }
    }

    /// Returns the spelling that will enter scope at this introduction.
    pub(super) fn name(&self) -> &str {
        &self.name
    }

    /// Returns the exact source extent of the later introduction.
    pub(super) fn name_span(&self) -> Span {
        self.name_span
    }
}

/// Identity and spelling reserved for one reached named introduction.
///
/// Reservation advances the function's ordinal even if checking later fails.
/// Keeping this state distinct from [`HIRLocalBinding`] prevents a draft type
/// from entering durable lexical lookup.
#[derive(Clone, Debug)]
pub(super) struct ReservedLocalBinding {
    pub(super) id: LocalBindingID,
    pub(super) name: String,
    pub(super) name_span: Span,
}

/// Function-wide allocator for stable local-binding identities.
///
/// Lexical frames answer where a name is visible; this allocator answers which
/// durable local a successful introduction denotes. Keeping those concerns
/// separate lets statement-arm frames and expression-arm pattern scopes share
/// one source-order identity stream without making expression prechecking
/// mutate sequential visibility state. The cell is deliberately limited to a
/// monotonic ordinal: no name or type meaning is hidden behind interior
/// mutability.
#[derive(Debug)]
pub(super) struct LocalBindingIdentityAllocator {
    owner: DeclRef,
    next_ordinal: Cell<usize>,
}

impl LocalBindingIdentityAllocator {
    /// Begins one function-owned identity stream.
    pub(super) fn new(owner: DeclRef) -> Self {
        Self {
            owner,
            next_ordinal: Cell::new(0),
        }
    }

    /// Reserves one durable identity without publishing lexical meaning.
    pub(super) fn reserve(&self, name: impl Into<String>, name_span: Span) -> ReservedLocalBinding {
        let ordinal = self.next_ordinal.get();
        self.next_ordinal.set(ordinal + 1);
        ReservedLocalBinding {
            id: LocalBindingID::new(self.owner, ordinal),
            name: name.into(),
            name_span,
        }
    }

    /// Returns the function declaration that owns every reserved identity.
    pub(super) fn owner(&self) -> DeclRef {
        self.owner
    }
}

/// One reached introduction while its statement inference root is open.
///
/// The current future-plan entry remains available for self-use diagnostics.
/// `duplicate_name_span` records an earlier active binding, when present; such
/// an introduction is still checked but can never replace that earlier entry.
#[derive(Debug)]
pub(super) struct LocalBindingIntroduction {
    reserved: ReservedLocalBinding,
    future: FutureLocalBinding,
    duplicate_name_span: Option<Span>,
}

impl LocalBindingIntroduction {
    /// Returns a copy of the reserved durable identity for a checking draft.
    pub(super) fn reserved_binding(&self) -> ReservedLocalBinding {
        self.reserved.clone()
    }

    /// Returns the claimed introduction used for self-reference lookahead.
    pub(super) fn future_binding(&self) -> &FutureLocalBinding {
        &self.future
    }

    /// Returns the earlier active declaration that makes this a duplicate.
    pub(super) fn duplicate_name_span(&self) -> Option<Span> {
        self.duplicate_name_span
    }

    /// Reports whether this introduction may publish new lexical meaning.
    pub(super) fn is_unique(&self) -> bool {
        self.duplicate_name_span.is_none()
    }
}

/// Durable result of looking in the already-checked local prefix.
pub(super) enum ActiveLocalResolution {
    /// A valid local designates a typed place at this use site.
    Place(HIRPlace),
    /// A failed local blocks outer fallback and contributes durable recovery type meaning.
    Poisoned(CheckedTypeTerm),
}

/// Local meaning needed by a place-required assignment destination.
pub(super) enum ActiveLocalAssignmentResolution {
    /// A valid local designates a typed place without reading its value.
    Place(HIRPlace),
    /// Failed local meaning that blocks fallback without causing a cascade.
    Poisoned,
}

/// Local meaning needed when an identifier appears as a type expression.
///
/// A local never denotes a type in the current language model, but its durable
/// stored type and introduction span let annotation checking report that
/// category error without falling through to an outer declaration of the same
/// name.
pub(super) struct ActiveLocalTypeShadow {
    pub(super) stored_type: CheckedTypeTerm,
    pub(super) introduction_span: Span,
}

#[derive(Debug)]
enum ActiveLocalBinding {
    Checked(HIRLocalBinding),
    Poisoned(PoisonedLocalBinding),
}

impl ActiveLocalBinding {
    fn name(&self) -> &str {
        match self {
            Self::Checked(binding) => binding.name(),
            Self::Poisoned(binding) => &binding.name,
        }
    }

    fn name_span(&self) -> Span {
        match self {
            Self::Checked(binding) => binding.name_span(),
            Self::Poisoned(binding) => binding.name_span,
        }
    }
}

/// Private durable meaning for a named statement that failed to produce HIR.
///
/// Keeping identity, type, and mutability makes this entry structurally ready
/// for assignment-aware recovery. Inferred or invalid-ascription failures use
/// the error type, so lookup suppresses cascades without authorizing a place
/// read.
#[derive(Debug)]
struct PoisonedLocalBinding {
    id: LocalBindingID,
    name: String,
    name_span: Span,
    stored_type: CheckedTypeTerm,
    mutability: LocalBindingMutability,
}

/// The future suffix and active prefix of one sequential statement scope.
#[derive(Debug)]
struct SequentialLocalScope {
    future: VecDeque<FutureLocalBinding>,
    active: Vec<ActiveLocalBinding>,
}

impl SequentialLocalScope {
    fn new(future: Vec<FutureLocalBinding>) -> Self {
        Self {
            future: future.into(),
            active: Vec::new(),
        }
    }
}

/// Mutable lexical cursor for all sequential scopes in one function.
///
/// Statement-scrap expansion borrows the current frame because it contributes
/// to the surrounding effective sequence. A nested source block instead pushes
/// one frame while retaining enclosing active prefixes and the function-wide
/// ordinal allocator. A different function constructs a fresh environment and
/// can observe neither the frames nor identities owned here.
#[derive(Debug)]
pub(super) struct LocalBindingEnvironment {
    owner: DeclRef,
    scopes: Vec<SequentialLocalScope>,
}

impl LocalBindingEnvironment {
    /// Begins checking one function with its root scope's introduction order.
    pub(super) fn new(owner: DeclRef, future: Vec<FutureLocalBinding>) -> Self {
        Self {
            owner,
            scopes: vec![SequentialLocalScope::new(future)],
        }
    }

    /// Enters one nested sequential scope with its independent future plan.
    ///
    /// Enclosing active prefixes remain visible through lexical lookup, but the
    /// new frame owns duplicate detection, future consumption, and every local
    /// published while it is current. Callers must pair this operation with
    /// [`Self::leave_scope`] even when nested checking reports diagnostics.
    pub(super) fn enter_scope(&mut self, future: Vec<FutureLocalBinding>) {
        self.scopes.push(SequentialLocalScope::new(future));
    }

    /// Leaves the current nested scope after its complete sequence was visited.
    ///
    /// The root frame belongs to the function and cannot be removed here. An
    /// unconsumed future entry means syntax planning and semantic traversal
    /// disagreed, so leaving such a frame is an internal compiler error.
    pub(super) fn leave_scope(&mut self) {
        assert!(
            self.scopes.len() > 1,
            "function-local scope traversal cannot leave its root frame"
        );
        self.assert_current_future_plan_consumed();
        self.scopes.pop();
    }

    /// Returns the lexical frame receiving the current statement's effects.
    fn current_scope(&self) -> &SequentialLocalScope {
        self.scopes
            .last()
            .expect("a function-local environment always retains its root scope")
    }

    /// Mutably returns the frame receiving the current statement's effects.
    fn current_scope_mut(&mut self) -> &mut SequentialLocalScope {
        self.scopes
            .last_mut()
            .expect("a function-local environment always retains its root scope")
    }

    /// Reaches and reserves one statement's named introductions in semantic order.
    ///
    /// Exact name and span agreement with the future plan is a compiler
    /// invariant. Names from the same pattern are compared with one another as
    /// well as the active prefix, because all are reserved before any is
    /// published.
    pub(super) fn begin_introductions(
        &mut self,
        bindings: impl IntoIterator<Item = (String, Span)>,
        identities: &LocalBindingIdentityAllocator,
    ) -> Vec<LocalBindingIntroduction> {
        let bindings = bindings.into_iter().collect::<Vec<_>>();
        assert_eq!(
            identities.owner(),
            self.owner,
            "one function-local scope and identity stream must share an owner",
        );
        let scope = self.current_scope_mut();
        let mut introductions: Vec<LocalBindingIntroduction> = Vec::with_capacity(bindings.len());

        for (name, name_span) in bindings {
            let future = scope
                .future
                .pop_front()
                .expect("every reached named local must have a current-scope future-plan entry");
            assert_eq!(
                (future.name(), future.name_span()),
                (name.as_str(), name_span),
                "future-plan order must match the checked effective statement sequence"
            );

            // An already-active declaration is the actual lexical owner even
            // when this one pattern repeats the conflicting spelling. Only
            // names absent from the active prefix use an earlier sibling as
            // their first binding.
            let duplicate_name_span = scope
                .active
                .iter()
                .rev()
                .find(|binding| binding.name() == name)
                .map(ActiveLocalBinding::name_span)
                .or_else(|| {
                    introductions
                        .iter()
                        .find(|introduction| introduction.reserved.name == name)
                        .map(|introduction| introduction.reserved.name_span)
                });
            let reserved = identities.reserve(name, name_span);
            introductions.push(LocalBindingIntroduction {
                reserved,
                future,
                duplicate_name_span,
            });
        }

        introductions
    }

    /// Publishes an already-checked match-pattern local in the current arm.
    ///
    /// Pattern checking reserves identities before an arm body is entered so
    /// expression and statement matches use one representation. A statement
    /// arm then installs those immutable locals at the front of its fresh
    /// sequential frame. Body declarations consequently diagnose duplicate
    /// names against pattern binders, while leaving the frame discards both.
    pub(super) fn publish_match_pattern_binding(&mut self, binding: HIRLocalBinding) {
        assert_eq!(
            binding.id().owner(),
            self.owner,
            "a match-pattern binding belongs to its enclosing function",
        );
        assert!(
            self.current_scope()
                .active
                .iter()
                .all(|active| active.name() != binding.name()),
            "semantic pattern checking rejects duplicate arm bindings before publication",
        );
        self.current_scope_mut()
            .active
            .push(ActiveLocalBinding::Checked(binding));
    }

    /// Publishes one fully checked, unique binding to subsequent statements.
    pub(super) fn publish_checked(
        &mut self,
        introduction: &LocalBindingIntroduction,
        binding: HIRLocalBinding,
    ) {
        assert!(
            introduction.is_unique(),
            "a duplicate introduction cannot replace its earlier binding"
        );
        assert_eq!(
            binding.id(),
            introduction.reserved.id,
            "checked HIR must retain the identity reserved for its introduction"
        );
        self.current_scope_mut()
            .active
            .push(ActiveLocalBinding::Checked(binding));
    }

    /// Publishes durable recovery meaning after a unique failed introduction.
    pub(super) fn publish_poisoned(
        &mut self,
        introduction: &LocalBindingIntroduction,
        stored_type: CheckedTypeTerm,
        mutability: LocalBindingMutability,
    ) {
        assert!(
            introduction.is_unique(),
            "a duplicate introduction cannot publish recovery meaning"
        );
        let reserved = &introduction.reserved;
        self.current_scope_mut()
            .active
            .push(ActiveLocalBinding::Poisoned(PoisonedLocalBinding {
                id: reserved.id,
                name: reserved.name.clone(),
                name_span: reserved.name_span,
                stored_type,
                mutability,
            }));
    }

    /// Resolves a name in the durable active prefix at one use site.
    pub(super) fn resolve_active(
        &self,
        name: &str,
        use_span: Span,
    ) -> Option<ActiveLocalResolution> {
        let binding = self.find_active_binding(name)?;
        Some(match binding {
            ActiveLocalBinding::Checked(binding) => ActiveLocalResolution::Place(HIRPlace::Local(
                HIRLocalPlace::at_use(binding, use_span),
            )),
            ActiveLocalBinding::Poisoned(binding) => {
                debug_assert_eq!(
                    binding.id.owner(),
                    self.owner,
                    "poisoned recovery remains owned by this function"
                );
                debug_assert!(
                    binding.mutability.capabilities().is_readable(),
                    "binding recovery retains a readable place capability"
                );
                ActiveLocalResolution::Poisoned(binding.stored_type)
            }
        })
    }

    /// Resolves an assignment destination without converting its place to a read.
    pub(super) fn resolve_active_assignment(
        &self,
        name: &str,
        use_span: Span,
    ) -> Option<ActiveLocalAssignmentResolution> {
        let binding = self.find_active_binding(name)?;
        Some(match binding {
            ActiveLocalBinding::Checked(binding) => ActiveLocalAssignmentResolution::Place(
                HIRPlace::Local(HIRLocalPlace::at_use(binding, use_span)),
            ),
            ActiveLocalBinding::Poisoned(_) => ActiveLocalAssignmentResolution::Poisoned,
        })
    }

    /// Finds an active local that shadows declaration-backed type lookup.
    pub(super) fn find_active_type_shadow(&self, name: &str) -> Option<ActiveLocalTypeShadow> {
        let binding = self.find_active_binding(name)?;
        let stored_type = match binding {
            ActiveLocalBinding::Checked(binding) => binding.stored_type(),
            ActiveLocalBinding::Poisoned(binding) => binding.stored_type,
        };

        Some(ActiveLocalTypeShadow {
            stored_type,
            introduction_span: binding.name_span(),
        })
    }

    /// Finds the nearest active spelling.
    ///
    /// Value lookup, assignment, and type-category diagnostics are projections
    /// of the same shadowing decision. Centralizing the inward-to-outward walk
    /// prevents those contexts from silently disagreeing about which binding
    /// wins.
    fn find_active_binding(&self, name: &str) -> Option<&ActiveLocalBinding> {
        self.scopes.iter().rev().find_map(|scope| {
            scope
                .active
                .iter()
                .rev()
                .find(|binding| binding.name() == name)
        })
    }

    /// Finds the nearest not-yet-visible introduction with this spelling.
    ///
    /// A claimed current introduction precedes every still-owned suffix and is
    /// supplied separately because claiming it removed it from the current
    /// frame. Remaining plans are searched from inner to outer scope, matching
    /// the order in which moving a later binding earlier could cover the use.
    pub(super) fn find_future<'scope>(
        &'scope self,
        name: &str,
        current: &'scope [LocalBindingIntroduction],
    ) -> Option<&'scope FutureLocalBinding> {
        current
            .iter()
            .map(LocalBindingIntroduction::future_binding)
            .find(|binding| binding.name() == name)
            .or_else(|| {
                self.scopes
                    .iter()
                    .rev()
                    .find_map(|scope| scope.future.iter().find(|binding| binding.name() == name))
            })
    }

    /// Verifies that checking consumed the current scope's complete future plan.
    fn assert_current_future_plan_consumed(&self) {
        assert!(
            self.current_scope().future.is_empty(),
            "semantic traversal must consume the current scope's complete future-local plan"
        );
    }

    /// Verifies that function checking closed every nested scope and consumed its root plan.
    pub(super) fn assert_function_scope_complete(&self) {
        assert_eq!(
            self.scopes.len(),
            1,
            "function checking must leave exactly its root local scope"
        );
        self.assert_current_future_plan_consumed();
    }
}
