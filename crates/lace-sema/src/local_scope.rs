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
//! A named statement claims its future-plan entry and reserves stable identity
//! before checking its initializer.  The claimed entry is passed separately to
//! lookup, which lets `let value = value` identify its own later introduction
//! without corrupting the remaining suffix.  After inference closes, the
//! statement publishes either checked HIR meaning or a recovery entry whose
//! type is already durable. A valid written ascription can therefore keep its
//! canonical type after initializer failure, while an inferred failure remains
//! error-typed. Solver-owned drafts never cross that publication boundary.

use std::collections::VecDeque;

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
///
/// Unlike value lookup, assignment also needs to know whether a selected local
/// belongs to the current lexical frame. Until conditional SSA joins are
/// implemented, a write to an enclosing-frame local from inside an arm is a
/// deliberate capability boundary rather than a version that lowering may
/// silently discard.
pub(super) enum ActiveLocalAssignmentResolution {
    /// A valid local place and its relation to the current lexical frame.
    Place {
        place: HIRPlace,
        scope: LocalAssignmentScope,
    },
    /// Failed local meaning that blocks fallback without causing a cascade.
    Poisoned,
}

/// Lexical-frame relation relevant to temporary conditional-write support.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum LocalAssignmentScope {
    /// The destination was introduced in the frame being checked.
    Current,
    /// The destination belongs to an enclosing statement scope.
    Enclosing,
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
    next_ordinal: usize,
    scopes: Vec<SequentialLocalScope>,
}

impl LocalBindingEnvironment {
    /// Begins checking one function with its root scope's introduction order.
    pub(super) fn new(owner: DeclRef, future: Vec<FutureLocalBinding>) -> Self {
        Self {
            owner,
            next_ordinal: 0,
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

    /// Reaches and reserves the next named introduction in semantic order.
    ///
    /// Exact name and span agreement is a compiler invariant: disagreement
    /// means future-plan traversal and semantic traversal expanded different
    /// statement sequences.
    pub(super) fn begin_introduction(
        &mut self,
        name: impl Into<String>,
        name_span: Span,
    ) -> LocalBindingIntroduction {
        let name = name.into();
        let scope = self.current_scope_mut();
        let future = scope
            .future
            .pop_front()
            .expect("every reached named local must have a current-scope future-plan entry");
        assert_eq!(
            (future.name(), future.name_span()),
            (name.as_str(), name_span),
            "future-plan order must match the checked effective statement sequence"
        );

        let duplicate_name_span = scope
            .active
            .iter()
            .rev()
            .find(|binding| binding.name() == name)
            .map(ActiveLocalBinding::name_span);
        let reserved = ReservedLocalBinding {
            id: LocalBindingID::new(self.owner, self.next_ordinal),
            name,
            name_span,
        };
        self.next_ordinal += 1;

        LocalBindingIntroduction {
            reserved,
            future,
            duplicate_name_span,
        }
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
        let (_, binding) = self.find_active_binding(name)?;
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
        let (scope_index, binding) = self.find_active_binding(name)?;
        let assignment_scope = if scope_index + 1 == self.scopes.len() {
            LocalAssignmentScope::Current
        } else {
            LocalAssignmentScope::Enclosing
        };

        Some(match binding {
            ActiveLocalBinding::Checked(binding) => ActiveLocalAssignmentResolution::Place {
                place: HIRPlace::Local(HIRLocalPlace::at_use(binding, use_span)),
                scope: assignment_scope,
            },
            ActiveLocalBinding::Poisoned(_) => ActiveLocalAssignmentResolution::Poisoned,
        })
    }

    /// Finds an active local that shadows declaration-backed type lookup.
    pub(super) fn find_active_type_shadow(&self, name: &str) -> Option<ActiveLocalTypeShadow> {
        let (_, binding) = self.find_active_binding(name)?;
        let stored_type = match binding {
            ActiveLocalBinding::Checked(binding) => binding.stored_type(),
            ActiveLocalBinding::Poisoned(binding) => binding.stored_type,
        };

        Some(ActiveLocalTypeShadow {
            stored_type,
            introduction_span: binding.name_span(),
        })
    }

    /// Finds the nearest active spelling and the lexical frame that owns it.
    ///
    /// Value lookup, assignment, and type-category diagnostics are projections
    /// of the same shadowing decision. Centralizing the inward-to-outward walk
    /// prevents those contexts from silently disagreeing about which binding
    /// wins while still letting assignment observe its frame relationship.
    fn find_active_binding(&self, name: &str) -> Option<(usize, &ActiveLocalBinding)> {
        self.scopes
            .iter()
            .enumerate()
            .rev()
            .find_map(|(index, scope)| {
                scope
                    .active
                    .iter()
                    .rev()
                    .find(|binding| binding.name() == name)
                    .map(|binding| (index, binding))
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
        current: Option<&'scope FutureLocalBinding>,
    ) -> Option<&'scope FutureLocalBinding> {
        current
            .filter(|binding| binding.name() == name)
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
