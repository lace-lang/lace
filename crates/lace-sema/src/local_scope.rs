//! Sequential lexical scope for function-local bindings.
//!
//! A Lace function body has one **effective statement sequence**: direct
//! statements and recursively expanded statement-scrap definitions contribute
//! bindings in the exact order in which the checker visits them.  A single
//! ordinary symbol table is not enough to model that sequence.  An earlier use
//! may need to distinguish an actually unknown name from a binding introduced
//! later, while a failed introduction must remain visible to recovery without
//! masquerading as valid checked HIR.
//!
//! The local environment therefore keeps two deliberately separate views:
//!
//! - the *future plan* is an owned ordered description whose remaining suffix
//!   is consumed from the front as checking advances; and
//! - the *active prefix* contains only durable checked bindings or private
//!   poisoned recovery entries.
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
    CheckedTypeTerm, DeclRef, HIRLocalBinding, HIRLocalPlace, HIRPlace, HIRPlaceCapabilities,
    LocalBindingID,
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
/// Keeping identity, type, and capabilities makes this entry structurally
/// ready for ascribed recovery. Inferred or invalid-ascription failures use the
/// error type, so lookup suppresses cascades without authorizing a place read.
#[derive(Debug)]
struct PoisonedLocalBinding {
    id: LocalBindingID,
    name: String,
    name_span: Span,
    stored_type: CheckedTypeTerm,
    capabilities: HIRPlaceCapabilities,
}

/// Mutable lexical cursor for one function's effective statement sequence.
///
/// Both collections are function-owned.  Statement-scrap expansion borrows
/// this same environment, whereas a different function constructs a fresh
/// instance and can observe neither collection.
#[derive(Debug)]
pub(super) struct LocalBindingEnvironment {
    owner: DeclRef,
    next_ordinal: usize,
    future: VecDeque<FutureLocalBinding>,
    active: Vec<ActiveLocalBinding>,
}

impl LocalBindingEnvironment {
    /// Begins checking one function with its precomputed introduction order.
    pub(super) fn new(owner: DeclRef, future: Vec<FutureLocalBinding>) -> Self {
        Self {
            owner,
            next_ordinal: 0,
            future: future.into(),
            active: Vec::new(),
        }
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
        let future = self
            .future
            .pop_front()
            .expect("every reached named local must have a future-plan entry");
        assert_eq!(
            (future.name(), future.name_span()),
            (name.as_str(), name_span),
            "future-plan order must match the checked effective statement sequence"
        );

        let duplicate_name_span = self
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
        self.active.push(ActiveLocalBinding::Checked(binding));
    }

    /// Publishes durable recovery meaning after a unique failed introduction.
    pub(super) fn publish_poisoned(
        &mut self,
        introduction: &LocalBindingIntroduction,
        stored_type: CheckedTypeTerm,
    ) {
        assert!(
            introduction.is_unique(),
            "a duplicate introduction cannot publish recovery meaning"
        );
        let reserved = &introduction.reserved;
        self.active
            .push(ActiveLocalBinding::Poisoned(PoisonedLocalBinding {
                id: reserved.id,
                name: reserved.name.clone(),
                name_span: reserved.name_span,
                stored_type,
                capabilities: HIRPlaceCapabilities::READ_ONLY,
            }));
    }

    /// Resolves a name in the durable active prefix at one use site.
    pub(super) fn resolve_active(
        &self,
        name: &str,
        use_span: Span,
    ) -> Option<ActiveLocalResolution> {
        let binding = self
            .active
            .iter()
            .rev()
            .find(|binding| binding.name() == name)?;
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
                    binding.capabilities.is_readable() && !binding.capabilities.is_writable(),
                    "immutable recovery retains read-only place capabilities"
                );
                ActiveLocalResolution::Poisoned(binding.stored_type)
            }
        })
    }

    /// Finds an active local that shadows declaration-backed type lookup.
    pub(super) fn find_active_type_shadow(&self, name: &str) -> Option<ActiveLocalTypeShadow> {
        let binding = self
            .active
            .iter()
            .rev()
            .find(|binding| binding.name() == name)?;
        let stored_type = match binding {
            ActiveLocalBinding::Checked(binding) => binding.stored_type(),
            ActiveLocalBinding::Poisoned(binding) => binding.stored_type,
        };

        Some(ActiveLocalTypeShadow {
            stored_type,
            introduction_span: binding.name_span(),
        })
    }

    /// Finds the nearest not-yet-visible introduction with this spelling.
    ///
    /// A claimed current introduction precedes the still-owned suffix.  It is
    /// supplied separately because removing it from the queue is what keeps
    /// subsequent statement alignment exact.
    pub(super) fn find_future<'scope>(
        &'scope self,
        name: &str,
        current: Option<&'scope FutureLocalBinding>,
    ) -> Option<&'scope FutureLocalBinding> {
        current
            .filter(|binding| binding.name() == name)
            .or_else(|| self.future.iter().find(|binding| binding.name() == name))
    }

    /// Verifies that checking visited every precomputed named introduction.
    pub(super) fn assert_future_plan_consumed(&self) {
        assert!(
            self.future.is_empty(),
            "semantic traversal must consume the complete future-local plan"
        );
    }
}
