//! Structural control-flow facts retained by checked HIR.
//!
//! Semantic checking owns the point at which source statements acquire
//! execution meaning. Keeping a small flow algebra here lets that judgment be
//! recorded once, before lowering, without committing HIR to a particular CFG
//! representation. A summary distinguishes three ways an evaluated construct
//! can finish:
//!
//! - normal continuation reaches the following source construct;
//! - an explicit transfer reaches one resolved semantic target; and
//! - untargeted noncontinuation leaves no statically named successor.
//!
//! Sequential composition replaces only the left operand's normal path. Its
//! already-completed transfers and untargeted exits remain facts, while a left
//! operand with no normal continuation prevents the right operand from being
//! evaluated at all. Alternative union instead collects every outcome that
//! any mutually exclusive branch can produce. Conditional composition combines
//! those operations: evaluate a condition, then replace its normal path with
//! the union of the reachable alternatives.

use crate::DeclRef;

/// Stable identity of one semantic control-transfer destination.
///
/// The owning declaration reference carries the semantic-program identity, so
/// targets from independent checking requests cannot compare equal even when
/// their source declarations have the same spelling and position. `ordinal`
/// leaves room for declaration-local targets beyond the function exit.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct HIRControlTransferTargetID {
    owner: DeclRef,
    ordinal: usize,
}

/// Allocates declaration-owned transfer targets in effective statement order.
///
/// Function exit always owns ordinal zero. Structured statements and, later,
/// source control-transfer destinations consume the remaining ordinals while
/// semantic checking walks the effective statement sequence. Keeping that
/// counter in one value prevents nested blocks and literate scrap expansions
/// from inventing competing notions of source order.
pub(crate) struct HIRControlTransferTargetAllocator {
    owner: DeclRef,
    next_statement_ordinal: usize,
}

impl HIRControlTransferTargetAllocator {
    /// Starts a function-local target space immediately after its exit target.
    pub(crate) fn new(owner: DeclRef) -> Self {
        Self {
            owner,
            next_statement_ordinal: 1,
        }
    }

    /// Reserves the next structured-statement target in effective source order.
    pub(crate) fn allocate_statement_target(&mut self) -> HIRControlTransferTargetID {
        let target = HIRControlTransferTargetID {
            owner: self.owner,
            ordinal: self.next_statement_ordinal,
        };
        self.next_statement_ordinal += 1;
        target
    }
}

impl HIRControlTransferTargetID {
    pub(crate) fn function_exit(owner: DeclRef) -> Self {
        Self { owner, ordinal: 0 }
    }

    /// Returns the declaration whose control-flow graph owns this target.
    pub fn owner(self) -> DeclRef {
        self.owner
    }

    /// Returns the target's stable position within its owning declaration.
    pub fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// The source-level operation performed by an explicit control transfer.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum HIRControlTransferKind {
    /// Complete the surrounding function with its result value.
    Return,
}

/// One resolved explicit transfer retained by a structural flow summary.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct HIRControlTransfer {
    kind: HIRControlTransferKind,
    target: HIRControlTransferTargetID,
}

impl HIRControlTransfer {
    /// Returns the operation performed by this transfer.
    pub fn kind(&self) -> HIRControlTransferKind {
        self.kind
    }

    /// Returns the semantic destination selected for this transfer.
    pub fn target(&self) -> HIRControlTransferTargetID {
        self.target
    }
}

/// Compact structural outcomes for evaluating one checked HIR construct.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRControlFlowSummary {
    has_normal_continuation: bool,
    transfers: Vec<HIRControlTransfer>,
    has_untargeted_noncontinuation: bool,
}

impl HIRControlFlowSummary {
    /// Returns whether evaluation may reach the following construct.
    pub fn has_normal_continuation(&self) -> bool {
        self.has_normal_continuation
    }

    /// Returns distinct resolved transfer outcomes in first-discovery order.
    ///
    /// Multiple paths to the same kind and target contribute one outcome rather
    /// than one entry per transfer occurrence.
    pub fn transfers(&self) -> &[HIRControlTransfer] {
        &self.transfers
    }

    /// Returns whether evaluation may stop without a statically named target.
    pub fn has_untargeted_noncontinuation(&self) -> bool {
        self.has_untargeted_noncontinuation
    }

    pub(crate) fn normal() -> Self {
        Self {
            has_normal_continuation: true,
            transfers: Vec::new(),
            has_untargeted_noncontinuation: false,
        }
    }

    pub(crate) fn untargeted_noncontinuation() -> Self {
        Self {
            has_normal_continuation: false,
            transfers: Vec::new(),
            has_untargeted_noncontinuation: true,
        }
    }

    pub(crate) fn transfer(
        kind: HIRControlTransferKind,
        target: HIRControlTransferTargetID,
    ) -> Self {
        Self {
            has_normal_continuation: false,
            transfers: vec![HIRControlTransfer { kind, target }],
            has_untargeted_noncontinuation: false,
        }
    }

    /// Summarizes evaluating `self` and then `following` on every normal path.
    pub(crate) fn then(mut self, following: &Self) -> Self {
        if !self.has_normal_continuation {
            return self;
        }

        self.has_normal_continuation = following.has_normal_continuation;
        self.has_untargeted_noncontinuation |= following.has_untargeted_noncontinuation;
        for transfer in &following.transfers {
            if !self.transfers.contains(transfer) {
                self.transfers.push(*transfer);
            }
        }
        self
    }

    /// Adds every outcome obtainable from one mutually exclusive alternative.
    ///
    /// Unlike [`Self::then`], this operation does not make either operand
    /// contingent on the other's normal continuation. Normal and untargeted
    /// outcomes are unioned, while resolved transfers retain first-discovery
    /// order and appear at most once.
    pub(crate) fn union_with_alternative(mut self, alternative: &Self) -> Self {
        self.has_normal_continuation |= alternative.has_normal_continuation;
        self.has_untargeted_noncontinuation |= alternative.has_untargeted_noncontinuation;
        for transfer in &alternative.transfers {
            if !self.transfers.contains(transfer) {
                self.transfers.push(*transfer);
            }
        }
        self
    }

    /// Summarizes `self`, followed by one of the supplied alternatives.
    ///
    /// The alternatives must describe an exhaustive structural choice. An
    /// empty iterator is valid only when `self` cannot continue normally, as
    /// for a match over an uninhabited enum. Otherwise its normal path is
    /// replaced by the union of the alternatives, while its earlier transfers
    /// and untargeted exits remain.
    pub(crate) fn then_alternatives<'summary>(
        mut self,
        alternatives: impl IntoIterator<Item = &'summary Self>,
    ) -> Self {
        let mut alternatives = alternatives.into_iter().peekable();
        if !self.has_normal_continuation {
            return self;
        }
        assert!(
            alternatives.peek().is_some(),
            "conditional flow composition requires at least one alternative"
        );

        self.has_normal_continuation = false;
        for alternative in alternatives {
            self = self.union_with_alternative(alternative);
        }
        self
    }

    /// Summarizes `self`, followed by an exhaustive choice with no alternatives.
    ///
    /// The caller must hold separate semantic proof that the chosen value is
    /// uninhabited. Its normally returning evaluation path therefore ends
    /// without a statically named transfer target. Keeping this operation
    /// separate from [`Self::then_alternatives`] makes that exceptional proof
    /// obligation explicit while preserving transfers and failures that occur
    /// before the impossible value would have been produced.
    pub(crate) fn then_impossible_choice(mut self) -> Self {
        if self.has_normal_continuation {
            self.has_normal_continuation = false;
            self.has_untargeted_noncontinuation = true;
        }
        self
    }

    /// Summarizes a condition-controlled loop without constant evaluation.
    ///
    /// A normally completing condition can either be false, which reaches the
    /// following statement, or true, which evaluates the body. A normally
    /// completing body returns to the same structural choice, so repeating it
    /// cannot add an outcome kind beyond those already present in the body.
    /// This finite summary deliberately retains the false continuation even for
    /// a source literal `true`; constant control-flow reasoning is a separate
    /// optimization concern rather than a semantic reachability rule.
    pub(crate) fn while_loop(condition: &Self, body: &Self) -> Self {
        let condition_false = Self::normal();
        condition
            .clone()
            .then_alternatives([body, &condition_false])
    }

    pub(crate) fn then_transfer(
        self,
        kind: HIRControlTransferKind,
        target: HIRControlTransferTargetID,
    ) -> Self {
        self.then(&Self::transfer(kind, target))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{NameLookup, SemanticChecker};

    fn targets() -> (HIRControlTransferTargetID, HIRControlTransferTargetID) {
        let mut sources = lace_source::SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse for control-flow identities");
        let checker =
            SemanticChecker::new(crate::KernelSyntaxInput::new(kernel.module()), &[], &[]);
        let NameLookup::Unique(unit) = checker
            .declarations
            .lookup(checker.declarations.kernel_scope(), "Unit")
        else {
            panic!("the kernel should define exactly one Unit declaration")
        };
        let owner = unit.declaration();
        (
            HIRControlTransferTargetID { owner, ordinal: 0 },
            HIRControlTransferTargetID { owner, ordinal: 1 },
        )
    }

    #[test]
    fn noncontinuing_left_operand_ignores_every_right_outcome() {
        let (first, second) = targets();
        assert_eq!(first.owner(), second.owner());
        assert_eq!(first.ordinal(), 0);
        assert_eq!(second.ordinal(), 1);
        let left = HIRControlFlowSummary::transfer(HIRControlTransferKind::Return, first);
        let right = HIRControlFlowSummary {
            has_normal_continuation: true,
            transfers: vec![HIRControlTransfer {
                kind: HIRControlTransferKind::Return,
                target: second,
            }],
            has_untargeted_noncontinuation: true,
        };

        assert_eq!(left.clone().then(&right), left);
    }

    #[test]
    fn transfer_is_not_added_after_an_untargeted_noncontinuation() {
        let (target, _) = targets();
        let summary = HIRControlFlowSummary::untargeted_noncontinuation()
            .then_transfer(HIRControlTransferKind::Return, target);

        assert!(!summary.has_normal_continuation());
        assert!(summary.transfers().is_empty());
        assert!(summary.has_untargeted_noncontinuation());
    }

    #[test]
    fn composition_preserves_order_deduplicates_and_accumulates_exit_forms() {
        let (first, second) = targets();
        let initial = HIRControlFlowSummary {
            has_normal_continuation: true,
            transfers: vec![HIRControlTransfer {
                kind: HIRControlTransferKind::Return,
                target: first,
            }],
            has_untargeted_noncontinuation: false,
        };
        let following = HIRControlFlowSummary {
            has_normal_continuation: false,
            transfers: vec![
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: first,
                },
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: second,
                },
            ],
            has_untargeted_noncontinuation: true,
        };

        let composed = initial.then(&following);
        assert!(!composed.has_normal_continuation());
        assert!(composed.has_untargeted_noncontinuation());
        assert_eq!(
            composed.transfers(),
            [
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: first,
                },
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: second,
                },
            ]
        );
    }

    #[test]
    fn alternative_union_accumulates_each_distinct_outcome() {
        let (first, second) = targets();
        let first_alternative = HIRControlFlowSummary {
            has_normal_continuation: false,
            transfers: vec![HIRControlTransfer {
                kind: HIRControlTransferKind::Return,
                target: first,
            }],
            has_untargeted_noncontinuation: true,
        };
        let second_alternative = HIRControlFlowSummary {
            has_normal_continuation: true,
            transfers: vec![
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: first,
                },
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: second,
                },
            ],
            has_untargeted_noncontinuation: false,
        };

        let union = first_alternative.union_with_alternative(&second_alternative);

        assert!(union.has_normal_continuation());
        assert!(union.has_untargeted_noncontinuation());
        assert_eq!(
            union.transfers(),
            [
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: first,
                },
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: second,
                },
            ]
        );
    }

    #[test]
    fn continuing_condition_is_followed_by_the_union_of_its_alternatives() {
        let (condition_target, arm_target) = targets();
        let condition = HIRControlFlowSummary {
            has_normal_continuation: true,
            transfers: vec![HIRControlTransfer {
                kind: HIRControlTransferKind::Return,
                target: condition_target,
            }],
            has_untargeted_noncontinuation: false,
        };
        let returning_arm =
            HIRControlFlowSummary::transfer(HIRControlTransferKind::Return, arm_target);
        let continuing_arm = HIRControlFlowSummary::normal();

        let summary = condition.then_alternatives([&returning_arm, &continuing_arm]);

        assert!(summary.has_normal_continuation());
        assert!(!summary.has_untargeted_noncontinuation());
        assert_eq!(
            summary.transfers(),
            [
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: condition_target,
                },
                HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target: arm_target,
                },
            ]
        );
    }

    #[test]
    fn noncontinuing_condition_ignores_all_alternative_outcomes() {
        let (condition_target, arm_target) = targets();
        let condition =
            HIRControlFlowSummary::transfer(HIRControlTransferKind::Return, condition_target);
        let arm = HIRControlFlowSummary {
            has_normal_continuation: true,
            transfers: vec![HIRControlTransfer {
                kind: HIRControlTransferKind::Return,
                target: arm_target,
            }],
            has_untargeted_noncontinuation: true,
        };

        assert_eq!(condition.clone().then_alternatives([&arm]), condition);
    }

    #[test]
    fn noncontinuing_prefix_admits_an_empty_exhaustive_choice() {
        let (target, _) = targets();
        let prefix = HIRControlFlowSummary::transfer(HIRControlTransferKind::Return, target);

        assert_eq!(
            prefix
                .clone()
                .then_alternatives(std::iter::empty::<&HIRControlFlowSummary>()),
            prefix
        );
    }

    #[test]
    #[should_panic(expected = "conditional flow composition requires at least one alternative")]
    fn continuing_prefix_rejects_an_empty_exhaustive_choice() {
        HIRControlFlowSummary::normal()
            .then_alternatives(std::iter::empty::<&HIRControlFlowSummary>());
    }

    #[test]
    fn an_explicit_impossible_choice_ends_only_the_normal_prefix_path() {
        let (target, _) = targets();
        let prefix = HIRControlFlowSummary {
            has_normal_continuation: true,
            transfers: vec![HIRControlTransfer {
                kind: HIRControlTransferKind::Return,
                target,
            }],
            has_untargeted_noncontinuation: false,
        };

        assert_eq!(
            prefix.then_impossible_choice(),
            HIRControlFlowSummary {
                has_normal_continuation: false,
                transfers: vec![HIRControlTransfer {
                    kind: HIRControlTransferKind::Return,
                    target,
                }],
                has_untargeted_noncontinuation: true,
            }
        );
    }
}
