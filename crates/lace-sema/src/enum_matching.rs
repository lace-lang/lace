//! Checked best-match case-tag decisions over nominal enum values.
//!
//! Source match arms are a presentation list, not a priority chain. Semantic
//! checking resolves their patterns against one exact enum application, proves
//! application-specific coverage, and records visible exact-case selections
//! plus an optional fallback. That sparse plan decides every runtime-possible
//! case without copying hidden case identities across the use-site visibility
//! boundary. Both statement and expression HIR retain the same
//! [`HIRMatchDecisionPlan`], including the applied scrutinee type, so later
//! lowering consumes a sealed decision instead of interpreting pattern syntax,
//! source order, or generic substitutions again.
//!
//! Exact case patterns and the equivalent wildcard/default pattern form the
//! first statically comparable subset. An exact case is strictly more specific
//! than the general pattern; distinct exact cases are disjoint. This keeps
//! applicability, specificity, exhaustiveness, and unreachable-arm detection
//! in one semantic operation while statement and expression arms retain their
//! different body representations.
//!
//! The initial positional payload sub-patterns, `_` and `let <name>`, are
//! irrefutable after an exact case tag matches, so they do not refine
//! applicability or coverage beyond that case. Semantic checking instead joins
//! each position to its declaration-owned payload slot. It plans that shape
//! without local identities, then materializes immutable function-owned
//! bindings immediately before traversing the corresponding arm body.

use std::collections::{hash_map::Entry, HashMap, HashSet};

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    EnumCasePayloadSubpatternSyntax, MatchArmPatternSyntax, MatchExpressionSyntax,
    MatchStatementSyntax,
};

use crate::{
    declaration_visibility::IndexedDeclarationAvailability,
    elaboration::{CheckedExpressionDraft, DeferredExpression, PrecheckedExpression},
    nominal_instantiation::AppliedNominalInstantiationError,
    solver::{ActiveInferenceRoot, InferenceDraftOwner, SolvedInferenceRoot, SolverError},
    CheckedTypeTerm, DeclContentKind, EnumCaseID, EnumCasePayloadSlotID, EnumCaseUseSiteInventory,
    EnumID, EnumSignature, FunctionBodyEnvironment, HIRBlock, HIRControlFlowSummary,
    HIRErrorExpression, HIRExpression, HIRLocalBinding, LocalBindingMutability, NameLookup,
    SemanticChecker, TypeData,
};

/// Identifies one source-written arm within its owning HIR match.
///
/// The identity is match-local: clients obtain it from an arm or decision plan
/// and use it only with that same [`HIRMatchStatement`] or
/// [`HIRMatchExpression`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct HIRMatchArmIndex {
    index: usize,
}

impl HIRMatchArmIndex {
    pub(crate) fn new(index: usize) -> Self {
        Self { index }
    }

    /// Returns this arm's source-presentation index in its owning match.
    pub fn index(self) -> usize {
        self.index
    }
}

/// Semantic pattern retained by a checked narrow match arm.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIRMatchPattern {
    /// One exact owner-qualified enum case and its positional payload shape.
    EnumCase {
        /// The stable semantic case tested by this pattern.
        case: EnumCaseID,
        /// The exact source extent of the written case pattern.
        span: Span,
        /// One checked sub-pattern per exact declaration-owned payload slot.
        payload: Box<[HIREnumCasePayloadPattern]>,
    },
    /// The general pattern denoted by either `case _` or `default`.
    Wildcard {
        /// The exact source extent of the written general pattern.
        span: Span,
    },
}

impl HIRMatchPattern {
    /// Returns the source extent of this checked pattern.
    pub fn span(&self) -> Span {
        match self {
            Self::EnumCase { span, .. } | Self::Wildcard { span } => *span,
        }
    }

    /// Returns the exact enum case tested by this pattern, when present.
    pub fn enum_case(&self) -> Option<EnumCaseID> {
        match self {
            Self::EnumCase { case, .. } => Some(*case),
            Self::Wildcard { .. } => None,
        }
    }

    /// Returns exact positional payload patterns, or `None` for a general arm.
    pub fn payload(&self) -> Option<&[HIREnumCasePayloadPattern]> {
        match self {
            Self::EnumCase { payload, .. } => Some(payload),
            Self::Wildcard { .. } => None,
        }
    }

    /// Iterates immutable locals introduced by positional binding sub-patterns.
    pub fn introduced_locals(&self) -> impl Iterator<Item = &HIRLocalBinding> {
        self.payload()
            .into_iter()
            .flatten()
            .filter_map(HIREnumCasePayloadPattern::binding)
    }
}

/// One exact payload slot and the positional action selected by source.
///
/// Keeping the slot identity on both variants prevents later lowering from
/// reconstructing declaration order. A named variant additionally carries the
/// complete function-owned local metadata needed to seed that arm's local
/// environment; a wildcard remains explicit and consumes no local identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HIREnumCasePayloadPattern {
    /// Extract this exact slot into one immutable arm-local binding.
    Binding(Box<HIREnumCasePayloadBindingPattern>),
    /// Match and deliberately ignore this exact slot.
    Wildcard {
        /// The declaration-owned slot ignored at this position.
        slot: EnumCasePayloadSlotID,
        /// The source wildcard extent.
        span: Span,
    },
}

impl HIREnumCasePayloadPattern {
    /// Returns the exact declaration-owned payload position.
    pub fn slot(&self) -> EnumCasePayloadSlotID {
        match self {
            Self::Binding(binding) => binding.slot(),
            Self::Wildcard { slot, .. } => *slot,
        }
    }

    /// Returns the introduced local only for a binding sub-pattern.
    pub fn binding(&self) -> Option<&HIRLocalBinding> {
        match self {
            Self::Binding(binding) => Some(binding.binding()),
            Self::Wildcard { .. } => None,
        }
    }

    /// Returns the exact source sub-pattern extent.
    pub fn span(&self) -> Span {
        match self {
            Self::Binding(binding) => binding.span(),
            Self::Wildcard { span, .. } => *span,
        }
    }
}

/// Checked evidence joining one payload slot to its stable arm-local place.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIREnumCasePayloadBindingPattern {
    slot: EnumCasePayloadSlotID,
    span: Span,
    binding: HIRLocalBinding,
}

impl HIREnumCasePayloadBindingPattern {
    fn new(
        slot: EnumCasePayloadSlotID,
        span: Span,
        expected_type: CheckedTypeTerm,
        binding: HIRLocalBinding,
    ) -> Self {
        assert_eq!(
            binding.stored_type(),
            expected_type,
            "a payload binding stores its exact declaration-slot type",
        );
        Self {
            slot,
            span,
            binding,
        }
    }

    /// Returns the exact declaration-owned payload position.
    pub fn slot(&self) -> EnumCasePayloadSlotID {
        self.slot
    }

    /// Returns the complete positional source extent.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the immutable function-owned local introduced by this slot.
    pub fn binding(&self) -> &HIRLocalBinding {
        &self.binding
    }
}

/// One exact enum case and the unique best arm selected for it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct HIRMatchCaseDecision {
    case: EnumCaseID,
    arm: HIRMatchArmIndex,
}

impl HIRMatchCaseDecision {
    pub(crate) fn new(case: EnumCaseID, arm: HIRMatchArmIndex) -> Self {
        Self { case, arm }
    }

    /// Returns the exact case tested by the selected arm.
    pub fn case(&self) -> EnumCaseID {
        self.case
    }

    /// Returns the unique best applicable arm for this case.
    pub fn arm(&self) -> HIRMatchArmIndex {
        self.arm
    }
}

/// Sealed best-match evidence shared by statement and expression HIR.
///
/// Exact decisions appear in case-ordinal order and contain only possible cases
/// visible at the use site. The optional fallback selects every other
/// runtime-possible case, including any possible case hidden behind the
/// visibility boundary. The exact scrutinee type retains the application needed
/// to distinguish those cases from impossible source cases without publishing
/// hidden identities. A fully uninhabited application may therefore have no
/// exact decisions and no fallback. Semantic checking is the only producer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRMatchDecisionPlan {
    enumeration: EnumID,
    scrutinee_type: CheckedTypeTerm,
    exact: Box<[HIRMatchCaseDecision]>,
    fallback: Option<HIRMatchArmIndex>,
}

impl HIRMatchDecisionPlan {
    pub(crate) fn new(
        enumeration: EnumID,
        scrutinee_type: CheckedTypeTerm,
        exact: Vec<HIRMatchCaseDecision>,
        fallback: Option<HIRMatchArmIndex>,
        arm_count: usize,
    ) -> Self {
        let mut previous_ordinal = None;
        let mut selected_arms = vec![false; arm_count];
        for decision in &exact {
            assert_eq!(
                decision.case().owner(),
                enumeration,
                "a match decision can select only cases of its owning enum"
            );
            assert!(
                previous_ordinal.is_none_or(|ordinal| ordinal < decision.case().ordinal()),
                "exact match decisions retain unique case-ordinal order"
            );
            assert!(
                decision.arm().index() < arm_count,
                "a match decision can select only one of its owning HIR arms"
            );
            previous_ordinal = Some(decision.case().ordinal());
            selected_arms[decision.arm().index()] = true;
        }
        if let Some(fallback) = fallback {
            assert!(
                fallback.index() < arm_count,
                "a fallback can select only one of its owning HIR arms"
            );
            selected_arms[fallback.index()] = true;
        }
        assert!(
            selected_arms.into_iter().all(|selected| selected),
            "every arm retained in valid match HIR is selected by some value"
        );
        Self {
            enumeration,
            scrutinee_type,
            exact: exact.into_boxed_slice(),
            fallback,
        }
    }

    /// Returns the nominal enum whose complete cases are decided.
    pub fn enum_id(&self) -> EnumID {
        self.enumeration
    }

    /// Returns the exact rigid or applied enum type decided by this plan.
    ///
    /// Source case identities remain stable across applications; this term is
    /// the substitution authority needed to recover their exact payload and
    /// inhabitation contracts.
    pub fn scrutinee_type(&self) -> CheckedTypeTerm {
        self.scrutinee_type
    }

    /// Returns visible exact-case decisions in canonical case-ordinal order.
    pub fn exact_decisions(&self) -> &[HIRMatchCaseDecision] {
        &self.exact
    }

    /// Returns the arm selected for every case without a visible exact decision.
    pub fn fallback_arm(&self) -> Option<HIRMatchArmIndex> {
        self.fallback
    }

    /// Returns the selected arm for a runtime-possible case of this plan's enum.
    ///
    /// Callers that enumerate source cases must first use `scrutinee_type` to
    /// discard application-specific impossible cases.
    pub fn selected_arm(&self, case: EnumCaseID) -> Option<HIRMatchArmIndex> {
        if case.owner() != self.enumeration {
            return None;
        }
        self.exact
            .binary_search_by_key(&case.ordinal(), |decision| decision.case().ordinal())
            .ok()
            .map(|index| self.exact[index].arm())
            .or(self.fallback)
    }
}

/// One checked statement-position match arm.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRMatchStatementArm {
    index: HIRMatchArmIndex,
    span: Span,
    pattern: HIRMatchPattern,
    body: HIRBlock,
}

impl HIRMatchStatementArm {
    pub(crate) fn new(
        index: HIRMatchArmIndex,
        span: Span,
        pattern: HIRMatchPattern,
        body: HIRBlock,
    ) -> Self {
        Self {
            index,
            span,
            pattern,
            body,
        }
    }

    /// Returns this arm's match-local identity.
    pub fn index(&self) -> HIRMatchArmIndex {
        self.index
    }

    /// Returns the source extent of this complete arm.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the checked exact or general pattern.
    pub fn pattern(&self) -> &HIRMatchPattern {
        &self.pattern
    }

    /// Returns the checked statement sequence executed by this arm.
    pub fn body(&self) -> &HIRBlock {
        &self.body
    }
}

/// HIR for one exhaustive statement-position enum match.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRMatchStatement {
    span: Span,
    scrutinee: HIRExpression,
    arms: Vec<HIRMatchStatementArm>,
    decision: HIRMatchDecisionPlan,
    control_flow_summary: HIRControlFlowSummary,
}

impl HIRMatchStatement {
    pub(crate) fn new(
        span: Span,
        scrutinee: HIRExpression,
        arms: Vec<HIRMatchStatementArm>,
        decision: HIRMatchDecisionPlan,
        control_flow_summary: HIRControlFlowSummary,
    ) -> Self {
        assert_arm_index_order(&arms, HIRMatchStatementArm::index);
        assert_eq!(
            scrutinee.checked_type(),
            decision.scrutinee_type(),
            "a match decision retains the exact type of its evaluated scrutinee",
        );
        Self {
            span,
            scrutinee,
            arms,
            decision,
            control_flow_summary,
        }
    }

    /// Returns the complete source extent of this match statement.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the enum value evaluated once before arm selection.
    pub fn scrutinee(&self) -> &HIRExpression {
        &self.scrutinee
    }

    /// Returns checked arms in source presentation order.
    pub fn arms(&self) -> &[HIRMatchStatementArm] {
        &self.arms
    }

    /// Returns the complete source-order-independent selection evidence.
    pub fn decision(&self) -> &HIRMatchDecisionPlan {
        &self.decision
    }

    /// Returns the structural outcomes of scrutinee and selected-arm evaluation.
    pub fn control_flow_summary(&self) -> &HIRControlFlowSummary {
        &self.control_flow_summary
    }
}

/// One checked value-producing match arm.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRMatchExpressionArm {
    index: HIRMatchArmIndex,
    span: Span,
    pattern: HIRMatchPattern,
    expression: HIRExpression,
}

impl HIRMatchExpressionArm {
    pub(crate) fn new(
        index: HIRMatchArmIndex,
        span: Span,
        pattern: HIRMatchPattern,
        expression: HIRExpression,
    ) -> Self {
        Self {
            index,
            span,
            pattern,
            expression,
        }
    }

    /// Returns this arm's match-local identity.
    pub fn index(&self) -> HIRMatchArmIndex {
        self.index
    }

    /// Returns the source extent of this complete arm.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the checked exact or general pattern.
    pub fn pattern(&self) -> &HIRMatchPattern {
        &self.pattern
    }

    /// Returns the checked value produced by this arm.
    pub fn expression(&self) -> &HIRExpression {
        &self.expression
    }
}

/// HIR for one exhaustive value-producing enum match.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRMatchExpression {
    span: Span,
    scrutinee: HIRExpression,
    arms: Vec<HIRMatchExpressionArm>,
    decision: HIRMatchDecisionPlan,
    checked_type: CheckedTypeTerm,
}

impl HIRMatchExpression {
    pub(crate) fn new(
        span: Span,
        scrutinee: HIRExpression,
        arms: Vec<HIRMatchExpressionArm>,
        decision: HIRMatchDecisionPlan,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        assert_arm_index_order(&arms, HIRMatchExpressionArm::index);
        assert_eq!(
            scrutinee.checked_type(),
            decision.scrutinee_type(),
            "a match decision retains the exact type of its evaluated scrutinee",
        );
        assert!(
            arms.iter()
                .all(|arm| arm.expression().checked_type() == checked_type),
            "every checked match-expression arm produces the shared result type"
        );
        Self {
            span,
            scrutinee,
            arms,
            decision,
            checked_type,
        }
    }

    /// Returns the complete source extent of this match expression.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the enum value evaluated once before arm selection.
    pub fn scrutinee(&self) -> &HIRExpression {
        &self.scrutinee
    }

    /// Returns checked arms in source presentation order.
    pub fn arms(&self) -> &[HIRMatchExpressionArm] {
        &self.arms
    }

    /// Returns the complete source-order-independent selection evidence.
    pub fn decision(&self) -> &HIRMatchDecisionPlan {
        &self.decision
    }

    /// Returns the one contextual or inferred result type shared by every arm.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

fn assert_arm_index_order<Arm>(arms: &[Arm], arm_index: impl Fn(&Arm) -> HIRMatchArmIndex) {
    assert!(
        arms.iter()
            .enumerate()
            .all(|(index, arm)| arm_index(arm).index() == index),
        "HIR match arm identities retain source presentation order"
    );
}

/// Shared checked pattern and selection result before arm bodies diverge.
struct PlannedMatch {
    patterns: Vec<ResolvedMatchPattern>,
    decision: HIRMatchDecisionPlan,
}

/// Checked case/slot shape before function-local identities are allocated.
///
/// Coverage must resolve every arm before any body is checked, but local
/// ordinals follow source traversal through each arm and its body. Retaining
/// this identity-free intermediate form lets those requirements coexist:
/// planning is order-independent, while materialization occurs immediately
/// before the corresponding arm body or expression.
enum ResolvedMatchPattern {
    EnumCase {
        case: EnumCaseID,
        span: Span,
        payload: Box<[ResolvedEnumCasePayloadPattern]>,
    },
    Wildcard {
        span: Span,
    },
}

enum ResolvedEnumCasePayloadPattern {
    Binding {
        slot: EnumCasePayloadSlotID,
        span: Span,
        name: String,
        name_span: Span,
        checked_type: CheckedTypeTerm,
    },
    Wildcard {
        slot: EnumCasePayloadSlotID,
        span: Span,
    },
}

/// First source arm selected for one semantic pattern.
#[derive(Clone, Copy)]
struct MatchPatternSelection {
    arm: HIRMatchArmIndex,
    span: Span,
}

/// Resolved presentation arms before use-site coverage is accepted.
///
/// Exact selections retain the first source spelling of each case. Besides
/// giving duplicate diagnostics stable provenance, that invariant means the
/// canonical decision plan cannot accidentally grant later arms priority.
struct ResolvedMatchPatterns {
    patterns: Vec<ResolvedMatchPattern>,
    exact: HashMap<EnumCaseID, MatchPatternSelection>,
    fallback: Option<MatchPatternSelection>,
}

/// Visibility-safe proof result used before diagnostic presentation.
#[derive(Debug, Eq, PartialEq)]
enum MatchCoverage {
    Exhaustive,
    Missing {
        visible_potentially_inhabited_cases: Vec<EnumCaseID>,
        has_opaque_remainder: bool,
    },
    RedundantFallback,
}

/// Proves exhaustiveness using only facts intentionally published to a use site.
fn analyze_match_coverage(
    inventory: &EnumCaseUseSiteInventory,
    exact_cases: &HashSet<EnumCaseID>,
    has_fallback: bool,
) -> MatchCoverage {
    let visible_potentially_inhabited_cases = inventory
        .visible_potentially_inhabited_cases()
        .iter()
        .copied()
        .filter(|case| !exact_cases.contains(case))
        .collect::<Vec<_>>();
    if has_fallback {
        if visible_potentially_inhabited_cases.is_empty()
            && !inventory.has_additional_potentially_inhabited_cases()
        {
            MatchCoverage::RedundantFallback
        } else {
            MatchCoverage::Exhaustive
        }
    } else if visible_potentially_inhabited_cases.is_empty()
        && !inventory.has_additional_potentially_inhabited_cases()
    {
        MatchCoverage::Exhaustive
    } else {
        MatchCoverage::Missing {
            visible_potentially_inhabited_cases,
            has_opaque_remainder: inventory.has_additional_potentially_inhabited_cases(),
        }
    }
}

/// Seals valid resolved patterns into source-order-independent HIR evidence.
fn assemble_match_decision(
    signature: &EnumSignature,
    resolved: ResolvedMatchPatterns,
) -> PlannedMatch {
    let mut exact = resolved
        .exact
        .into_iter()
        .map(|(case, selection)| HIRMatchCaseDecision::new(case, selection.arm))
        .collect::<Vec<_>>();
    exact.sort_by_key(|decision| decision.case().ordinal());
    let decision = HIRMatchDecisionPlan::new(
        signature.enum_id(),
        signature.checked_type(),
        exact,
        resolved.fallback.map(|selection| selection.arm),
        resolved.patterns.len(),
    );
    PlannedMatch {
        patterns: resolved.patterns,
        decision,
    }
}

impl ResolvedMatchPattern {
    /// Allocates pattern locals at the exact source-traversal boundary.
    fn materialize(
        self,
        identities: &crate::local_scope::LocalBindingIdentityAllocator,
    ) -> HIRMatchPattern {
        match self {
            Self::Wildcard { span } => HIRMatchPattern::Wildcard { span },
            Self::EnumCase {
                case,
                span,
                payload,
            } => {
                let payload = payload
                    .into_vec()
                    .into_iter()
                    .map(|payload| match payload {
                        ResolvedEnumCasePayloadPattern::Wildcard { slot, span } => {
                            HIREnumCasePayloadPattern::Wildcard { slot, span }
                        }
                        ResolvedEnumCasePayloadPattern::Binding {
                            slot,
                            span,
                            name,
                            name_span,
                            checked_type,
                        } => {
                            let reserved = identities.reserve(name, name_span);
                            let binding = HIRLocalBinding::new(
                                reserved,
                                span,
                                checked_type,
                                LocalBindingMutability::Immutable,
                            );
                            HIREnumCasePayloadPattern::Binding(Box::new(
                                HIREnumCasePayloadBindingPattern::new(
                                    slot,
                                    span,
                                    checked_type,
                                    binding,
                                ),
                            ))
                        }
                    })
                    .collect::<Vec<_>>()
                    .into_boxed_slice();
                for (ordinal, subpattern) in payload.iter().enumerate() {
                    assert_eq!(
                        subpattern.slot().case(),
                        case,
                        "a checked case pattern retains only slots owned by that exact case",
                    );
                    assert_eq!(
                        subpattern.slot().ordinal(),
                        ordinal,
                        "a checked case pattern retains the declaration's positional slot order",
                    );
                }
                HIRMatchPattern::EnumCase {
                    case,
                    span,
                    payload,
                }
            }
        }
    }
}

/// One statement arm whose body is already durable child-root HIR.
pub(super) struct CheckedMatchStatementArmDraft {
    span: Span,
    pattern: HIRMatchPattern,
    body: HIRBlock,
}

/// One statement-position match retained until its surrounding root solves.
pub(super) struct CheckedMatchStatementDraft {
    owner: InferenceDraftOwner,
    span: Span,
    scrutinee: CheckedExpressionDraft,
    arms: Vec<CheckedMatchStatementArmDraft>,
    decision: HIRMatchDecisionPlan,
}

/// One deferred value arm preserving contextual meaning for its result.
pub(super) struct DeferredMatchExpressionArm {
    span: Span,
    pattern: HIRMatchPattern,
    expression: PrecheckedExpression,
}

/// One value-producing match whose arm results still need a shared destination.
pub(super) struct DeferredMatchExpression {
    span: Span,
    scrutinee: HIRExpression,
    arms: Vec<DeferredMatchExpressionArm>,
    decision: HIRMatchDecisionPlan,
}

impl DeferredMatchExpression {
    pub(super) fn span(&self) -> Span {
        self.span
    }

    pub(super) fn arms(&self) -> &[DeferredMatchExpressionArm] {
        &self.arms
    }

    pub(super) fn into_parts(
        self,
    ) -> (
        Span,
        HIRExpression,
        Vec<DeferredMatchExpressionArm>,
        HIRMatchDecisionPlan,
    ) {
        (self.span, self.scrutinee, self.arms, self.decision)
    }
}

impl DeferredMatchExpressionArm {
    pub(super) fn expression(&self) -> &PrecheckedExpression {
        &self.expression
    }

    pub(super) fn into_parts(self) -> (Span, HIRMatchPattern, PrecheckedExpression) {
        (self.span, self.pattern, self.expression)
    }
}

impl CheckedMatchStatementDraft {
    pub(super) fn zonk(
        self,
        checker: &SemanticChecker<'_>,
        solved: &SolvedInferenceRoot,
    ) -> Result<HIRMatchStatement, SolverError> {
        checker.solver.validate_draft_owner(solved, self.owner)?;
        let scrutinee = self.scrutinee.zonk(checker, solved)?;
        let arms = self
            .arms
            .into_iter()
            .enumerate()
            .map(|(index, arm)| {
                HIRMatchStatementArm::new(
                    HIRMatchArmIndex::new(index),
                    arm.span,
                    arm.pattern,
                    arm.body,
                )
            })
            .collect::<Vec<_>>();
        let alternatives = arms
            .iter()
            .map(|arm| arm.body().control_flow_summary())
            .collect::<Vec<_>>();
        let scrutinee_flow = checker.summarize_expression_control_flow(&scrutinee);
        let control_flow_summary = if alternatives.is_empty() {
            assert!(
                self.decision.exact_decisions().is_empty()
                    && self.decision.fallback_arm().is_none(),
                "an empty exhaustive match retains no selected source arm",
            );
            scrutinee_flow.then_impossible_choice()
        } else {
            scrutinee_flow.then_alternatives(alternatives)
        };

        Ok(HIRMatchStatement::new(
            self.span,
            scrutinee,
            arms,
            self.decision,
            control_flow_summary,
        ))
    }
}

impl SemanticChecker<'_> {
    /// Checks a statement match using the shared order-independent planner.
    pub(super) fn check_match_statement(
        &mut self,
        statement_root: &ActiveInferenceRoot,
        code_block_index: usize,
        statement: &MatchStatementSyntax,
        return_type: CheckedTypeTerm,
        environment: &FunctionBodyEnvironment<'_>,
        sequence: &mut crate::EffectiveStatementSequence,
    ) -> Option<CheckedMatchStatementDraft> {
        let expression_environment = environment.with_local_bindings(&sequence.local_bindings);
        let (scrutinee, signature) = self.check_match_scrutinee(
            statement_root,
            statement.scrutinee(),
            &expression_environment,
        )?;
        let planned = self.plan_enum_match(
            statement_root,
            statement.span(),
            statement.arms().iter().map(|arm| arm.pattern()),
            &signature,
            &expression_environment,
        )?;

        let mut arms = Vec::with_capacity(statement.arms().len());
        let mut every_body_is_valid = true;
        for (arm, pattern) in statement.arms().iter().zip(planned.patterns) {
            let pattern = pattern.materialize(
                environment
                    .local_binding_identities
                    .expect("a function match owns one local identity stream"),
            );
            let body = self.check_nested_statement_sequence(
                statement_root,
                crate::MatchArmStatementInput {
                    code_block_index,
                    body: arm.body(),
                    pattern: &pattern,
                },
                return_type,
                environment,
                sequence,
            );
            if let Some(body) = body {
                arms.push(CheckedMatchStatementArmDraft {
                    span: arm.span(),
                    pattern,
                    body,
                });
            } else {
                every_body_is_valid = false;
            }
        }
        let owner = self
            .solver
            .draft_owner(statement_root)
            .expect("a match-statement draft belongs to its statement root");
        every_body_is_valid.then_some(CheckedMatchStatementDraft {
            owner,
            span: statement.span(),
            scrutinee,
            arms,
            decision: planned.decision,
        })
    }

    /// Prechecks a value match while retaining every result arm contextually.
    pub(super) fn precheck_match_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MatchExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let Some((scrutinee, signature)) =
            self.check_match_scrutinee(inference_root, expression.scrutinee(), environment)
        else {
            return self.error_match_expression(expression.span());
        };
        let Some(planned) = self.plan_enum_match(
            inference_root,
            expression.span(),
            expression.arms().iter().map(|arm| arm.pattern()),
            &signature,
            environment,
        ) else {
            return self.error_match_expression(expression.span());
        };
        let mut arms = Vec::with_capacity(expression.arms().len());
        for (arm, pattern) in expression.arms().iter().zip(planned.patterns) {
            let pattern = pattern.materialize(
                environment
                    .local_binding_identities
                    .expect("a function match owns one local identity stream"),
            );
            let scope = crate::MatchPatternBindingScope {
                pattern: &pattern,
                parent: environment.match_pattern_bindings,
            };
            let arm_environment = environment.with_match_pattern_bindings(&scope);
            let arm_expression =
                self.precheck_expression(inference_root, arm.expression(), &arm_environment);
            arms.push(DeferredMatchExpressionArm {
                span: arm.span(),
                pattern,
                expression: arm_expression,
            });
        }

        PrecheckedExpression::Deferred(DeferredExpression::Match(Box::new(
            DeferredMatchExpression {
                span: expression.span(),
                scrutinee: scrutinee.into_subexpression(self, inference_root),
                arms,
                decision: planned.decision,
            },
        )))
    }

    /// Materializes one contextual match result against the same destination.
    pub(super) fn coerce_match_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: DeferredMatchExpression,
        checked_type: CheckedTypeTerm,
        visibility: crate::ProviderVisibilityContext,
    ) -> CheckedExpressionDraft {
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("a contextual match belongs to the active inference root");
        let (span, scrutinee, arms, decision) = expression.into_parts();
        let arms = arms
            .into_iter()
            .enumerate()
            .map(|(index, arm)| {
                let (span, pattern, expression) = arm.into_parts();
                let expression = self
                    .coerce_expression(inference_root, expression, checked_type, visibility)
                    .into_subexpression(self, inference_root);
                HIRMatchExpressionArm::new(HIRMatchArmIndex::new(index), span, pattern, expression)
            })
            .collect();
        CheckedExpressionDraft::durable(
            owner,
            HIRExpression::Match(Box::new(HIRMatchExpression::new(
                span,
                scrutinee,
                arms,
                decision,
                checked_type,
            ))),
        )
    }

    /// Synthesizes every arm independently and then compares canonical types.
    pub(super) fn synthesize_match_expression(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: DeferredMatchExpression,
    ) -> CheckedExpressionDraft {
        let owner = self
            .solver
            .draft_owner(inference_root)
            .expect("a synthesized match belongs to the active inference root");
        let (span, scrutinee, source_arms, decision) = expression.into_parts();
        if source_arms.is_empty() {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "cannot infer the result type of an empty match expression",
                    Label::new(span, "this match needs an expected result type"),
                ),
            );
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        }

        let mut arms = Vec::with_capacity(source_arms.len());
        let mut has_unresolved_arm = false;
        for (index, arm) in source_arms.into_iter().enumerate() {
            let (arm_span, pattern, expression) = arm.into_parts();
            let checked = self.synthesize_expression(inference_root, expression);
            let Some(checked_expression) = checked.known_expression() else {
                has_unresolved_arm = true;
                continue;
            };
            let checked_type = checked_expression.checked_type();
            let checked_expression = checked.into_subexpression(self, inference_root);
            arms.push((
                HIRMatchExpressionArm::new(
                    HIRMatchArmIndex::new(index),
                    arm_span,
                    pattern,
                    checked_expression,
                ),
                checked_type,
            ));
        }
        if has_unresolved_arm {
            return CheckedExpressionDraft::UnresolvedMatch { owner, span };
        }
        if arms
            .iter()
            .any(|(arm, _)| arm.expression().contains_error())
        {
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        }
        let mut distinct = arms.iter().map(|(_, checked_type)| *checked_type);
        let checked_type = distinct
            .next()
            .expect("a nonempty match retains one synthesized arm type");
        if distinct.any(|candidate| candidate != checked_type) {
            let mut diagnostic = Diagnostic::new(
                Severity::Error,
                "match expression arms do not produce one type",
                Label::new(
                    span,
                    "source order cannot choose one arm type for the others",
                ),
            );
            for (arm, arm_type) in &arms {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    arm.expression().span(),
                    format!(
                        "this arm produces `{}`",
                        lace_diagnostics::format_diagnostic_display(&self.types.display(*arm_type))
                    ),
                ));
            }
            self.emit_inference_diagnostic(inference_root, diagnostic);
            return CheckedExpressionDraft::durable(
                owner,
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error())),
            );
        }
        let arms = arms.into_iter().map(|(arm, _)| arm).collect();
        CheckedExpressionDraft::durable(
            owner,
            HIRExpression::Match(Box::new(HIRMatchExpression::new(
                span,
                scrutinee,
                arms,
                decision,
                checked_type,
            ))),
        )
    }

    fn check_match_scrutinee(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &lace_syntax::ExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<(CheckedExpressionDraft, EnumSignature)> {
        let expression = self.precheck_expression(inference_root, expression, environment);
        let expression_span = expression.span();
        let checked = self.synthesize_expression(inference_root, expression);
        let Some(scrutinee) = checked.known_expression() else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "match scrutinee must have an enum type",
                    Label::new(expression_span, "this expression has no concrete enum type"),
                ),
            );
            return None;
        };
        if scrutinee.contains_error() {
            return None;
        }
        let checked_type = scrutinee.checked_type();
        let Some(TypeData::Enum(data)) = self.types.data(checked_type.type_id()) else {
            let found =
                lace_diagnostics::format_diagnostic_display(&self.types.display(checked_type));
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "match scrutinee must have an enum type",
                    Label::new(
                        expression_span,
                        format!("this expression has type `{found}`"),
                    ),
                ),
            );
            return None;
        };
        let enumeration = data.enum_id();
        let signature = match self.instantiate_enum_signature(Some(inference_root), checked_type) {
            Ok(signature) => signature,
            Err(AppliedNominalInstantiationError::Capability(reason)) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "generic enum application cannot be matched here yet",
                        Label::new(expression_span, reason.to_string()),
                    ),
                );
                return None;
            }
            Err(AppliedNominalInstantiationError::Invariant(reason)) => {
                panic!("enum matching violated applied-signature invariants: {reason}")
            }
        };
        assert_eq!(
            (signature.enum_id(), signature.checked_type()),
            (enumeration, checked_type),
            "match planning retains the exact enum application synthesized for its scrutinee",
        );
        Some((checked, signature))
    }

    fn plan_enum_match<'pattern>(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        match_span: Span,
        source_patterns: impl IntoIterator<Item = &'pattern MatchArmPatternSyntax>,
        signature: &EnumSignature,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<PlannedMatch> {
        let source_patterns = source_patterns.into_iter().collect::<Vec<_>>();
        let enumeration = signature.enum_id();

        // One application-aware fixed-point analysis classifies the complete
        // private source inventory under the exact scrutinee substitution.
        // Reusing this opaque set for exact-arm diagnostics and the later
        // visibility projection prevents repeated traversal while keeping
        // hidden identities inside the planner.
        let potentially_inhabited_cases = {
            let inhabitation = crate::inhabitation::InhabitationAnalysis::with_applications(
                &self.types,
                &self.declarations,
                &self.enums,
                &self.structs,
                &self.protocols,
                &self.semantic_database,
                &self.compile_time_terms,
            );
            self.enums
                .definition(enumeration)
                .expect("a match scrutinee retains one local enum")
                .cases()
                .iter()
                .filter_map(|case| {
                    inhabitation
                        .enum_case_may_be_inhabited(signature.checked_type(), case.id())
                        .then_some(case.id())
                })
                .collect::<HashSet<_>>()
        };
        let resolved = self.resolve_match_patterns(
            inference_root,
            &source_patterns,
            signature,
            &potentially_inhabited_cases,
            environment,
        )?;

        // Coverage sees precisely the projection available at this use site.
        // In particular, neither planning nor diagnostics may recover hidden
        // case identities from the enum's complete compiler-private inventory.
        let inventory = {
            let visibility = IndexedDeclarationAvailability::new(&self.declarations);
            self.enums
                .potentially_inhabited_case_use_site_inventory(enumeration, &visibility, |case| {
                    potentially_inhabited_cases.contains(&case)
                })
                .expect("a match scrutinee retains one visible local enum")
        };
        if !self.require_visibility_safe_match_coverage(
            inference_root,
            match_span,
            enumeration,
            &inventory,
            &resolved,
        ) {
            return None;
        }

        Some(assemble_match_decision(signature, resolved))
    }

    /// Resolves presentation patterns and rejects semantic duplicates.
    ///
    /// Exact patterns are owner-qualified identities, while wildcard and
    /// `default` spellings share one general-pattern identity. The maps retain
    /// first occurrences so every later duplicate points to the same original
    /// source arm regardless of how many repetitions follow.
    fn resolve_match_patterns(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        source_patterns: &[&MatchArmPatternSyntax],
        signature: &EnumSignature,
        potentially_inhabited_cases: &HashSet<EnumCaseID>,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<ResolvedMatchPatterns> {
        let enumeration = signature.enum_id();
        let mut patterns = Vec::with_capacity(source_patterns.len());
        let mut exact = HashMap::<EnumCaseID, MatchPatternSelection>::new();
        let mut fallback = None::<MatchPatternSelection>;
        let mut valid = true;

        for (index, pattern) in source_patterns.iter().enumerate() {
            let arm = HIRMatchArmIndex::new(index);
            match pattern {
                MatchArmPatternSyntax::Wildcard(token) | MatchArmPatternSyntax::Default(token) => {
                    if let Some(first) = fallback {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "duplicate wildcard match pattern",
                                Label::new(
                                    pattern.span(),
                                    "this pattern is equivalent to the earlier general pattern",
                                ),
                            )
                            .with_secondary_label(Label::new(
                                first.span,
                                "first equivalent pattern written here",
                            )),
                        );
                        valid = false;
                    } else {
                        fallback = Some(MatchPatternSelection {
                            arm,
                            span: pattern.span(),
                        });
                    }
                    patterns.push(ResolvedMatchPattern::Wildcard { span: token.span() });
                }
                MatchArmPatternSyntax::EnumCase(case_pattern) => {
                    let Some(case) = self.resolve_match_enum_case(
                        inference_root,
                        case_pattern,
                        enumeration,
                        environment,
                    ) else {
                        valid = false;
                        continue;
                    };
                    if !potentially_inhabited_cases.contains(&case) {
                        let owner = self
                            .enums
                            .definition(case.owner())
                            .expect("a resolved pattern case retains its owner");
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                "unreachable match arm",
                                Label::new(
                                    case_pattern.span(),
                                    format!(
                                        "case `{}.{}` has an uninhabited payload",
                                        owner.name(),
                                        case_pattern.case_name().text(),
                                    ),
                                ),
                            ),
                        );
                        valid = false;
                        continue;
                    }
                    let Some(payload) = self.resolve_match_payload_pattern(
                        inference_root,
                        case_pattern,
                        case,
                        signature,
                    ) else {
                        valid = false;
                        continue;
                    };
                    let spelling = case_pattern.qualification().map_or_else(
                        || format!(".{}", case_pattern.case_name().text()),
                        |owner| {
                            format!(
                                "{}.{}",
                                owner.name().text(),
                                case_pattern.case_name().text()
                            )
                        },
                    );
                    match exact.entry(case) {
                        Entry::Vacant(entry) => {
                            entry.insert(MatchPatternSelection {
                                arm,
                                span: case_pattern.span(),
                            });
                        }
                        Entry::Occupied(first) => {
                            self.emit_inference_diagnostic(
                                inference_root,
                                Diagnostic::new(
                                    Severity::Error,
                                    format!("duplicate match pattern `{spelling}`"),
                                    Label::new(
                                        case_pattern.span(),
                                        "this pattern selects the same enum case",
                                    ),
                                )
                                .with_secondary_label(Label::new(
                                    first.get().span,
                                    "first equivalent pattern written here",
                                )),
                            );
                            valid = false;
                        }
                    }
                    patterns.push(ResolvedMatchPattern::EnumCase {
                        case,
                        span: case_pattern.span(),
                        payload,
                    });
                }
            }
        }
        if !valid {
            return None;
        }

        Some(ResolvedMatchPatterns {
            patterns,
            exact,
            fallback,
        })
    }

    /// Checks one positional payload pattern against the case's exact slots.
    ///
    /// Arity is settled before any local identity is reserved. A successful
    /// traversal then joins each source position to the declaration-owned slot
    /// at that ordinal. The identity-free result is materialized immediately
    /// before its arm body, preserving function traversal order without making
    /// names visible while sibling patterns are planned.
    fn resolve_match_payload_pattern(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        pattern: &lace_syntax::EnumCasePatternSyntax,
        case: EnumCaseID,
        signature: &EnumSignature,
    ) -> Option<Box<[ResolvedEnumCasePayloadPattern]>> {
        let slots = signature
            .payload_for_case(case)
            .expect("a resolved case belongs to its checked enum signature");
        let source = pattern
            .payload()
            .map_or(&[][..], |payload| payload.subpatterns());
        if source.len() != slots.len() {
            let case_name = self
                .enums
                .case(case)
                .expect("a resolved pattern case belongs to its enum")
                .name();
            let provided = source.len();
            let expected = slots.len();
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "enum case pattern `.{case_name}` expects {expected} payload positions, but {provided} were provided"
                    ),
                    Label::new(pattern.span(), "this pattern has the wrong payload arity"),
                )
                .with_secondary_label(Label::new(
                    self.enums
                        .case(case)
                        .expect("a resolved pattern case belongs to its enum")
                        .name_span(),
                    "case declared here",
                )),
            );
            return None;
        }

        let mut first_names = HashMap::<String, Span>::new();
        let mut checked = Vec::with_capacity(slots.len());
        let mut valid = true;
        for (source, slot) in source.iter().zip(slots) {
            match source {
                EnumCasePayloadSubpatternSyntax::Wildcard(wildcard) => {
                    checked.push(ResolvedEnumCasePayloadPattern::Wildcard {
                        slot: slot.id(),
                        span: wildcard.span(),
                    });
                }
                EnumCasePayloadSubpatternSyntax::Binding(binding) => {
                    let name = binding.name().text().to_owned();
                    if let Some(first_span) = first_names.get(&name) {
                        self.emit_inference_diagnostic(
                            inference_root,
                            Diagnostic::new(
                                Severity::Error,
                                format!("duplicate match-pattern binding `{name}`"),
                                Label::new(
                                    binding.name().span(),
                                    "this name is already bound by the same case pattern",
                                ),
                            )
                            .with_secondary_label(Label::new(*first_span, "first bound here")),
                        );
                        valid = false;
                    } else {
                        first_names.insert(name.clone(), binding.name().span());
                    }
                    checked.push(ResolvedEnumCasePayloadPattern::Binding {
                        slot: slot.id(),
                        span: binding.span(),
                        name,
                        name_span: binding.name().span(),
                        checked_type: slot.checked_type(),
                    });
                }
            }
        }

        valid.then(|| checked.into_boxed_slice())
    }

    /// Accepts coverage or emits a diagnostic using only use-site-visible cases.
    ///
    /// Missing-case labels may mention identities published by `inventory`.
    /// An opaque remainder contributes only a prose requirement for a general
    /// arm, so hidden names, counts, identities, and declaration spans cannot
    /// leak through semantic diagnostics.
    fn require_visibility_safe_match_coverage(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        match_span: Span,
        enumeration: EnumID,
        inventory: &EnumCaseUseSiteInventory,
        resolved: &ResolvedMatchPatterns,
    ) -> bool {
        let exact_cases = resolved.exact.keys().copied().collect::<HashSet<_>>();
        match analyze_match_coverage(inventory, &exact_cases, resolved.fallback.is_some()) {
            MatchCoverage::Exhaustive => {}
            MatchCoverage::Missing {
                visible_potentially_inhabited_cases,
                has_opaque_remainder,
            } => {
                let owner_name = self
                    .enums
                    .definition(enumeration)
                    .expect("a match scrutinee retains one local enum")
                    .name();
                let mut diagnostic = Diagnostic::new(
                    Severity::Error,
                    "non-exhaustive match",
                    Label::new(
                        match_span,
                        format!(
                            "this match does not select an arm for every inhabited `{owner_name}` case"
                        ),
                    ),
                );
                for case in visible_potentially_inhabited_cases {
                    let case = self
                        .enums
                        .case(case)
                        .expect("a visible inventory case belongs to its enum");
                    diagnostic = diagnostic
                        .with_secondary_label(Label::new(case.name_span(), "case declared here"));
                }
                if has_opaque_remainder {
                    diagnostic = diagnostic.with_note(
                        "additional potentially inhabited cases are not visible here; add a general arm",
                    );
                }
                self.emit_inference_diagnostic(inference_root, diagnostic);
                return false;
            }
            MatchCoverage::RedundantFallback => {
                let fallback = resolved
                    .fallback
                    .expect("redundant-fallback analysis requires a general arm");
                let owner_name = self
                    .enums
                    .definition(enumeration)
                    .expect("a match scrutinee retains one local enum")
                    .name();
                let mut diagnostic = Diagnostic::new(
                    Severity::Error,
                    "unreachable match arm",
                    Label::new(
                        fallback.span,
                        format!("no inhabited `{owner_name}` value selects this arm"),
                    ),
                );
                let mut exact_patterns = resolved
                    .exact
                    .iter()
                    .map(|(case, selection)| (case.ordinal(), selection.span))
                    .collect::<Vec<_>>();
                exact_patterns.sort_by_key(|(ordinal, _)| *ordinal);
                for (_, pattern_span) in exact_patterns {
                    diagnostic = diagnostic.with_secondary_label(Label::new(
                        pattern_span,
                        "a more-specific arm selects this case",
                    ));
                }
                self.emit_inference_diagnostic(inference_root, diagnostic);
                return false;
            }
        }

        true
    }

    /// Resolves one exact pattern through qualification, visibility, and owner checks.
    fn resolve_match_enum_case(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        pattern: &lace_syntax::EnumCasePatternSyntax,
        scrutinee_enum: EnumID,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<EnumCaseID> {
        let selected_enum = self.resolve_match_case_qualification(
            inference_root,
            pattern,
            scrutinee_enum,
            environment,
        )?;
        let case = self.resolve_visible_match_case(inference_root, pattern, selected_enum)?;
        if !self.require_match_case_owner(inference_root, pattern, selected_enum, scrutinee_enum) {
            return None;
        }
        Some(case)
    }

    /// Resolves an explicit enum qualifier or inherits the scrutinee enum.
    ///
    /// Qualification uses ordinary lexical declaration lookup, including local
    /// shadowing, before any case name is inspected.
    fn resolve_match_case_qualification(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        pattern: &lace_syntax::EnumCasePatternSyntax,
        scrutinee_enum: EnumID,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<EnumID> {
        let selected_enum = if let Some(qualification) = pattern.qualification() {
            if environment
                .resolve_active_local(qualification.name().text(), qualification.span())
                .is_some()
            {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "match case qualification must name an enum",
                        Label::new(qualification.span(), "this name denotes a local value"),
                    ),
                );
                return None;
            }
            let NameLookup::Unique(candidate) = self
                .declarations
                .lookup(environment.body_scope, qualification.name().text())
            else {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "unknown enum `{}` in match pattern",
                            qualification.name().text()
                        ),
                        Label::new(qualification.span(), "no visible enum has this name"),
                    ),
                );
                return None;
            };
            let Some(content) = self.declarations.content(candidate.declaration().content()) else {
                unreachable!("a lookup candidate retains declaration content")
            };
            let DeclContentKind::Enum(enumeration) = content.kind() else {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "match case qualification must name an enum",
                        Label::new(qualification.span(), "this declaration is not an enum"),
                    ),
                );
                return None;
            };
            enumeration.enum_id()
        } else {
            scrutinee_enum
        };
        Some(selected_enum)
    }

    /// Resolves a case solely through the selected enum's visible projection.
    fn resolve_visible_match_case(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        pattern: &lace_syntax::EnumCasePatternSyntax,
        selected_enum: EnumID,
    ) -> Option<EnumCaseID> {
        let case = {
            let visibility = IndexedDeclarationAvailability::new(&self.declarations);
            self.enums
                .visible_case_named(selected_enum, pattern.case_name().text(), &visibility)
                .expect("a resolved match enum belongs to this checker")
                .map(|case| case.id())
        };
        let Some(case) = case else {
            let enum_name = self
                .enums
                .definition(selected_enum)
                .expect("a resolved match enum has one complete definition")
                .name();
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "enum `{enum_name}` has no visible case named `{}`",
                        pattern.case_name().text()
                    ),
                    Label::new(
                        pattern.case_name().span(),
                        "no visible enum case has this name",
                    ),
                ),
            );
            return None;
        };
        Some(case)
    }

    /// Requires the resolved case owner to equal the scrutinee's nominal enum.
    ///
    /// This check intentionally follows visible-case resolution: a qualified
    /// hidden case must diagnose as unavailable rather than reveal that a
    /// spelling denotes a case of some other enum.
    fn require_match_case_owner(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        pattern: &lace_syntax::EnumCasePatternSyntax,
        selected_enum: EnumID,
        scrutinee_enum: EnumID,
    ) -> bool {
        if selected_enum != scrutinee_enum {
            let selected_name = self
                .enums
                .definition(selected_enum)
                .expect("a resolved match enum has one complete definition")
                .name();
            let scrutinee_name = self
                .enums
                .definition(scrutinee_enum)
                .expect("a match scrutinee retains one complete enum")
                .name();
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "case `{}.{}` cannot match `{scrutinee_name}`",
                        selected_name,
                        pattern.case_name().text()
                    ),
                    Label::new(
                        pattern.span(),
                        format!("this case belongs to `{selected_name}`"),
                    ),
                )
                .with_note(format!("the scrutinee has type `{scrutinee_name}`")),
            );
            return false;
        }
        true
    }

    fn error_match_expression(&self, span: Span) -> PrecheckedExpression {
        PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
            span,
            self.types.error(),
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SemanticProgramID;

    #[test]
    fn hidden_remainders_require_and_are_sealed_behind_one_fallback() {
        let program = SemanticProgramID::fresh();
        let scrutinee_type = crate::TypeStore::new(program).error();
        let enumeration = EnumID::new(program, 0);
        let visible = EnumCaseID::new(enumeration, 0);
        let compiler_private_hidden_case = EnumCaseID::new(enumeration, 1);
        let inventory = EnumCaseUseSiteInventory::for_test(enumeration, vec![visible], true);
        let exact_cases = HashSet::from([visible]);

        assert_eq!(
            analyze_match_coverage(&inventory, &exact_cases, false),
            MatchCoverage::Missing {
                visible_potentially_inhabited_cases: Vec::new(),
                has_opaque_remainder: true,
            }
        );
        assert_eq!(
            analyze_match_coverage(&inventory, &exact_cases, true),
            MatchCoverage::Exhaustive
        );

        let exact_arm = HIRMatchArmIndex::new(0);
        let otherwise_arm = HIRMatchArmIndex::new(1);
        let plan = HIRMatchDecisionPlan::new(
            enumeration,
            scrutinee_type,
            vec![HIRMatchCaseDecision::new(visible, exact_arm)],
            Some(otherwise_arm),
            2,
        );
        assert_eq!(plan.scrutinee_type(), scrutinee_type);
        assert_eq!(
            plan.exact_decisions()
                .iter()
                .map(HIRMatchCaseDecision::case)
                .collect::<Vec<_>>(),
            [visible]
        );
        assert_eq!(
            plan.selected_arm(compiler_private_hidden_case),
            Some(otherwise_arm)
        );
        assert_eq!(plan.fallback_arm(), Some(otherwise_arm));
    }
}
