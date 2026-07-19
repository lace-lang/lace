//! Transactional selection of a direct call from a same-named declaration set.
//!
//! An overloaded call has two kinds of state that must not be confused. Its
//! source meaning—callee spelling, candidates, and prechecked arguments—is
//! durable enough to defer. Candidate inference state is conditional: every
//! declaration receives an isolated child world, and only a selected child's
//! delta may reach the enclosing statement root.
//!
//! The current selector uses arity and argument applicability. A candidate retains
//! diagnostic-free coercion plans rather than checked HIR. Once comparison finds
//! exactly one viable non-generic function, its transaction commits and those
//! plans materialize the call's arguments. Rejections remain structured data
//! used by one call-site diagnostic; they are never emitted as speculative
//! standalone errors.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;

use super::{
    elaboration::{CoercionPreparation, PrecheckedExpression, PreparedCoercion},
    solver::{
        ActiveInferenceRoot, CandidateInferenceClosure, CandidateInferenceTransaction,
        CandidateInferenceWorld,
    },
    CallableSignature, DeclContent, DeclContentKind, DeclRef, HIRCallExpression,
    HIRErrorExpression, HIRExpression, LookupCandidate, SemanticChecker,
};

/// A same-named declaration set preserved until contextual checking selects it.
pub(super) struct DeferredOverloadSet {
    name: String,
    span: Span,
    candidates: Box<[LookupCandidate]>,
}

impl DeferredOverloadSet {
    pub(super) fn new(
        name: impl Into<String>,
        span: Span,
        candidates: impl Into<Box<[LookupCandidate]>>,
    ) -> Self {
        Self {
            name: name.into(),
            span,
            candidates: candidates.into(),
        }
    }

    pub(super) fn name(&self) -> &str {
        &self.name
    }

    pub(super) fn span(&self) -> Span {
        self.span
    }

    fn candidates(&self) -> &[LookupCandidate] {
        &self.candidates
    }
}

/// An overloaded call whose arguments have completed context-independent work.
pub(super) struct DeferredCall {
    span: Span,
    callee: DeferredOverloadSet,
    arguments: Box<[PrecheckedExpression]>,
}

impl DeferredCall {
    pub(super) fn new(
        span: Span,
        callee: DeferredOverloadSet,
        arguments: impl Into<Box<[PrecheckedExpression]>>,
    ) -> Self {
        Self {
            span,
            callee,
            arguments: arguments.into(),
        }
    }

    pub(super) fn span(&self) -> Span {
        self.span
    }

    pub(super) fn arguments(&self) -> &[PrecheckedExpression] {
        &self.arguments
    }
}

/// Immutable declaration knowledge demanded before speculative work begins.
enum CandidateShape {
    Ordinary {
        declaration: DeclRef,
        signature: CallableSignature,
    },
    Generic {
        declaration: DeclRef,
    },
    NonCallable {
        declaration: DeclRef,
    },
    Poisoned {
        declaration: DeclRef,
    },
}

impl CandidateShape {
    fn declaration(&self) -> DeclRef {
        match self {
            Self::Ordinary { declaration, .. }
            | Self::Generic { declaration }
            | Self::NonCallable { declaration }
            | Self::Poisoned { declaration } => *declaration,
        }
    }
}

enum CandidateDisposition {
    Viable(Box<PreparedCandidate>),
    Refuted(CandidateRejection),
    Indeterminate { generic: bool },
    Poisoned,
}

struct PreparedCandidate {
    declaration: DeclRef,
    signature: CallableSignature,
    argument_plans: Box<[PreparedCoercion]>,
    transaction: Box<CandidateInferenceTransaction>,
}

struct CandidateRejection {
    declaration: DeclRef,
    reason: CandidateRejectionReason,
}

enum CandidateRejectionReason {
    WrongArity {
        expected: usize,
        provided: usize,
    },
    Argument {
        ordinal: usize,
        expected: super::CheckedTypeTerm,
        source: String,
    },
    ContradictoryRequirements,
    NonCallable,
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Forces one deferred call using argument evidence alone.
    ///
    /// Expected-result evidence deliberately does not enter this operation in
    /// the current ground-only selector. Coercing the resulting checked call
    /// handles its surrounding context only after argument evidence selects a
    /// declaration.
    pub(super) fn resolve_deferred_call(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        call: DeferredCall,
    ) -> HIRExpression {
        let DeferredCall {
            span,
            callee,
            arguments,
        } = call;

        // Semantic queries are declaration-owned, not candidate-owned. Demand
        // all immutable shapes before forking so every candidate transaction is
        // based on the exact same root revision.
        let shapes = callee
            .candidates()
            .iter()
            .map(|candidate| self.overload_candidate_shape(inference_root, *candidate))
            .collect::<Vec<_>>();
        let dispositions = shapes
            .into_iter()
            .map(|shape| self.prepare_overload_candidate(inference_root, shape, &arguments))
            .collect::<Vec<_>>();

        let mut viable = Vec::new();
        let mut rejected = Vec::new();
        let mut has_indeterminate = false;
        let mut has_indeterminate_generic = false;
        let mut poisoned = false;
        for disposition in dispositions {
            match disposition {
                CandidateDisposition::Viable(candidate) => viable.push(candidate),
                CandidateDisposition::Refuted(rejection) => rejected.push(rejection),
                CandidateDisposition::Indeterminate { generic } => {
                    has_indeterminate = true;
                    has_indeterminate_generic |= generic;
                }
                CandidateDisposition::Poisoned => poisoned = true,
            }
        }

        if poisoned {
            self.recover_deferred_argument_questions(inference_root, &arguments);
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }
        if has_indeterminate {
            self.diagnose_indeterminate_overload(
                inference_root,
                &callee,
                has_indeterminate_generic,
            );
            self.recover_deferred_argument_questions(inference_root, &arguments);
            return HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()));
        }

        match viable.len() {
            1 => {
                let selected = viable
                    .pop()
                    .expect("one viable candidate remains after cardinality checking");
                self.materialize_selected_candidate(
                    inference_root,
                    span,
                    callee,
                    arguments,
                    *selected,
                )
            }
            0 => {
                self.diagnose_no_applicable_overload(inference_root, span, &callee, &rejected);
                self.recover_deferred_argument_questions(inference_root, &arguments);
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()))
            }
            _ => {
                self.diagnose_ambiguous_overload(inference_root, span, &callee, &viable);
                self.recover_deferred_argument_questions(inference_root, &arguments);
                HIRExpression::Error(HIRErrorExpression::new(span, self.types.error()))
            }
        }
    }

    fn overload_candidate_shape(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        candidate: LookupCandidate,
    ) -> CandidateShape {
        let declaration = candidate.declaration();
        let content = self
            .declarations
            .content(declaration.content())
            .expect("lookup candidates resolve in the declaration index");
        match content.kind() {
            DeclContentKind::Function(_) => {
                let signature = self.query_callable_signature(Some(inference_root), declaration);
                if signature.contains_error() {
                    CandidateShape::Poisoned { declaration }
                } else {
                    CandidateShape::Ordinary {
                        declaration,
                        signature,
                    }
                }
            }
            DeclContentKind::Generic(_) => CandidateShape::Generic { declaration },
            DeclContentKind::Alias(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::BuiltinType(_) => CandidateShape::NonCallable { declaration },
        }
    }

    fn prepare_overload_candidate(
        &self,
        inference_root: &ActiveInferenceRoot,
        shape: CandidateShape,
        arguments: &[PrecheckedExpression],
    ) -> CandidateDisposition {
        let declaration = shape.declaration();
        // Every declaration receives a world, including candidates that the
        // selector can classify structurally. This makes rejection uniformly
        // inert and subjects structural and argument-based classifications to
        // the same candidate-local scope lifecycle.
        let candidate = self
            .solver
            .fork_candidate_world(&self.types, inference_root)
            .expect("an overload candidate forks from its active statement root");
        let signature = match shape {
            CandidateShape::Ordinary { signature, .. } => signature,
            CandidateShape::Generic { .. } => {
                self.close_unselected_candidate(candidate);
                return CandidateDisposition::Indeterminate { generic: true };
            }
            CandidateShape::NonCallable { .. } => {
                self.close_unselected_candidate(candidate);
                return CandidateDisposition::Refuted(CandidateRejection {
                    declaration,
                    reason: CandidateRejectionReason::NonCallable,
                });
            }
            CandidateShape::Poisoned { .. } => {
                self.close_unselected_candidate(candidate);
                return CandidateDisposition::Poisoned;
            }
        };
        if arguments.len() != signature.parameter_types().len() {
            self.close_unselected_candidate(candidate);
            return CandidateDisposition::Refuted(CandidateRejection {
                declaration,
                reason: CandidateRejectionReason::WrongArity {
                    expected: signature.parameter_types().len(),
                    provided: arguments.len(),
                },
            });
        }
        let mut plans = Vec::with_capacity(arguments.len());
        for (ordinal, (argument, parameter_type)) in arguments
            .iter()
            .zip(signature.parameter_types().iter().copied())
            .enumerate()
        {
            let preparation = self
                .prepare_candidate_coercion(&candidate, argument, parameter_type)
                .expect("candidate endpoints belong to this semantic program");
            match preparation {
                CoercionPreparation::Ready(plan) => plans.push(plan),
                CoercionPreparation::Refuted => {
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Refuted(CandidateRejection {
                        declaration,
                        reason: CandidateRejectionReason::Argument {
                            ordinal,
                            expected: parameter_type,
                            source: self.overload_argument_description(argument),
                        },
                    });
                }
                CoercionPreparation::Indeterminate => {
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Indeterminate { generic: false };
                }
                CoercionPreparation::Poisoned => {
                    self.close_unselected_candidate(candidate);
                    return CandidateDisposition::Poisoned;
                }
            }
        }

        match candidate
            .finish(&self.types)
            .expect("candidate closure preserves solver structure")
        {
            CandidateInferenceClosure::Viable(transaction) => {
                CandidateDisposition::Viable(Box::new(PreparedCandidate {
                    declaration,
                    signature,
                    argument_plans: plans.into_boxed_slice(),
                    transaction,
                }))
            }
            CandidateInferenceClosure::Refuted => {
                CandidateDisposition::Refuted(CandidateRejection {
                    declaration,
                    reason: CandidateRejectionReason::ContradictoryRequirements,
                })
            }
            CandidateInferenceClosure::Indeterminate => {
                CandidateDisposition::Indeterminate { generic: false }
            }
            CandidateInferenceClosure::Poisoned => CandidateDisposition::Poisoned,
        }
    }

    /// Closes a candidate scope whose policy outcome is already known.
    ///
    /// The resulting transaction or solver classification is deliberately
    /// discarded: structural arity, unsupported surface, or argument evidence
    /// has already made this candidate non-selectable. Closing still exercises
    /// the same scope-lifecycle checks as a viable candidate, while leaving the
    /// parent root untouched.
    fn close_unselected_candidate(&self, candidate: CandidateInferenceWorld) {
        let _ = candidate
            .finish(&self.types)
            .expect("an unselected candidate scope closes without parent mutation");
    }

    fn materialize_selected_candidate(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: DeferredOverloadSet,
        arguments: Box<[PrecheckedExpression]>,
        mut selected: PreparedCandidate,
    ) -> HIRExpression {
        self.solver
            .commit_candidate_world(&self.types, inference_root, &mut selected.transaction)
            .expect("the selected candidate still targets the unchanged statement root");
        let arguments = arguments
            .into_vec()
            .into_iter()
            .zip(selected.argument_plans.into_vec())
            .map(|(argument, plan)| {
                let draft = self.apply_prepared_coercion(inference_root, argument, plan);
                draft.into_subexpression(self, inference_root)
            })
            .collect();

        HIRExpression::Call(HIRCallExpression {
            span,
            callee_name: callee.name,
            callee_span: callee.span,
            callee: selected.declaration,
            arguments,
            checked_type: selected.signature.return_type(),
        })
    }

    fn overload_argument_description(&self, argument: &PrecheckedExpression) -> String {
        match argument {
            PrecheckedExpression::Checked(expression) => {
                format_diagnostic_display(&self.types.display(expression.checked_type()))
            }
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Integer {
                ..
            }) => "integer literal".to_owned(),
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::String {
                ..
            }) => "string literal".to_owned(),
            PrecheckedExpression::Deferred(
                super::elaboration::DeferredExpression::EmptyArray { .. },
            ) => "empty array literal".to_owned(),
            PrecheckedExpression::Deferred(
                super::elaboration::DeferredExpression::OverloadSet(overloads),
            ) => format!("overload set `{}`", overloads.name()),
            PrecheckedExpression::Deferred(super::elaboration::DeferredExpression::Call(_)) => {
                "deferred call".to_owned()
            }
        }
    }

    fn diagnose_no_applicable_overload(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: &DeferredOverloadSet,
        rejected: &[CandidateRejection],
    ) {
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!("no overload of `{}` accepts these arguments", callee.name()),
            Label::new(span, "call has no applicable declaration"),
        );
        for rejection in rejected {
            if let Some(label_span) = self.declaration_name_span(rejection.declaration) {
                diagnostic = diagnostic.with_secondary_label(Label::new(
                    label_span,
                    self.candidate_rejection_message(&rejection.reason),
                ));
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn diagnose_ambiguous_overload(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        span: Span,
        callee: &DeferredOverloadSet,
        viable: &[Box<PreparedCandidate>],
    ) {
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!("call to `{}` is ambiguous", callee.name()),
            Label::new(span, "more than one declaration accepts these arguments"),
        );
        for candidate in viable {
            if let Some(label_span) = self.declaration_name_span(candidate.declaration) {
                diagnostic = diagnostic
                    .with_secondary_label(Label::new(label_span, "viable candidate declared here"));
            }
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    fn diagnose_indeterminate_overload(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        callee: &DeferredOverloadSet,
        generic: bool,
    ) {
        let (message, label) = if generic {
            (
                format!(
                    "overload resolution for `{}` requires generic inference",
                    callee.name()
                ),
                "a generic candidate remains indeterminate",
            )
        } else {
            (
                format!(
                    "overload resolution for `{}` needs more argument information",
                    callee.name()
                ),
                "at least one candidate remains indeterminate",
            )
        };
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(Severity::Error, message, Label::new(callee.span(), label)),
        );
    }

    fn declaration_name_span(&self, declaration: DeclRef) -> Option<Span> {
        self.declarations
            .content(declaration.content())
            .map(DeclContent::binding)
            .and_then(|binding| self.declarations.binding(binding))
            .and_then(|binding| binding.name_span())
    }

    fn candidate_rejection_message(&self, reason: &CandidateRejectionReason) -> String {
        match reason {
            CandidateRejectionReason::WrongArity { expected, provided } => {
                format!("candidate expects {expected} arguments, but {provided} were provided")
            }
            CandidateRejectionReason::Argument {
                ordinal,
                expected,
                source,
            } => format!(
                "argument {} `{source}` is not convertible to `{}`",
                ordinal + 1,
                format_diagnostic_display(&self.types.display(*expected))
            ),
            CandidateRejectionReason::ContradictoryRequirements => {
                "candidate requirements are contradictory".to_owned()
            }
            CandidateRejectionReason::NonCallable => {
                "candidate is not a directly callable function".to_owned()
            }
        }
    }
}
