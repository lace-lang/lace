//! Source-evidenced argument matching independent of expression elaboration.
//!
//! A call first contributes an ordered sequence of written argument records.
//! Candidate-independent validation rejects duplicate written labels exactly
//! once. The selected invocation target then contributes canonical parameter
//! descriptors together with provision facts that do not participate in its
//! identity: whether a parameter may be omitted or has already been supplied
//! by call notation.
//! Matching combines those two inputs without inspecting expression types,
//! conversions, inference state, or declaration source names.
//!
//! The result maps each written argument to a canonical parameter ordinal.
//! This mapping is intentionally explicit even while every implemented direct
//! call has required parameters in source order. Default arguments can make
//! ordinals non-contiguous, and receiver notation can satisfy one parameter
//! without a written argument. Neither extension therefore needs to redefine
//! the selected HIR call as a labeled or source-ordered representation.
//!

use std::collections::HashMap;

use lace_source::Span;

/// Owned source evidence attached to one written external label.
///
/// Deferred calls outlive their borrowed syntax traversal, so the spelling is
/// copied exactly once at the call boundary while its token span remains the
/// authoritative diagnostic anchor.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct WrittenExternalLabel {
    spelling: String,
    span: Span,
}

impl WrittenExternalLabel {
    /// Captures the spelling and token span without interpreting the word.
    ///
    pub(super) fn new(spelling: impl Into<String>, span: Span) -> Self {
        Self {
            spelling: spelling.into(),
            span,
        }
    }

    /// Returns the exact identifier-shaped spelling.
    ///
    pub(super) fn spelling(&self) -> &str {
        &self.spelling
    }

    /// Returns the span of the label token, excluding its colon.
    ///
    pub(super) const fn span(&self) -> Span {
        self.span
    }
}

/// Candidate-independent source evidence for one written call argument.
///
/// The whole span remains available for a missing-label diagnostic, where no
/// label token exists. Present labels retain their narrower token spans.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct WrittenArgument {
    span: Span,
    external_label: Option<WrittenExternalLabel>,
}

impl WrittenArgument {
    /// Captures one argument before any candidate supplies a parameter type.
    ///
    pub(super) const fn new(span: Span, external_label: Option<WrittenExternalLabel>) -> Self {
        Self {
            span,
            external_label,
        }
    }

    /// Returns the complete argument span.
    ///
    pub(super) const fn span(&self) -> Span {
        self.span
    }

    /// Returns the written label evidence, when present.
    ///
    pub(super) fn external_label(&self) -> Option<&WrittenExternalLabel> {
        self.external_label.as_ref()
    }
}

/// A repeated written label rejected independently of any callable candidate.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct DuplicateWrittenLabel {
    spelling: String,
    first_span: Span,
    repeated_span: Span,
}

impl DuplicateWrittenLabel {
    /// Returns the repeated spelling.
    ///
    pub(super) fn spelling(&self) -> &str {
        &self.spelling
    }

    /// Returns the first occurrence's exact token span.
    ///
    pub(super) const fn first_span(&self) -> Span {
        self.first_span
    }

    /// Returns the repeated occurrence's exact token span.
    ///
    pub(super) const fn repeated_span(&self) -> Span {
        self.repeated_span
    }
}

/// One source argument list after call-boundary label validation.
///
/// Construction is the only duplicate-label scan. Candidate matching borrows
/// this value, so overload integration can evaluate any number of signatures
/// without re-emitting a call-wide diagnostic.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ValidatedWrittenArguments {
    arguments: Box<[WrittenArgument]>,
}

impl ValidatedWrittenArguments {
    /// Validates source-order arguments and preserves their complete evidence.
    ///
    pub(super) fn try_new(
        arguments: impl Into<Box<[WrittenArgument]>>,
    ) -> Result<Self, DuplicateWrittenLabel> {
        let arguments = arguments.into();
        let mut first_label_spans = HashMap::new();
        for argument in &arguments {
            let Some(label) = argument.external_label() else {
                continue;
            };
            if let Some(first_span) = first_label_spans.get(label.spelling()) {
                return Err(DuplicateWrittenLabel {
                    spelling: label.spelling().to_owned(),
                    first_span: *first_span,
                    repeated_span: label.span(),
                });
            }
            first_label_spans.insert(label.spelling(), label.span());
        }

        Ok(Self { arguments })
    }

    /// Returns the validated source-order arguments.
    ///
    pub(super) fn arguments(&self) -> &[WrittenArgument] {
        &self.arguments
    }
}

/// How one call supplies or may omit a canonical parameter.
///
/// Provision deliberately stays outside [`crate::CallableParameterSignature`],
/// because defaults and receiver notation do not affect callable identity.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ParameterProvision {
    /// A written argument must satisfy this parameter.
    ///
    Required,
    /// The matcher may omit this parameter when the next argument is incompatible.
    ///
    #[allow(
        dead_code,
        reason = "the matching contract includes omission independently of source default declarations"
    )]
    Omittable,
    /// Call notation has already supplied this exact parameter ordinal.
    ///
    #[allow(
        dead_code,
        reason = "the matching contract includes receiver provision independently of dot-call integration"
    )]
    SuppliedImplicitly,
}

/// Candidate-specific matching input for one canonical parameter ordinal.
///
/// Inputs occur in declaration order and carry their stable original ordinals.
///
#[derive(Clone, Copy, Debug)]
pub(super) struct MatchableParameter<'signature> {
    ordinal: usize,
    external_label: Option<&'signature str>,
    provision: ParameterProvision,
}

impl<'signature> MatchableParameter<'signature> {
    /// Describes one parameter's identity and call-specific provision state.
    ///
    pub(super) const fn new(
        ordinal: usize,
        external_label: Option<&'signature str>,
        provision: ParameterProvision,
    ) -> Self {
        Self {
            ordinal,
            external_label,
            provision,
        }
    }

    fn external_label(self) -> Option<&'signature str> {
        self.external_label
    }
}

/// How source notation satisfies external-label requirements.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ArgumentNotation {
    /// Named call syntax enforces each slot's absent or present label exactly.
    ///
    ExplicitLabels,
    /// Operator-like notation supplies arguments positionally and waives labels.
    ///
    #[allow(
        dead_code,
        reason = "the matcher models label-waiving notation independently of its current call-site integrations"
    )]
    ImplicitPositional,
}

/// Parameter ordinals selected for one successfully matched argument list.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ArgumentMatch {
    parameter_ordinals: Box<[usize]>,
    omitted_parameter_ordinals: Box<[usize]>,
}

impl ArgumentMatch {
    /// Returns one canonical parameter ordinal per written argument.
    ///
    pub(super) fn parameter_ordinals(&self) -> &[usize] {
        &self.parameter_ordinals
    }

    /// Returns omitted parameter ordinals in declaration order.
    ///
    pub(super) fn omitted_parameter_ordinals(&self) -> &[usize] {
        &self.omitted_parameter_ordinals
    }
}

/// One candidate-specific reason that ordered arguments do not match.
///
/// Label failures retain the written argument's source-order ordinal in
/// addition to exact spans. Overload summaries and selected aggregate
/// diagnostics can therefore name the same reader-visible position without
/// rediscovering it from source text.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ArgumentMatchFailure {
    /// Too few arguments were written to satisfy all required parameters.
    ///
    TooFewArguments {
        first_missing_parameter_ordinal: usize,
    },
    /// More arguments were written than the candidate can receive.
    ///
    TooManyArguments { first_excess_argument_span: Span },
    /// An unlabeled argument occupies a parameter slot that requires a label.
    ///
    MissingLabel {
        argument_ordinal: usize,
        argument_span: Span,
        parameter_ordinal: usize,
        expected_label: String,
    },
    /// A written label is unknown or is blocked by a positional parameter.
    ///
    UnexpectedLabel {
        argument_ordinal: usize,
        label_span: Span,
        spelling: String,
        /// The current parameter that rejected the label, when one remains.
        ///
        blocking_parameter_ordinal: Option<usize>,
        context: UnexpectedLabelContext,
    },
    /// A known label names another writable slot outside the monotonic position.
    ///
    /// `expected_label` names the current blocking slot when one remains. It is
    /// absent after the walk has already passed the label's parameter and
    /// exhausted the signature.
    ///
    OutOfOrderLabel {
        argument_ordinal: usize,
        label_span: Span,
        spelling: String,
        expected_label: Option<String>,
        /// The earlier parameter that must be supplied next, when one remains.
        ///
        blocking_parameter_ordinal: Option<usize>,
    },
}

/// The exact parameter-side fact that makes one written label unexpected.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum UnexpectedLabelContext {
    /// The current required parameter accepts only an unlabeled argument.
    ///
    PositionalParameter,
    /// The current required parameter accepts one different external label.
    ///
    RequiredLabel(String),
    /// The signature has no remaining writable parameter for this argument.
    ///
    NoRemainingParameter,
}

/// Matches validated arguments to canonical parameter ordinals.
///
/// Duplicate labels are absent by construction. The walk is greedy and
/// monotonic: it never skips a compatible parameter, and it skips an
/// incompatible parameter only when omission is permitted. A label mismatch
/// in the written prefix therefore precedes a later sequence-exhaustion error.
/// Implicitly supplied parameters never consume written arguments.
///
pub(super) fn match_arguments(
    parameters: &[MatchableParameter<'_>],
    arguments: &ValidatedWrittenArguments,
    notation: ArgumentNotation,
) -> Result<ArgumentMatch, ArgumentMatchFailure> {
    let mut parameter_cursor = 0;
    let mut argument_cursor = 0;
    let mut parameter_ordinals = Vec::with_capacity(arguments.arguments().len());
    let mut omitted_parameter_ordinals = Vec::new();
    while argument_cursor < arguments.arguments().len() {
        let Some(parameter) = parameters.get(parameter_cursor).copied() else {
            return Err(classify_argument_after_parameter_exhaustion(
                parameters,
                &arguments.arguments()[argument_cursor],
                argument_cursor,
                notation,
            ));
        };
        if parameter.provision == ParameterProvision::SuppliedImplicitly {
            parameter_cursor += 1;
            continue;
        }

        let argument = &arguments.arguments()[argument_cursor];
        if labels_are_compatible(argument, parameter, notation) {
            parameter_ordinals.push(parameter.ordinal);
            parameter_cursor += 1;
            argument_cursor += 1;
            continue;
        }
        if parameter.provision == ParameterProvision::Omittable {
            omitted_parameter_ordinals.push(parameter.ordinal);
            parameter_cursor += 1;
            continue;
        }

        return Err(classify_label_mismatch(
            parameters,
            argument,
            argument_cursor,
            parameter,
        ));
    }

    for parameter in &parameters[parameter_cursor..] {
        if parameter.provision == ParameterProvision::SuppliedImplicitly {
            continue;
        }
        if parameter.provision == ParameterProvision::Omittable {
            omitted_parameter_ordinals.push(parameter.ordinal);
            continue;
        }
        return Err(ArgumentMatchFailure::TooFewArguments {
            first_missing_parameter_ordinal: parameter.ordinal,
        });
    }

    Ok(ArgumentMatch {
        parameter_ordinals: parameter_ordinals.into_boxed_slice(),
        omitted_parameter_ordinals: omitted_parameter_ordinals.into_boxed_slice(),
    })
}

fn labels_are_compatible(
    argument: &WrittenArgument,
    parameter: MatchableParameter<'_>,
    notation: ArgumentNotation,
) -> bool {
    match notation {
        ArgumentNotation::ExplicitLabels => {
            argument.external_label().map(|label| label.spelling()) == parameter.external_label()
        }
        ArgumentNotation::ImplicitPositional => argument.external_label().is_none(),
    }
}

fn classify_label_mismatch(
    parameters: &[MatchableParameter<'_>],
    argument: &WrittenArgument,
    argument_ordinal: usize,
    parameter: MatchableParameter<'_>,
) -> ArgumentMatchFailure {
    let Some(label) = argument.external_label() else {
        let expected_label = parameter
            .external_label()
            .expect("an unlabeled argument mismatches only a labeled required parameter");
        return ArgumentMatchFailure::MissingLabel {
            argument_ordinal,
            argument_span: argument.span(),
            parameter_ordinal: parameter.ordinal,
            expected_label: expected_label.to_owned(),
        };
    };

    let expected_label = parameter.external_label();
    if let Some(expected_label) = expected_label {
        let names_another_labeled_parameter = parameters.iter().any(|candidate| {
            candidate.provision != ParameterProvision::SuppliedImplicitly
                && candidate.ordinal != parameter.ordinal
                && candidate.external_label() == Some(label.spelling())
        });
        if names_another_labeled_parameter {
            return ArgumentMatchFailure::OutOfOrderLabel {
                argument_ordinal,
                label_span: label.span(),
                spelling: label.spelling().to_owned(),
                expected_label: Some(expected_label.to_owned()),
                blocking_parameter_ordinal: Some(parameter.ordinal),
            };
        }
    }

    ArgumentMatchFailure::UnexpectedLabel {
        argument_ordinal,
        label_span: label.span(),
        spelling: label.spelling().to_owned(),
        blocking_parameter_ordinal: Some(parameter.ordinal),
        context: expected_label.map_or(UnexpectedLabelContext::PositionalParameter, |label| {
            UnexpectedLabelContext::RequiredLabel(label.to_owned())
        }),
    }
}

/// Classifies the first argument left after every writable parameter is gone.
///
/// An explicit label that names an earlier writable slot is out of order; an
/// unknown label is unexpected. Implicitly supplied receiver slots are not
/// writable and therefore cannot make a written label appear known. Only an
/// unlabeled operand, or notation that waives labels, is a pure arity excess.
///
fn classify_argument_after_parameter_exhaustion(
    parameters: &[MatchableParameter<'_>],
    argument: &WrittenArgument,
    argument_ordinal: usize,
    notation: ArgumentNotation,
) -> ArgumentMatchFailure {
    if notation == ArgumentNotation::ExplicitLabels {
        if let Some(label) = argument.external_label() {
            let names_earlier_writable_parameter = parameters.iter().any(|parameter| {
                parameter.provision != ParameterProvision::SuppliedImplicitly
                    && parameter.external_label() == Some(label.spelling())
            });
            if names_earlier_writable_parameter {
                return ArgumentMatchFailure::OutOfOrderLabel {
                    argument_ordinal,
                    label_span: label.span(),
                    spelling: label.spelling().to_owned(),
                    expected_label: None,
                    blocking_parameter_ordinal: None,
                };
            }
            return ArgumentMatchFailure::UnexpectedLabel {
                argument_ordinal,
                label_span: label.span(),
                spelling: label.spelling().to_owned(),
                blocking_parameter_ordinal: None,
                context: UnexpectedLabelContext::NoRemainingParameter,
            };
        }
    }

    ArgumentMatchFailure::TooManyArguments {
        first_excess_argument_span: argument.span(),
    }
}

#[cfg(test)]
mod tests {
    use lace_source::{BytePosition, SourceManager, Span};

    use super::{
        match_arguments, ArgumentMatchFailure, ArgumentNotation, MatchableParameter,
        ParameterProvision, UnexpectedLabelContext, ValidatedWrittenArguments, WrittenArgument,
        WrittenExternalLabel,
    };
    use crate::{CallableParameterSignature, SemanticProgramID, TypeStore};

    #[test]
    fn duplicate_validation_retains_the_first_and_repeated_token_spans() {
        let [first_span, repeated_span] = spans::<2>();
        let duplicate = ValidatedWrittenArguments::try_new(
            [
                labeled_argument("from", first_span),
                labeled_argument("from", repeated_span),
            ]
            .to_vec(),
        )
        .expect_err("duplicate written labels fail before candidate matching");

        assert_eq!(duplicate.spelling(), "from");
        assert_eq!(duplicate.first_span(), first_span);
        assert_eq!(duplicate.repeated_span(), repeated_span);
    }

    #[test]
    fn incompatible_defaulted_parameters_are_skipped_without_reordering_arguments() {
        let types = TypeStore::new(SemanticProgramID::fresh());
        let signatures = [
            parameter(&types, Some("to")),
            parameter(&types, Some("port")),
            parameter(&types, Some("using")),
        ];
        let parameters = [
            MatchableParameter::new(
                0,
                signatures[0].external_label(),
                ParameterProvision::Required,
            ),
            MatchableParameter::new(
                1,
                signatures[1].external_label(),
                ParameterProvision::Omittable,
            ),
            MatchableParameter::new(
                2,
                signatures[2].external_label(),
                ParameterProvision::Omittable,
            ),
        ];
        let [to_span, using_span] = spans::<2>();
        let arguments = validated([
            labeled_argument("to", to_span),
            labeled_argument("using", using_span),
        ]);

        let matched = match_arguments(&parameters, &arguments, ArgumentNotation::ExplicitLabels)
            .expect("an incompatible default may be omitted during a monotonic match");

        assert_eq!(matched.parameter_ordinals(), [0, 2]);
        assert_eq!(matched.omitted_parameter_ordinals(), [1]);
    }

    #[test]
    fn compatible_defaulted_parameters_are_consumed_greedily() {
        let types = TypeStore::new(SemanticProgramID::fresh());
        let signatures = [parameter(&types, None), parameter(&types, None)];
        let parameters = [
            MatchableParameter::new(
                0,
                signatures[0].external_label(),
                ParameterProvision::Omittable,
            ),
            MatchableParameter::new(
                1,
                signatures[1].external_label(),
                ParameterProvision::Omittable,
            ),
        ];
        let [argument_span] = spans::<1>();
        let arguments = validated([WrittenArgument::new(argument_span, None)]);

        let matched = match_arguments(&parameters, &arguments, ArgumentNotation::ExplicitLabels)
            .expect("a compatible argument occupies the earliest defaulted parameter");

        assert_eq!(matched.parameter_ordinals(), [0]);
        assert_eq!(matched.omitted_parameter_ordinals(), [1]);
    }

    #[test]
    fn implicitly_supplied_parameters_keep_their_original_ordinals() {
        let types = TypeStore::new(SemanticProgramID::fresh());
        let signatures = [
            parameter(&types, Some("receiver")),
            parameter(&types, Some("value")),
        ];
        let parameters = [
            MatchableParameter::new(
                0,
                signatures[0].external_label(),
                ParameterProvision::SuppliedImplicitly,
            ),
            MatchableParameter::new(
                1,
                signatures[1].external_label(),
                ParameterProvision::Required,
            ),
        ];
        let [argument_span] = spans::<1>();
        let arguments = validated([labeled_argument("value", argument_span)]);

        let matched = match_arguments(&parameters, &arguments, ArgumentNotation::ExplicitLabels)
            .expect("receiver notation may satisfy one exact parameter before matching arguments");

        assert_eq!(matched.parameter_ordinals(), [1]);
        assert!(matched.omitted_parameter_ordinals().is_empty());
    }

    #[test]
    fn implicit_positional_notation_waives_external_labels_without_reordering() {
        let types = TypeStore::new(SemanticProgramID::fresh());
        let signatures = [
            parameter(&types, Some("left")),
            parameter(&types, Some("right")),
        ];
        let parameters = [
            MatchableParameter::new(
                0,
                signatures[0].external_label(),
                ParameterProvision::Required,
            ),
            MatchableParameter::new(
                1,
                signatures[1].external_label(),
                ParameterProvision::Required,
            ),
        ];
        let [left_span, right_span] = spans::<2>();
        let arguments = validated([
            WrittenArgument::new(left_span, None),
            WrittenArgument::new(right_span, None),
        ]);

        let matched = match_arguments(
            &parameters,
            &arguments,
            ArgumentNotation::ImplicitPositional,
        )
        .expect("operator-like notation supplies labeled parameters positionally");

        assert_eq!(matched.parameter_ordinals(), [0, 1]);
        assert!(matched.omitted_parameter_ordinals().is_empty());
    }

    #[test]
    fn a_label_mismatch_precedes_later_parameter_exhaustion() {
        let types = TypeStore::new(SemanticProgramID::fresh());
        let signatures = [
            parameter(&types, Some("from")),
            parameter(&types, Some("to")),
        ];
        let parameters = [
            MatchableParameter::new(
                0,
                signatures[0].external_label(),
                ParameterProvision::Required,
            ),
            MatchableParameter::new(
                1,
                signatures[1].external_label(),
                ParameterProvision::Required,
            ),
        ];
        let [wrong_span] = spans::<1>();
        let arguments = validated([labeled_argument("wrong", wrong_span)]);

        let failure = match_arguments(&parameters, &arguments, ArgumentNotation::ExplicitLabels)
            .expect_err("the first incompatible label should fail before missing arity");

        assert_eq!(
            failure,
            ArgumentMatchFailure::UnexpectedLabel {
                argument_ordinal: 0,
                label_span: wrong_span,
                spelling: "wrong".to_owned(),
                blocking_parameter_ordinal: Some(0),
                context: UnexpectedLabelContext::RequiredLabel("from".to_owned()),
            }
        );
    }

    #[test]
    fn an_unknown_label_after_immediate_exhaustion_names_no_remaining_parameter() {
        let [using_span] = spans::<1>();
        let arguments = validated([labeled_argument("using", using_span)]);

        let failure = match_arguments(&[], &arguments, ArgumentNotation::ExplicitLabels)
            .expect_err("a zero-parameter signature cannot accept a written label");

        assert_eq!(
            failure,
            ArgumentMatchFailure::UnexpectedLabel {
                argument_ordinal: 0,
                label_span: using_span,
                spelling: "using".to_owned(),
                blocking_parameter_ordinal: None,
                context: UnexpectedLabelContext::NoRemainingParameter,
            }
        );
    }

    #[test]
    fn an_unknown_label_after_omitting_defaults_remains_unexpected() {
        let types = TypeStore::new(SemanticProgramID::fresh());
        let signatures = [parameter(&types, Some("from"))];
        let parameters = [MatchableParameter::new(
            0,
            signatures[0].external_label(),
            ParameterProvision::Omittable,
        )];
        let [using_span] = spans::<1>();
        let arguments = validated([labeled_argument("using", using_span)]);

        let failure = match_arguments(&parameters, &arguments, ArgumentNotation::ExplicitLabels)
            .expect_err("an unknown label is not an extra positional argument");

        assert_eq!(
            failure,
            ArgumentMatchFailure::UnexpectedLabel {
                argument_ordinal: 0,
                label_span: using_span,
                spelling: "using".to_owned(),
                blocking_parameter_ordinal: None,
                context: UnexpectedLabelContext::NoRemainingParameter,
            }
        );
    }

    #[test]
    fn a_label_naming_an_earlier_default_is_out_of_order_after_exhaustion() {
        let types = TypeStore::new(SemanticProgramID::fresh());
        let signatures = [
            parameter(&types, Some("from")),
            parameter(&types, Some("to")),
        ];
        let parameters = [
            MatchableParameter::new(
                0,
                signatures[0].external_label(),
                ParameterProvision::Omittable,
            ),
            MatchableParameter::new(
                1,
                signatures[1].external_label(),
                ParameterProvision::Required,
            ),
        ];
        let [to_span, from_span] = spans::<2>();
        let arguments = validated([
            labeled_argument("to", to_span),
            labeled_argument("from", from_span),
        ]);

        let failure = match_arguments(&parameters, &arguments, ArgumentNotation::ExplicitLabels)
            .expect_err("a skipped default cannot be supplied after a later parameter");

        assert_eq!(
            failure,
            ArgumentMatchFailure::OutOfOrderLabel {
                argument_ordinal: 1,
                label_span: from_span,
                spelling: "from".to_owned(),
                expected_label: None,
                blocking_parameter_ordinal: None,
            }
        );
    }

    #[test]
    fn an_implicitly_supplied_receiver_is_not_a_reachable_label_slot() {
        let types = TypeStore::new(SemanticProgramID::fresh());
        let signatures = [
            parameter(&types, Some("receiver")),
            parameter(&types, Some("value")),
        ];
        let parameters = [
            MatchableParameter::new(
                0,
                signatures[0].external_label(),
                ParameterProvision::SuppliedImplicitly,
            ),
            MatchableParameter::new(
                1,
                signatures[1].external_label(),
                ParameterProvision::Required,
            ),
        ];
        let [receiver_span] = spans::<1>();
        let arguments = validated([labeled_argument("receiver", receiver_span)]);

        let failure = match_arguments(&parameters, &arguments, ArgumentNotation::ExplicitLabels)
            .expect_err("call syntax cannot resupply a receiver provided by notation");

        assert_eq!(
            failure,
            ArgumentMatchFailure::UnexpectedLabel {
                argument_ordinal: 0,
                label_span: receiver_span,
                spelling: "receiver".to_owned(),
                blocking_parameter_ordinal: Some(1),
                context: UnexpectedLabelContext::RequiredLabel("value".to_owned()),
            }
        );
    }

    /// Builds one canonical parameter around the shared test type.
    ///
    fn parameter(types: &TypeStore, external_label: Option<&str>) -> CallableParameterSignature {
        CallableParameterSignature::new(external_label.map(str::to_owned), types.int32())
    }

    /// Builds a labeled argument whose whole span equals its token span.
    ///
    fn labeled_argument(spelling: &str, span: Span) -> WrittenArgument {
        WrittenArgument::new(span, Some(WrittenExternalLabel::new(spelling, span)))
    }

    /// Applies the candidate-independent validation expected by matching.
    ///
    fn validated<const N: usize>(arguments: [WrittenArgument; N]) -> ValidatedWrittenArguments {
        ValidatedWrittenArguments::try_new(arguments.to_vec())
            .expect("focused matcher fixtures use unique written labels")
    }

    /// Allocates distinct one-byte spans in one disposable source.
    ///
    fn spans<const N: usize>() -> [Span; N] {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("argument-matching-test.lace", "x".repeat(N));
        std::array::from_fn(|index| {
            Span::new(
                source_id,
                BytePosition::new(index),
                BytePosition::new(index + 1),
            )
            .expect("each test byte should form one span")
        })
    }
}
