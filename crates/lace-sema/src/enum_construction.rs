//! Semantic elaboration of direct enum-case construction.
//!
//! A case operation is neither a lexical declaration nor a first-class
//! function. `Direction.North()` resolves a direct owner, while
//! `Result<Int32, Bool>.Success(1)` first selects an explicit complete generic
//! application. Both forms produce the owning nominal enum directly. Payload
//! construction proves an exact monotonic correspondence between declared
//! slots and written labels before checking operands once from left to right.
//! Checked HIR retains source-owned case and payload-slot identities together
//! with the exact applied result type. It never turns payload labels into
//! fields or manufactures per-application case identities.

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{CallExpressionSyntax, ExpressionSyntax, MemberAccessExpressionSyntax};

use super::nominal_instantiation::AppliedNominalInstantiationError;
use super::{
    argument_matching::{
        match_arguments, ArgumentMatchFailure, ArgumentNotation, MatchableParameter,
        ParameterProvision, ValidatedWrittenArguments,
    },
    declaration_visibility::IndexedDeclarationAvailability,
    focused_argument_label_mismatch_diagnostic,
    solver::ActiveInferenceRoot,
    CheckedTypeTerm, DeclContentKind, DeclRef, EnumCaseID, EnumCasePayloadSlot,
    EnumCasePayloadSlotID, EnumID, EnumSignature, FunctionBodyEnvironment, HIRCallAuthorization,
    HIRErrorExpression, HIRExpression, NameLookup, PrecheckedExpression, SemanticChecker, TypeData,
};

/// One checked value assigned to an exact enum payload slot.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIREnumCasePayloadInitializer {
    slot: EnumCasePayloadSlotID,
    value: HIRExpression,
}

impl HIREnumCasePayloadInitializer {
    /// Returns the exact declaration slot initialized by this operand.
    pub fn slot(&self) -> EnumCasePayloadSlotID {
        self.slot
    }

    /// Returns the checked expression evaluated for this slot.
    pub fn value(&self) -> &HIRExpression {
        &self.value
    }
}

/// HIR for one direct enum-case construction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIREnumCaseConstructionExpression {
    span: Span,
    case: EnumCaseID,
    initializers: Box<[HIREnumCasePayloadInitializer]>,
    checked_type: CheckedTypeTerm,
}

impl HIREnumCaseConstructionExpression {
    fn new(
        checker: &SemanticChecker<'_>,
        span: Span,
        case: EnumCaseID,
        signature: &EnumSignature,
        initializers: Vec<HIREnumCasePayloadInitializer>,
    ) -> Self {
        checker
            .enums
            .case(case)
            .expect("checked enum construction selects a local case");
        let checked_type = signature.checked_type();
        assert!(
            matches!(
                checker.types.data(checked_type.type_id()),
                Some(TypeData::Enum(data)) if data.enum_id() == case.owner()
            ),
            "enum-case construction produces exactly its owner's nominal type"
        );
        let slots = signature
            .payload_for_case(case)
            .expect("checked construction selects a case in its owner's signature");
        assert_eq!(
            slots.len(),
            initializers.len(),
            "enum construction initializes every required payload slot",
        );
        for (slot, initializer) in slots.iter().zip(&initializers) {
            assert_eq!(
                slot.id(),
                initializer.slot,
                "enum construction retains exact slots in declaration order",
            );
            assert_eq!(
                slot.checked_type(),
                initializer.value.checked_type(),
                "enum payload values have their declaration slots' checked types",
            );
        }
        Self {
            span,
            case,
            initializers: initializers.into_boxed_slice(),
            checked_type,
        }
    }

    /// Returns the complete source extent of the direct construction.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the stable owner-qualified case operation identity.
    pub fn case(&self) -> EnumCaseID {
        self.case
    }

    /// Returns exact slot/value pairs in declaration and evaluation order.
    pub fn initializers(&self) -> &[HIREnumCasePayloadInitializer] {
        &self.initializers
    }

    /// Returns the nominal enum type produced by this construction.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

#[derive(Clone, Copy)]
struct ResolvedEnumMember {
    enumeration: EnumID,
    declaration: DeclRef,
    checked_type: CheckedTypeTerm,
}

impl SemanticChecker<'_> {
    /// Intercepts `Enum.Case()` before qualified module-call resolution.
    pub(super) fn precheck_enum_case_construction(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &lace_syntax::CallExpressionSyntax,
        member: &MemberAccessExpressionSyntax,
        authorization: HIRCallAuthorization,
        written_arguments: &ValidatedWrittenArguments,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<PrecheckedExpression> {
        let selected = match self.resolve_enum_member(inference_root, member, environment)? {
            Ok(selected) => selected,
            Err(()) => return Some(self.error_expression(expression.span())),
        };
        let Some(case) = self.visible_enum_case(inference_root, member, selected.enumeration)
        else {
            return Some(self.error_expression(expression.span()));
        };
        let signature =
            match self.instantiate_enum_signature(Some(inference_root), selected.checked_type) {
                Ok(signature) => signature,
                Err(AppliedNominalInstantiationError::Capability(reason)) => {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "generic enum application cannot be instantiated here yet",
                            Label::new(member.base().span(), reason.to_string()),
                        ),
                    );
                    return Some(self.error_expression(expression.span()));
                }
                Err(AppliedNominalInstantiationError::Invariant(reason)) => {
                    panic!("enum construction violated applied-signature invariants: {reason}")
                }
            };
        assert_eq!(
            signature.declaration(),
            selected.declaration,
            "direct enum construction retains the declaration selected by lookup",
        );
        let slots = signature
            .payload_for_case(case)
            .expect("a visible case belongs to its owning enum signature");
        let parameters = slots
            .iter()
            .enumerate()
            .map(|(ordinal, slot)| {
                MatchableParameter::new(
                    ordinal,
                    slot.external_label(),
                    ParameterProvision::Required,
                )
            })
            .collect::<Vec<_>>();
        let argument_match = match match_arguments(
            &parameters,
            written_arguments,
            ArgumentNotation::ExplicitLabels,
        ) {
            Ok(argument_match) => argument_match,
            Err(failure) => {
                self.diagnose_enum_case_argument_mismatch(
                    inference_root,
                    expression,
                    case,
                    slots,
                    failure,
                );
                return Some(self.error_expression(expression.span()));
            }
        };
        assert!(argument_match.omitted_parameter_ordinals().is_empty());
        assert!(
            argument_match
                .parameter_ordinals()
                .iter()
                .copied()
                .enumerate()
                .all(|(written, parameter)| written == parameter),
            "required enum payload slots preserve declaration and evaluation order",
        );
        if let HIRCallAuthorization::ExplicitUnsafe { marker_span } = authorization {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "redundant `unsafe` marker on enum case construction",
                    Label::new(marker_span, "enum case construction is safe"),
                ),
            );
            return Some(self.error_expression(expression.span()));
        }

        let mut initializers = Vec::with_capacity(slots.len());
        for (argument, parameter_ordinal) in expression
            .arguments()
            .iter()
            .zip(argument_match.parameter_ordinals())
        {
            let slot = &slots[*parameter_ordinal];
            let value = self
                .fully_check_expression_with_secondary_label(
                    inference_root,
                    argument.expression(),
                    slot.checked_type(),
                    environment,
                    Label::new(
                        slot.type_expression_span(),
                        "enum payload type declared here",
                    ),
                )
                .into_subexpression(self, inference_root);
            initializers.push(HIREnumCasePayloadInitializer {
                slot: slot.id(),
                value,
            });
        }
        Some(PrecheckedExpression::Checked(
            HIRExpression::EnumCaseConstruction(HIREnumCaseConstructionExpression::new(
                self,
                expression.span(),
                case,
                &signature,
                initializers,
            )),
        ))
    }

    /// Translates ordered payload matching failures into enum-case diagnostics.
    fn diagnose_enum_case_argument_mismatch(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &CallExpressionSyntax,
        case: EnumCaseID,
        slots: &[EnumCasePayloadSlot],
        failure: ArgumentMatchFailure,
    ) {
        let enumeration = case.owner();
        let definition = self
            .enums
            .definition(enumeration)
            .expect("a checked enum construction has one local definition");
        let case_definition = self
            .enums
            .case(case)
            .expect("a checked enum construction selects one local case");
        let expected = slots.len();
        let provided = expression.arguments().len();
        let expected_noun = if expected == 1 {
            "argument"
        } else {
            "arguments"
        };
        let provided_verb = if provided == 1 { "was" } else { "were" };
        let operation = format!("{}.{}", definition.name(), case_definition.name());

        let (mut diagnostic, evidence_slot) = match &failure {
            ArgumentMatchFailure::TooFewArguments {
                first_missing_parameter_ordinal,
            } => (
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "enum case `{operation}` expects {expected} {expected_noun}, but {provided} {provided_verb} provided"
                    ),
                    Label::new(
                        expression.right_parenthesis().span(),
                        "construction is missing required payload values",
                    ),
                ),
                Some(*first_missing_parameter_ordinal),
            ),
            ArgumentMatchFailure::TooManyArguments {
                first_excess_argument_span,
            } => (
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "enum case `{operation}` expects {expected} {expected_noun}, but {provided} {provided_verb} provided"
                    ),
                    Label::new(
                        *first_excess_argument_span,
                        "no payload slot accepts this argument",
                    ),
                ),
                None,
            ),
            ArgumentMatchFailure::MissingLabel {
                parameter_ordinal, ..
            } => (
                focused_argument_label_mismatch_diagnostic(&failure),
                Some(*parameter_ordinal),
            ),
            ArgumentMatchFailure::UnexpectedLabel {
                blocking_parameter_ordinal,
                ..
            }
            | ArgumentMatchFailure::OutOfOrderLabel {
                blocking_parameter_ordinal,
                ..
            } => (
                focused_argument_label_mismatch_diagnostic(&failure),
                *blocking_parameter_ordinal,
            ),
            ArgumentMatchFailure::MissingInoutMarker {
                parameter_ordinal, ..
            }
            | ArgumentMatchFailure::UnexpectedInoutMarker {
                parameter_ordinal, ..
            } => (
                focused_argument_label_mismatch_diagnostic(&failure),
                Some(*parameter_ordinal),
            ),
        };
        diagnostic = if let Some(slot) = evidence_slot {
            diagnostic.with_secondary_label(Label::new(
                slots[slot].declaration_evidence_span(),
                "required enum payload slot declared here",
            ))
        } else {
            diagnostic.with_secondary_label(Label::new(
                case_definition.name_span(),
                "enum case declared here",
            ))
        };
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Intercepts bare `Enum.Case` before value-member projection.
    pub(super) fn precheck_bare_enum_case_access(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        member: &MemberAccessExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<PrecheckedExpression> {
        let selected = match self.resolve_enum_member(inference_root, member, environment)? {
            Ok(selected) => selected,
            Err(()) => return Some(self.error_expression(member.span())),
        };
        let Some(case) = self.visible_enum_case(inference_root, member, selected.enumeration)
        else {
            return Some(self.error_expression(member.span()));
        };
        let signature =
            match self.instantiate_enum_signature(Some(inference_root), selected.checked_type) {
                Ok(signature) => signature,
                Err(AppliedNominalInstantiationError::Capability(reason)) => {
                    self.emit_inference_diagnostic(
                        inference_root,
                        Diagnostic::new(
                            Severity::Error,
                            "generic enum application cannot be instantiated here yet",
                            Label::new(member.base().span(), reason.to_string()),
                        ),
                    );
                    return Some(self.error_expression(member.span()));
                }
                Err(AppliedNominalInstantiationError::Invariant(reason)) => {
                    panic!("enum case access violated applied-signature invariants: {reason}")
                }
            };
        assert_eq!(
            signature.declaration(),
            selected.declaration,
            "bare enum-case access retains the declaration selected by lookup",
        );
        let payload = signature
            .payload_for_case(case)
            .expect("a visible bare case belongs to its owning enum signature");

        // Adding empty parentheses is a complete correction only for a
        // payload-free case. Payload-bearing cases still require a direct call,
        // but its exact argument expressions are intent the compiler cannot
        // synthesize in a diagnostic.
        //
        let guidance = if payload.is_empty() {
            "write `()` after this enum case"
        } else {
            "call this enum case with its declared payload values"
        };
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "enum case construction requires a direct call",
                Label::new(member.span(), guidance),
            ),
        );
        Some(self.error_expression(member.span()))
    }

    /// Resolves an enum owner without interpreting unrelated dot-call bases.
    ///
    /// The generic path is deliberately syntax-gated before type resolution:
    /// only an explicit application whose constructor lookup proves a generic
    /// enum may emit type-application diagnostics here. Other member calls
    /// remain available to the ordinary qualified-call classifier.
    fn resolve_enum_member(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        member: &MemberAccessExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<Result<ResolvedEnumMember, ()>> {
        match member.base().unparenthesized() {
            ExpressionSyntax::Identifier(base) => {
                if environment
                    .resolve_active_local(base.name().text(), base.span())
                    .is_some()
                    || self
                        .visible_module_namespace(environment.body_scope, base.name().text())
                        .is_some()
                {
                    return None;
                }
                let NameLookup::Unique(candidate) = self
                    .declarations
                    .lookup(environment.body_scope, base.name().text())
                else {
                    return None;
                };
                self.classify_enum_owner_declaration(
                    inference_root,
                    candidate.declaration(),
                    base.name().text(),
                    base.span(),
                    member.member().text(),
                )
            }
            ExpressionSyntax::MemberAccess(owner) => {
                let ExpressionSyntax::Identifier(module_name) = owner.base().unparenthesized()
                else {
                    return None;
                };
                if environment
                    .resolve_active_local(module_name.name().text(), module_name.span())
                    .is_some()
                {
                    return None;
                }
                let module = self
                    .visible_module_namespace(environment.body_scope, module_name.name().text())?;
                let NameLookup::Unique(candidate) =
                    self.lookup_direct_module_member(module, owner.member().text())
                else {
                    return None;
                };
                let written_owner =
                    format!("{}.{}", module_name.name().text(), owner.member().text());
                self.classify_enum_owner_declaration(
                    inference_root,
                    candidate.declaration(),
                    &written_owner,
                    owner.span(),
                    member.member().text(),
                )
            }
            ExpressionSyntax::GenericApplication(application)
                if self.generic_application_names_enum(application, environment) =>
            {
                let checked_type =
                    self.resolve_body_type_expression(inference_root, member.base(), environment);
                if checked_type.contains_error() {
                    return Some(Err(()));
                }
                let Some(TypeData::Enum(enumeration)) = self.types.data(checked_type.type_id())
                else {
                    unreachable!("a proven generic enum application resolves as an enum type");
                };
                Some(Ok(ResolvedEnumMember {
                    enumeration: enumeration.enum_id(),
                    declaration: enumeration.declaration(),
                    checked_type,
                }))
            }
            _ => None,
        }
    }

    /// Classifies one exact declaration as a direct or unapplied enum owner.
    ///
    /// Lexical and qualified lookup differ only in how they find a declaration
    /// and spell its source owner. Keeping the semantic classification here
    /// guarantees both routes construct direct enums identically and diagnose
    /// an omitted generic application at the same boundary.
    fn classify_enum_owner_declaration(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        declaration: DeclRef,
        written_owner: &str,
        owner_span: Span,
        case_name: &str,
    ) -> Option<Result<ResolvedEnumMember, ()>> {
        let content = self.declarations.content(declaration.content())?;
        match content.kind() {
            DeclContentKind::Enum(enumeration) => {
                let enumeration = enumeration.enum_id();
                let checked_type = self
                    .types
                    .enum_type_for_declaration(enumeration, declaration)
                    .expect("a direct enum retains its canonical type");
                Some(Ok(ResolvedEnumMember {
                    enumeration,
                    declaration,
                    checked_type,
                }))
            }
            DeclContentKind::Generic(generic)
                if matches!(
                    self.declarations
                        .content(generic.inner_content())
                        .map(|content| content.kind()),
                    Some(DeclContentKind::Enum(_))
                ) =>
            {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        format!(
                            "generic enum `{written_owner}` requires type arguments for case construction"
                        ),
                        Label::new(
                            owner_span,
                            format!(
                                "write `{written_owner}<...>.{case_name}` with the complete explicit application"
                            ),
                        ),
                    ),
                );
                Some(Err(()))
            }
            _ => None,
        }
    }

    /// Recognizes only explicit applications of generic enum constructors.
    fn generic_application_names_enum(
        &self,
        application: &lace_syntax::GenericApplicationExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> bool {
        let declaration = match application.base().unparenthesized() {
            ExpressionSyntax::Identifier(base) => {
                if environment
                    .resolve_active_local(base.name().text(), base.span())
                    .is_some()
                    || self
                        .visible_module_namespace(environment.body_scope, base.name().text())
                        .is_some()
                {
                    return false;
                }
                let NameLookup::Unique(candidate) = self
                    .declarations
                    .lookup(environment.body_scope, base.name().text())
                else {
                    return false;
                };
                candidate.declaration()
            }
            ExpressionSyntax::MemberAccess(member) => {
                let ExpressionSyntax::Identifier(base) = member.base().unparenthesized() else {
                    return false;
                };
                if environment
                    .resolve_active_local(base.name().text(), base.span())
                    .is_some()
                {
                    return false;
                }
                let Some(module) =
                    self.visible_module_namespace(environment.body_scope, base.name().text())
                else {
                    return false;
                };
                let NameLookup::Unique(candidate) =
                    self.lookup_direct_module_member(module, member.member().text())
                else {
                    return false;
                };
                candidate.declaration()
            }
            _ => return false,
        };
        let Some(DeclContentKind::Generic(generic)) = self
            .declarations
            .content(declaration.content())
            .map(|content| content.kind())
        else {
            return false;
        };
        matches!(
            self.declarations
                .content(generic.inner_content())
                .map(|content| content.kind()),
            Some(DeclContentKind::Enum(_))
        )
    }

    fn visible_enum_case(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        member: &MemberAccessExpressionSyntax,
        enumeration: EnumID,
    ) -> Option<EnumCaseID> {
        let case = {
            let visibility = IndexedDeclarationAvailability::new(&self.declarations);
            self.enums
                .visible_case_named(enumeration, member.member().text(), &visibility)
                .expect("a resolved enum owner belongs to this checker")
                .map(|case| case.id())
        };
        if case.is_none() {
            let enum_name = self
                .enums
                .definition(enumeration)
                .expect("a resolved enum owner has a complete definition")
                .name()
                .to_owned();
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "enum `{enum_name}` has no visible case named `{}`",
                        member.member().text()
                    ),
                    Label::new(member.member().span(), "no visible enum case has this name"),
                ),
            );
        }
        case
    }

    fn error_expression(&self, span: Span) -> PrecheckedExpression {
        PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
            span,
            self.types.error(),
        )))
    }
}
