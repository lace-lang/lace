//! Semantic elaboration of nominal memberwise construction.
//!
//! A struct type name denotes a synthetic constructor owned by the nominal
//! declaration, not an ordinary function candidate. This module keeps that
//! distinction explicit from the call-classification handoff through label
//! matching, contextual field checking, HIR construction, and diagnostics.
//! The surrounding checker remains responsible for ordinary name lookup and
//! call-wide duplicate-label validation before it enters this operation.
//!
//! Construction has two ordered proofs. First, the pure argument matcher must
//! establish a complete monotonic correspondence between required field labels
//! and written arguments. Only then are values checked exactly once from left
//! to right. The resulting HIR drops source labels but retains exact nominal
//! constructor and field identities in declaration/evaluation order.
//!

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::CallExpressionSyntax;

use super::nominal_instantiation::AppliedNominalInstantiationError;
use super::{
    argument_matching::{
        match_arguments, ArgumentMatchFailure, ArgumentNotation, MatchableParameter,
        ParameterProvision, ValidatedWrittenArguments,
    },
    declaration_visibility::IndexedDeclarationAvailability,
    focused_argument_label_mismatch_diagnostic,
    solver::ActiveInferenceRoot,
    CheckedTypeTerm, FieldID, FunctionBodyEnvironment, HIRErrorExpression, HIRExpression,
    MemberwiseConstructorSignature, MemberwiseConstructorVisibility,
    MemberwiseConstructorVisibilityBlocker, PrecheckedExpression, SemanticChecker,
    StructConstructorID, StructID, StructStore, TypeData, TypeStore,
};

/// Source-facing identity of one written nominal constructor reference.
///
/// Grouping spelling and span keeps the constructor handoff explicit without
/// growing a long positional parameter list as generic and qualified type
/// applications acquire richer source forms.
#[derive(Clone, Copy)]
pub(super) struct StructConstructionCallee<'source> {
    spelling: &'source str,
    span: Span,
}

impl<'source> StructConstructionCallee<'source> {
    /// Joins the exact written constructor head and its source extent.
    pub(super) fn new(spelling: &'source str, span: Span) -> Self {
        Self { spelling, span }
    }
}

/// One checked value assigned to an exact stored field during construction.
///
/// Source labels disappear after semantic matching. The owner-qualified field
/// identity is the durable link used by aggregate lowering, while `value`
/// retains the expression evaluated for that field in declaration order.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStructFieldInitializer {
    pub(super) field: FieldID,
    pub(super) value: HIRExpression,
}

impl HIRStructFieldInitializer {
    /// Returns the exact nominal field initialized by this operand.
    ///
    pub fn field(&self) -> FieldID {
        self.field
    }

    /// Returns the checked expression assigned to the field.
    ///
    pub fn value(&self) -> &HIRExpression {
        &self.value
    }
}

/// HIR for one direct invocation of a struct's memberwise constructor.
///
/// A constructor is distinct from an ordinary function declaration and never
/// participates in function overload lookup. Its stable identity is derived
/// from the nominal owner. Initializers retain exact field identities in
/// flattened declaration order, which is also Lace's left-to-right evaluation
/// order for the required labeled source arguments.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStructConstructionExpression {
    span: Span,
    callee_spelling: String,
    callee_span: Span,
    constructor: StructConstructorID,
    pub(super) initializers: Vec<HIRStructFieldInitializer>,
    checked_type: CheckedTypeTerm,
}

impl HIRStructConstructionExpression {
    /// Builds aggregate HIR only after checking its redundant nominal facts.
    ///
    /// Semantic elaboration supplies source-order values, while the signature
    /// and struct store independently supply constructor, result, and field
    /// identity. Joining those facts here prevents a later refactor from
    /// publishing incomplete or positionally mismatched construction HIR.
    ///
    fn new(
        structs: &StructStore,
        types: &TypeStore,
        span: Span,
        callee_spelling: String,
        callee_span: Span,
        signature: &MemberwiseConstructorSignature,
        initializers: Vec<HIRStructFieldInitializer>,
    ) -> Self {
        let constructor = signature.constructor();
        let definition = structs
            .definition_for_constructor(constructor)
            .expect("checked construction selects a local nominal constructor");
        assert!(
            matches!(
                types.data(signature.result_type().type_id()),
                Some(TypeData::Struct(data)) if data.structure() == constructor.owner()
            ),
            "memberwise construction has an application of its constructor owner's nominal result type",
        );
        assert_eq!(
            initializers.len(),
            signature.parameters().len(),
            "memberwise construction initializes every required field",
        );
        assert_eq!(
            definition.fields().len(),
            initializers.len(),
            "memberwise construction covers the complete indexed field sequence",
        );
        for ((initializer, parameter), field) in initializers
            .iter()
            .zip(signature.parameters())
            .zip(definition.fields())
        {
            assert_eq!(
                parameter.field(),
                field.id(),
                "memberwise constructor parameters follow the indexed field sequence",
            );
            assert_eq!(
                initializer.field,
                field.id(),
                "memberwise construction HIR retains exact fields in declaration order",
            );
            assert_eq!(
                initializer.value.checked_type(),
                parameter.checked_type(),
                "memberwise initializer values have their stored fields' checked types",
            );
        }
        assert_eq!(
            span.source_id(),
            callee_span.source_id(),
            "a memberwise call and its written type name belong to one source",
        );
        assert!(
            span.start() <= callee_span.start() && span.end() >= callee_span.end(),
            "a memberwise call span covers its written type name",
        );

        Self {
            span,
            callee_spelling,
            callee_span,
            constructor,
            initializers,
            checked_type: signature.result_type(),
        }
    }

    /// Returns the complete source extent of the constructor call.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the constructor-head spelling written at the construction site.
    ///
    /// Generic arguments remain represented by the construction's checked
    /// type. Keeping only the source head here preserves whether the author
    /// selected `Box` or `geometry.Box` without conflating provenance with the
    /// canonical spelling used to present semantic type identity.
    ///
    pub fn callee_spelling(&self) -> &str {
        &self.callee_spelling
    }

    /// Returns the exact source extent of the written constructor head.
    ///
    pub fn callee_span(&self) -> Span {
        self.callee_span
    }

    /// Returns the synthetic constructor selected from the nominal declaration.
    ///
    pub fn constructor(&self) -> StructConstructorID {
        self.constructor
    }

    /// Returns exact field/value pairs in declaration and evaluation order.
    ///
    pub fn initializers(&self) -> &[HIRStructFieldInitializer] {
        &self.initializers
    }

    /// Returns the owning nominal struct type produced by construction.
    ///
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Elaborates one type-name call through its dedicated nominal constructor.
    ///
    /// Declaration lookup selects the struct before this operation begins; no
    /// function overload candidate is fabricated. The complete visibility and
    /// label contracts are decided before any initializer expression runs.
    /// Successful operands are then checked exactly once in written order and
    /// joined to the owner-qualified field identities supplied by the checked
    /// constructor signature.
    ///
    pub(super) fn precheck_memberwise_struct_construction(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &CallExpressionSyntax,
        callee: StructConstructionCallee<'_>,
        structure_type: CheckedTypeTerm,
        written_arguments: &ValidatedWrittenArguments,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        let Some(TypeData::Struct(structure_data)) = self.types.data(structure_type.type_id())
        else {
            panic!("memberwise construction requires a selected nominal struct type")
        };
        let structure = structure_data.structure();
        let signature = match self
            .instantiate_struct_signature(Some(inference_root), structure_type)
        {
            Ok(signature) => signature,
            Err(AppliedNominalInstantiationError::Capability(reason)) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "generic struct application cannot be instantiated here yet",
                        Label::new(callee.span, reason.to_string()),
                    ),
                );
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(expression.span(), self.types.error()),
                ));
            }
            Err(AppliedNominalInstantiationError::Invariant(reason)) => {
                panic!(
                        "memberwise construction violated checked struct instantiation invariants: {reason}"
                    )
            }
        };
        let constructor = signature.constructor().clone();
        let visibility = self
            .structs
            .memberwise_constructor_visibility(
                structure,
                &IndexedDeclarationAvailability::new(&self.declarations),
            )
            .expect("a looked-up struct has a complete local definition");
        match visibility {
            MemberwiseConstructorVisibility::Visible(visible) => {
                assert_eq!(
                    visible,
                    constructor.constructor(),
                    "constructor visibility returns the signature's owner-derived identity",
                );
            }
            MemberwiseConstructorVisibility::Blocked(blocker) => {
                self.diagnose_hidden_memberwise_constructor(
                    inference_root,
                    callee.span,
                    structure,
                    blocker,
                );
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(expression.span(), constructor.result_type()),
                ));
            }
        }

        let matchable_parameters = constructor
            .parameters()
            .iter()
            .enumerate()
            .map(|(ordinal, parameter)| {
                MatchableParameter::new(
                    ordinal,
                    Some(parameter.required_external_label()),
                    ParameterProvision::Required,
                )
            })
            .collect::<Vec<_>>();
        let argument_match = match match_arguments(
            &matchable_parameters,
            written_arguments,
            ArgumentNotation::ExplicitLabels,
        ) {
            Ok(argument_match) => argument_match,
            Err(failure) => {
                self.diagnose_memberwise_constructor_argument_mismatch(
                    inference_root,
                    expression,
                    callee.spelling,
                    structure,
                    &constructor,
                    failure,
                );
                return PrecheckedExpression::Checked(HIRExpression::Error(
                    HIRErrorExpression::new(expression.span(), constructor.result_type()),
                ));
            }
        };
        assert!(
            argument_match.omitted_parameter_ordinals().is_empty(),
            "memberwise constructor parameters are all required",
        );
        assert!(
            argument_match
                .parameter_ordinals()
                .iter()
                .copied()
                .enumerate()
                .all(|(written_ordinal, parameter_ordinal)| {
                    written_ordinal == parameter_ordinal
                }),
            "required ordered field labels make source, declaration, and evaluation order equal",
        );

        let mut initializers = (0..constructor.parameters().len())
            .map(|_| None)
            .collect::<Vec<Option<HIRStructFieldInitializer>>>();
        for (argument, parameter_ordinal) in expression
            .arguments()
            .iter()
            .zip(argument_match.parameter_ordinals())
        {
            let parameter = &constructor.parameters()[*parameter_ordinal];
            let annotation_span = self
                .structs
                .field(parameter.field())
                .expect("a constructor parameter retains its indexed stored field")
                .annotation_span();
            let value = self
                .fully_check_expression_with_secondary_label(
                    inference_root,
                    argument.expression(),
                    parameter.checked_type(),
                    environment,
                    Label::new(annotation_span, "stored field type declared here"),
                )
                .into_subexpression(self, inference_root);
            let initializer = HIRStructFieldInitializer {
                field: parameter.field(),
                value,
            };
            assert!(
                initializers[*parameter_ordinal]
                    .replace(initializer)
                    .is_none(),
                "argument matching initializes each nominal field at most once",
            );
        }
        let initializers = initializers
            .into_iter()
            .map(|initializer| {
                initializer.expect("a successful all-required match initializes every field")
            })
            .collect();

        PrecheckedExpression::Checked(HIRExpression::StructConstruction(Box::new(
            HIRStructConstructionExpression::new(
                &self.structs,
                &self.types,
                expression.span(),
                callee.spelling.to_owned(),
                callee.span,
                &constructor,
                initializers,
            ),
        )))
    }

    /// Diagnoses a constructor suppressed by its complete visibility contract.
    ///
    /// An invisible stored field suppresses the candidate without disclosing
    /// that field's spelling or source location to the client.
    ///
    fn diagnose_hidden_memberwise_constructor(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        callee_span: Span,
        structure: StructID,
        blocker: MemberwiseConstructorVisibilityBlocker,
    ) {
        let definition = self
            .structs
            .definition(structure)
            .expect("a visibility blocker names a local struct definition");
        let mut diagnostic = Diagnostic::new(
            Severity::Error,
            format!(
                "memberwise constructor for `{}` is not visible here",
                definition.name()
            ),
            Label::new(
                callee_span,
                "this type cannot be constructed from the current use site",
            ),
        );
        diagnostic = match blocker {
            MemberwiseConstructorVisibilityBlocker::OwningStruct {
                structure: blocked, ..
            } => {
                assert_eq!(blocked, structure);
                diagnostic.with_secondary_label(Label::new(
                    definition.name_span(),
                    "the owning struct is not visible",
                ))
            }
            MemberwiseConstructorVisibilityBlocker::StoredField { field, .. } => {
                self.structs
                    .field(field)
                    .expect("a constructor visibility blocker names a local field");
                diagnostic
            }
        };
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }

    /// Translates pure memberwise matching failures into constructor diagnostics.
    ///
    /// Arity failures name the nominal operation rather than an imaginary
    /// function. Label failures preserve the matcher's token-level primary
    /// span and add the relevant stored-field declaration whenever one exists.
    ///
    fn diagnose_memberwise_constructor_argument_mismatch(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &CallExpressionSyntax,
        callee_spelling: &str,
        structure: StructID,
        signature: &MemberwiseConstructorSignature,
        failure: ArgumentMatchFailure,
    ) {
        let definition = self
            .structs
            .definition(structure)
            .expect("a checked constructor has a local indexed definition");
        let constructor_spelling = callee_spelling;
        let expected = signature.parameters().len();
        let provided = expression.arguments().len();
        let expected_noun = if expected == 1 {
            "argument"
        } else {
            "arguments"
        };
        let provided_verb = if provided == 1 { "was" } else { "were" };

        let (mut diagnostic, evidence_field) = match &failure {
            ArgumentMatchFailure::TooFewArguments {
                first_missing_parameter_ordinal,
            } => (
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "memberwise constructor `{}` expects {expected} {expected_noun}, but {provided} {provided_verb} provided",
                        constructor_spelling,
                    ),
                    Label::new(
                        expression.right_parenthesis().span(),
                        "construction is missing required fields",
                    ),
                ),
                Some(signature.parameters()[*first_missing_parameter_ordinal].field()),
            ),
            ArgumentMatchFailure::TooManyArguments {
                first_excess_argument_span,
            } => (
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "memberwise constructor `{}` expects {expected} {expected_noun}, but {provided} {provided_verb} provided",
                        constructor_spelling,
                    ),
                    Label::new(*first_excess_argument_span, "no stored field accepts this argument"),
                ),
                None,
            ),
            ArgumentMatchFailure::MissingLabel {
                parameter_ordinal, ..
            } => (
                focused_argument_label_mismatch_diagnostic(&failure),
                Some(signature.parameters()[*parameter_ordinal].field()),
            ),
            ArgumentMatchFailure::UnexpectedLabel {
                blocking_parameter_ordinal,
                ..
            } => (
                focused_argument_label_mismatch_diagnostic(&failure),
                blocking_parameter_ordinal
                    .map(|ordinal| signature.parameters()[ordinal].field()),
            ),
            ArgumentMatchFailure::OutOfOrderLabel {
                blocking_parameter_ordinal,
                ..
            } => (
                focused_argument_label_mismatch_diagnostic(&failure),
                blocking_parameter_ordinal.map(|ordinal| signature.parameters()[ordinal].field()),
            ),
            ArgumentMatchFailure::MissingInoutMarker {
                parameter_ordinal, ..
            }
            | ArgumentMatchFailure::UnexpectedInoutMarker {
                parameter_ordinal, ..
            } => (
                focused_argument_label_mismatch_diagnostic(&failure),
                Some(signature.parameters()[*parameter_ordinal].field()),
            ),
        };
        if let Some(field) = evidence_field {
            let field = self
                .structs
                .field(field)
                .expect("constructor signature fields resolve in their nominal owner");
            diagnostic = diagnostic.with_secondary_label(Label::new(
                field.name_span(),
                "required stored field declared here",
            ));
        } else {
            diagnostic = diagnostic
                .with_secondary_label(Label::new(definition.name_span(), "struct declared here"));
        }
        self.emit_inference_diagnostic(inference_root, diagnostic);
    }
}
