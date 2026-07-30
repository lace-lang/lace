//! Checked semantic elaboration of named member projection.
//!
//! Member access begins by checking its base exactly once. A base that already
//! designates a place stays a place and gains one exact owner-qualified field
//! edge. A value base instead forms a dedicated projection expression. This
//! split preserves local root/path/capability evidence for assignment without
//! ever pretending that a call result or other temporary is writable storage.
//!
//! Named lookup is an ordered dispatcher. The structural Array chapter first
//! gets the opportunity to claim `count`; it retains value evaluation or place
//! designation without manufacturing an aggregate read. All remaining names
//! enter the nominal, visibility-aware field tier. The base's canonical
//! `TypeData::Struct` identity selects one struct store, and the written member
//! selects one visible `FieldID` within that owner. The checked signature is
//! then joined by that exact identity to obtain the result type; spelling and
//! structural shape never substitute for identity.

use lace_diagnostics::{format_diagnostic_display, Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{ExpressionSyntax, MemberAccessExpressionSyntax};

use super::nominal_instantiation::AppliedNominalInstantiationError;
use super::{
    arrays::ArrayCountMemberResolution, declaration_visibility::IndexedDeclarationAvailability,
    elaboration::PrecheckedExpression, solver::ActiveInferenceRoot, CheckedTypeTerm, FieldID,
    FunctionBodyEnvironment, HIRErrorExpression, HIRExpression, HIRStoredFieldPlaceProjection,
    SemanticChecker, StoredFieldMutability, StructStore, TypeData, TypeStore,
};

/// The exact checked facts selected for one stored-field edge.
///
/// This crate-private capability is produced only by nominal lookup joined with
/// the checked struct signature. HIR constructors consume it as one opaque
/// unit, so no caller can assemble a projection from a spelling, ordinal,
/// independently chosen result type, or inconsistent mutability.
#[derive(Clone, Copy, Debug)]
pub(super) struct CheckedStoredFieldSelection {
    field: FieldID,
    base_type: CheckedTypeTerm,
    stored_type: CheckedTypeTerm,
    mutability: StoredFieldMutability,
}

impl CheckedStoredFieldSelection {
    /// Returns the selected owner-qualified field.
    pub(super) fn field(self) -> FieldID {
        self.field
    }

    /// Returns the exact nominal aggregate type consumed by the selection.
    pub(super) fn base_type(self) -> CheckedTypeTerm {
        self.base_type
    }

    /// Returns the checked data type stored by the selected field.
    pub(super) fn stored_type(self) -> CheckedTypeTerm {
        self.stored_type
    }

    /// Returns whether the selected field permits replacement.
    pub(super) fn mutability(self) -> StoredFieldMutability {
        self.mutability
    }
}

/// A value-producing projection from an already evaluated nominal aggregate.
///
/// This node is distinct from [`super::HIRPlaceReadExpression`]. Its base is a
/// value—such as a parameter, call result, or construction—and therefore never
/// gains place capabilities merely because the selected field has a data type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStoredFieldProjectionExpression {
    span: Span,
    member_span: Span,
    base: Box<HIRExpression>,
    field: FieldID,
    checked_type: CheckedTypeTerm,
}

impl HIRStoredFieldProjectionExpression {
    /// Forms value projection HIR from one exact checked field selection.
    fn new(
        types: &TypeStore,
        structs: &StructStore,
        span: Span,
        member_span: Span,
        base: HIRExpression,
        selection: CheckedStoredFieldSelection,
    ) -> Self {
        assert_eq!(
            base.checked_type(),
            selection.base_type,
            "a value projection consumes the selected field owner's exact base type",
        );
        assert!(
            matches!(
                types.data(selection.base_type.type_id()),
                Some(TypeData::Struct(data)) if data.structure() == selection.field.owner()
            ),
            "a value projection base has an application of its field owner's nominal type",
        );
        assert_eq!(
            structs
                .field(selection.field)
                .expect("a checked projection field resolves in its nominal store")
                .id(),
            selection.field,
            "a value projection retains exact owner-qualified field identity",
        );
        assert_eq!(
            span.source_id(),
            member_span.source_id(),
            "a value projection and its written member belong to one source",
        );
        assert!(
            span.start() <= member_span.start() && span.end() >= member_span.end(),
            "a value projection span covers its written member",
        );

        Self {
            span,
            member_span,
            base: Box::new(base),
            field: selection.field,
            checked_type: selection.stored_type,
        }
    }

    /// Returns the complete source extent of `base.member`.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact source extent of the written member token.
    pub fn member_span(&self) -> Span {
        self.member_span
    }

    /// Returns the aggregate value evaluated before the projection.
    pub fn base(&self) -> &HIRExpression {
        &self.base
    }

    /// Returns the exact owner-qualified stored field selected from the base.
    pub fn field(&self) -> FieldID {
        self.field
    }

    /// Returns the selected field's checked logical data type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Prechecks one named member through structural count then stored fields.
    ///
    /// Property fallback remains a separate normative member tier tracked by
    /// later implementation. Positional syntax is dispatched to structural tuple checking
    /// before this named-member operation is entered.
    pub(super) fn precheck_named_member_projection(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MemberAccessExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> PrecheckedExpression {
        assert!(
            !expression.member_is_positional(),
            "named-member checking consumes only identifier member syntax"
        );
        if let ExpressionSyntax::Identifier(base) = expression.base().unparenthesized() {
            let local_shadows = environment
                .resolve_active_local(base.name().text(), base.span())
                .is_some();
            if !local_shadows
                && self
                    .visible_module_namespace(environment.body_scope, base.name().text())
                    .is_some()
            {
                self.diagnose_unsupported_module_value_member_access(inference_root, expression);
                return self.error_named_member_projection(expression.span());
            }
        }
        let base = self.precheck_expression(inference_root, expression.base(), environment);
        if base.contains_error() {
            return self.error_named_member_projection(expression.span());
        }
        let base = if expression.member().text() == "count" {
            match self.precheck_array_count_member(inference_root, expression, base) {
                ArrayCountMemberResolution::Claimed(result) => return result,
                ArrayCountMemberResolution::ContinueNominal(base) => base,
            }
        } else {
            base
        };

        match base {
            PrecheckedExpression::Place(place) => {
                let Some(selection) =
                    self.select_stored_field(inference_root, expression, place.stored_type())
                else {
                    return self.error_named_member_projection(expression.span());
                };
                let projection = HIRStoredFieldPlaceProjection::new(
                    expression.span(),
                    expression.member().span(),
                    selection,
                );
                PrecheckedExpression::Place(place.project_stored_field(projection))
            }
            value => {
                // Projection supplies no expected type to its base. Synthesis
                // resolves default literals and deferred calls exactly once;
                // a still-contextual base remains owned by its synthesis root
                // and is never forced through `into_subexpression`, whose
                // contract requires a durable child.
                let value = self.synthesize_expression(inference_root, value);
                let Some(base_type) = value
                    .known_expression()
                    .filter(|base| !base.contains_error())
                    .map(HIRExpression::checked_type)
                else {
                    return self.error_named_member_projection(expression.span());
                };
                let Some(selection) =
                    self.select_stored_field(inference_root, expression, base_type)
                else {
                    return self.error_named_member_projection(expression.span());
                };
                let base = value.into_subexpression(self, inference_root);
                PrecheckedExpression::Checked(HIRExpression::StoredFieldProjection(Box::new(
                    HIRStoredFieldProjectionExpression::new(
                        &self.types,
                        &self.structs,
                        expression.span(),
                        expression.member().span(),
                        base,
                        selection,
                    ),
                )))
            }
        }
    }

    /// Resolves one named field and joins it to its checked signature by ID.
    fn select_stored_field(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &MemberAccessExpressionSyntax,
        base_type: CheckedTypeTerm,
    ) -> Option<CheckedStoredFieldSelection> {
        let Some(TypeData::Struct(structure_type)) = self.types.data(base_type.type_id()) else {
            let type_name = format_diagnostic_display(&self.types.display(base_type));
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "member access on non-struct values is not implemented yet",
                    Label::new(
                        expression.base().span(),
                        format!(
                            "this base has type `{type_name}`; only stored-field lookup on nominal structs is currently supported"
                        ),
                    ),
                ),
            );
            return None;
        };
        let structure = structure_type.structure();

        let definition = self
            .structs
            .definition(structure)
            .expect("a checked nominal base has one indexed struct definition");
        let selected = self
            .structs
            .visible_field_named(
                structure,
                expression.member().text(),
                &IndexedDeclarationAvailability::new(&self.declarations),
            )
            .expect("a checked nominal base belongs to the active struct store")
            .map(|field| (field.id(), field.mutability()));
        let Some((field, mutability)) = selected else {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "`{}` has no visible stored field `{}`",
                        definition.name(),
                        expression.member().text()
                    ),
                    Label::new(
                        expression.member().span(),
                        "no visible field with this name belongs to the nominal base type",
                    ),
                )
                .with_secondary_label(Label::new(
                    definition.name_span(),
                    "nominal struct declared here",
                )),
            );
            return None;
        };

        let signature = match self.instantiate_struct_signature(Some(inference_root), base_type) {
            Ok(signature) => signature,
            Err(AppliedNominalInstantiationError::Capability(reason)) => {
                self.emit_inference_diagnostic(
                    inference_root,
                    Diagnostic::new(
                        Severity::Error,
                        "generic struct field types cannot be instantiated here yet",
                        Label::new(expression.member().span(), reason.to_string()),
                    ),
                );
                return None;
            }
            Err(AppliedNominalInstantiationError::Invariant(reason)) => {
                panic!(
                    "stored-field projection violated checked struct instantiation invariants: {reason}"
                )
            }
        };
        let field_signature = signature
            .field(field)
            .expect("visible field identity resolves in its owner's checked signature");
        if field_signature.checked_type().contains_error() {
            return None;
        }
        Some(CheckedStoredFieldSelection {
            field,
            base_type,
            stored_type: field_signature.checked_type(),
            mutability,
        })
    }

    /// Produces typed error recovery after the owning projection diagnostic.
    fn error_named_member_projection(&self, span: Span) -> PrecheckedExpression {
        PrecheckedExpression::Checked(HIRExpression::Error(HIRErrorExpression::new(
            span,
            self.types.error(),
        )))
    }
}
