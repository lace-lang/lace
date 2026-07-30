//! Semantic elaboration of direct payload-free enum-case construction.
//!
//! A case operation is neither a lexical declaration nor a first-class
//! function. `Direction.North()` resolves the visible owner-local case and
//! produces the owning nominal enum directly. The checked HIR therefore keeps
//! only stable case identity, source extent, and result type; source spelling
//! remains recoverable from the program-owned enum store for diagnostics and
//! dumps.

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{ExpressionSyntax, MemberAccessExpressionSyntax};

use super::{
    declaration_visibility::IndexedDeclarationAvailability, solver::ActiveInferenceRoot,
    CheckedTypeTerm, DeclContentKind, DeclRef, EnumCaseID, EnumID, FunctionBodyEnvironment,
    HIRCallAuthorization, HIRErrorExpression, HIRExpression, NameLookup, PrecheckedExpression,
    SemanticChecker, TypeData,
};

/// HIR for one direct payload-free enum-case construction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIREnumCaseConstructionExpression {
    span: Span,
    case: EnumCaseID,
    checked_type: CheckedTypeTerm,
}

impl HIREnumCaseConstructionExpression {
    fn new(
        checker: &SemanticChecker<'_>,
        span: Span,
        case: EnumCaseID,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        checker
            .enums
            .case(case)
            .expect("checked enum construction selects a local case");
        assert!(
            matches!(
                checker.types.data(checked_type.type_id()),
                Some(TypeData::Enum(data)) if data.enum_id() == case.owner()
            ),
            "enum-case construction produces exactly its owner's nominal type"
        );
        Self {
            span,
            case,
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

    /// Returns the nominal enum type produced by this construction.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

#[derive(Clone, Copy)]
struct ResolvedEnumMember {
    enumeration: EnumID,
    declaration: DeclRef,
}

impl SemanticChecker<'_> {
    /// Intercepts `Enum.Case()` before qualified module-call resolution.
    pub(super) fn precheck_enum_case_construction(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        expression: &lace_syntax::CallExpressionSyntax,
        member: &MemberAccessExpressionSyntax,
        authorization: HIRCallAuthorization,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<PrecheckedExpression> {
        let selected = self.resolve_direct_enum_member(member, environment)?;
        let Some(case) = self.visible_enum_case(inference_root, member, selected.enumeration)
        else {
            return Some(self.error_expression(expression.span()));
        };
        if !expression.arguments().is_empty() {
            let provided = expression.arguments().len();
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    format!(
                        "payload-free enum case `{}.{}` expects 0 arguments, but {provided} {} provided",
                        self.enums
                            .definition(selected.enumeration)
                            .expect("a resolved enum owner has a complete definition")
                            .name(),
                        member.member().text(),
                        if provided == 1 { "was" } else { "were" },
                    ),
                    Label::new(
                        expression.span(),
                        "payload-free case construction does not accept arguments",
                    ),
                ),
            );
            return Some(self.error_expression(expression.span()));
        }
        if let HIRCallAuthorization::ExplicitUnsafe { marker_span } = authorization {
            self.emit_inference_diagnostic(
                inference_root,
                Diagnostic::new(
                    Severity::Error,
                    "redundant `unsafe` marker on enum case construction",
                    Label::new(marker_span, "payload-free enum case construction is safe"),
                ),
            );
            return Some(self.error_expression(expression.span()));
        }

        let checked_type = self
            .types
            .enum_type_for_declaration(selected.enumeration, selected.declaration)
            .expect("an indexed enum declaration retains its canonical type");
        Some(PrecheckedExpression::Checked(
            HIRExpression::EnumCaseConstruction(HIREnumCaseConstructionExpression::new(
                self,
                expression.span(),
                case,
                checked_type,
            )),
        ))
    }

    /// Intercepts bare `Enum.Case` before value-member projection.
    pub(super) fn precheck_bare_enum_case_access(
        &mut self,
        inference_root: &ActiveInferenceRoot,
        member: &MemberAccessExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<PrecheckedExpression> {
        let selected = self.resolve_direct_enum_member(member, environment)?;
        if self
            .visible_enum_case(inference_root, member, selected.enumeration)
            .is_none()
        {
            return Some(self.error_expression(member.span()));
        }
        self.emit_inference_diagnostic(
            inference_root,
            Diagnostic::new(
                Severity::Error,
                "enum case construction requires a direct call",
                Label::new(member.span(), "write `()` after this enum case"),
            ),
        );
        Some(self.error_expression(member.span()))
    }

    fn resolve_direct_enum_member(
        &self,
        member: &MemberAccessExpressionSyntax,
        environment: &FunctionBodyEnvironment<'_>,
    ) -> Option<ResolvedEnumMember> {
        let ExpressionSyntax::Identifier(base) = member.base().unparenthesized() else {
            return None;
        };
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
        let DeclContentKind::Enum(enumeration) = self
            .declarations
            .content(candidate.declaration().content())?
            .kind()
        else {
            return None;
        };
        Some(ResolvedEnumMember {
            enumeration: enumeration.enum_id(),
            declaration: candidate.declaration(),
        })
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
