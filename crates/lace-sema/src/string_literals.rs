//! Canonical UTF-8 meaning for the initial plain string-literal subset.
//!
//! # Problem and boundary
//!
//! A source string literal and a string-valued foreign-metadata field use the
//! same Lace spelling. Decoding those spellings in their individual consumers
//! would create two escape grammars and, eventually, two definitions of the
//! bytes denoted by one piece of source. This module owns that shared semantic
//! boundary. It accepts one lexer-validated, double-quoted token spelling and
//! returns canonical UTF-8 code units plus enough relative source provenance to
//! diagnose policies on individual decoded code units.
//!
//! The decoder deliberately does not interpret C strings, normalize Unicode,
//! allocate a runtime representation, or decide whether a decoded value is
//! admissible in a particular metadata field. Consumers layer those policies
//! over the exact language-literal meaning established here.

use std::ops::Range;

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::{BytePosition, Span};

use crate::{
    core::{AuthenticatedCoreFunctionClaim, StructurallyValidatedCoreFunctionClaim},
    modules::{EnvironmentModuleRole, EnvironmentModuleSyntaxInput},
    CallableSignature, CheckedTypeTerm, CompilerOperation, CompilerOperationID, DeclRef,
    HIRExpression, ModuleID,
};

// ## Authenticated String Operations
//
// The Core source owns the vocabulary and signatures of String observations;
// the compiler owns their primitive semantics. A closed operation value joins
// those responsibilities only after the source claim has passed Core
// provenance, surface-shape, and canonical-signature authentication. Ordinary
// same-named functions therefore remain ordinary calls.

/// Closed meaning of one compiler-implemented `Core.String` observation.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum StringOperation {
    /// Observe the exact number of canonical UTF-8 code units.
    UTF8CodeUnitCount,
    /// Observe one checked canonical UTF-8 code unit by index.
    UTF8CodeUnitAt,
}

impl StringOperation {
    /// Complete operation inventory in stable compiler order.
    pub const ALL: [Self; 2] = [Self::UTF8CodeUnitCount, Self::UTF8CodeUnitAt];

    pub(crate) const fn index(self) -> usize {
        match self {
            Self::UTF8CodeUnitCount => 0,
            Self::UTF8CodeUnitAt => 1,
        }
    }

    /// Returns the exact Core claim role for this operation.
    pub const fn role_name(self) -> &'static str {
        match self {
            Self::UTF8CodeUnitCount => "utf8_code_unit_count",
            Self::UTF8CodeUnitAt => "utf8_code_unit",
        }
    }

    /// Returns the source declaration name fixed by this operation.
    pub const fn declaration_name(self) -> &'static str {
        match self {
            Self::UTF8CodeUnitCount => "utf8_code_unit_count",
            Self::UTF8CodeUnitAt => "utf8_code_unit",
        }
    }

    /// Returns the unambiguous reader-facing operation spelling.
    pub const fn qualified_name(self) -> &'static str {
        match self {
            Self::UTF8CodeUnitCount => "Core.utf8_code_unit_count",
            Self::UTF8CodeUnitAt => "Core.utf8_code_unit",
        }
    }

    pub(crate) fn for_role(role: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|operation| operation.role_name() == role)
    }
}

/// Program-owned identity of one authenticated String observation.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct StringOperationID {
    operation: StringOperation,
    compiler_operation: CompilerOperationID,
}

impl StringOperationID {
    pub(crate) fn new(operation: StringOperation, declaration: DeclRef) -> Self {
        Self {
            operation,
            compiler_operation: CompilerOperationID::new(
                CompilerOperation::String(operation),
                declaration,
            ),
        }
    }

    /// Returns the closed observation represented by this identity.
    pub const fn operation(self) -> StringOperation {
        self.operation
    }

    /// Returns the exact authenticated source declaration.
    pub const fn declaration(self) -> DeclRef {
        self.compiler_operation.declaration()
    }

    /// Returns the shared bodyless-callable identity consumed by HIR.
    pub const fn compiler_operation(self) -> CompilerOperationID {
        self.compiler_operation
    }
}

/// Canonical checked contract for one authenticated String observation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedStringOperation {
    id: StringOperationID,
    module: ModuleID,
    declaration_span: Span,
    name_span: Span,
    signature_span: Span,
    signature: CallableSignature,
}

impl CheckedStringOperation {
    pub(crate) fn new(
        id: StringOperationID,
        module: ModuleID,
        declaration_span: Span,
        name_span: Span,
        signature_span: Span,
        signature: CallableSignature,
    ) -> Self {
        Self {
            id,
            module,
            declaration_span,
            name_span,
            signature_span,
            signature,
        }
    }

    /// Returns the exact program-owned observation identity.
    pub const fn id(&self) -> StringOperationID {
        self.id
    }

    /// Returns the compiler-selected Core module that owns the declaration.
    pub const fn module(&self) -> ModuleID {
        self.module
    }

    /// Returns the complete source declaration extent.
    pub const fn declaration_span(&self) -> Span {
        self.declaration_span
    }

    /// Returns the exact declared operation name extent.
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source callable-signature extent.
    pub const fn signature_span(&self) -> Span {
        self.signature_span
    }

    /// Returns the canonical callable contract used by ordinary calls.
    pub const fn signature(&self) -> &CallableSignature {
        &self.signature
    }
}

/// Complete authenticated String-operation knowledge for one checked program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedStringOperationRegistry {
    operations: [Option<CheckedStringOperation>; StringOperation::ALL.len()],
}

/// One structurally admitted Core function claimed by the String family.
#[derive(Clone, Copy)]
pub(crate) struct StructurallyValidatedCoreStringOperationClaim<'syntax> {
    operation: StringOperation,
    function: StructurallyValidatedCoreFunctionClaim<'syntax>,
}

impl<'syntax> StructurallyValidatedCoreStringOperationClaim<'syntax> {
    pub(crate) const fn operation(self) -> StringOperation {
        self.operation
    }

    pub(crate) fn module(self) -> ModuleID {
        self.function.module()
    }

    pub(crate) fn declaration(self) -> &'syntax lace_syntax::CoreFunctionDeclarationSyntax {
        self.function.declaration()
    }

    pub(crate) fn authenticate_signature(
        self,
        signature: CallableSignature,
    ) -> AuthenticatedCoreStringOperationClaim<'syntax> {
        AuthenticatedCoreStringOperationClaim {
            operation: self.operation,
            function: self.function.authenticate_signature(signature),
        }
    }
}

/// Complete Core String-operation evidence authorized for declaration binding.
#[derive(Clone)]
pub(crate) struct AuthenticatedCoreStringOperationClaim<'syntax> {
    operation: StringOperation,
    function: AuthenticatedCoreFunctionClaim<'syntax>,
}

impl<'syntax> AuthenticatedCoreStringOperationClaim<'syntax> {
    pub(crate) fn module(&self) -> ModuleID {
        self.function.module()
    }

    pub(crate) fn code_block_index(&self) -> usize {
        self.function.code_block_index()
    }

    pub(crate) fn declaration(&self) -> &'syntax lace_syntax::CoreFunctionDeclarationSyntax {
        self.function.declaration()
    }

    pub(crate) fn signature(&self) -> &CallableSignature {
        self.function.signature()
    }

    pub(crate) fn operation_id(&self, declaration: DeclRef) -> StringOperationID {
        StringOperationID::new(self.operation, declaration)
    }
}

/// Claims and structurally validates the complete Core String operation family.
///
/// The function-claim collector has already proved Core provenance. This pass
/// fixes role, declaration name, arity, external labels, and explicit type
/// slots while leaving canonical type identity to post-index authentication.
pub(crate) fn validate_core_string_operation_claims<'syntax>(
    environment_modules: &'syntax [EnvironmentModuleSyntaxInput<'syntax>],
    functions: Vec<StructurallyValidatedCoreFunctionClaim<'syntax>>,
) -> (
    Vec<StructurallyValidatedCoreStringOperationClaim<'syntax>>,
    Vec<StructurallyValidatedCoreFunctionClaim<'syntax>>,
    Vec<Diagnostic>,
) {
    let Some(environment) = environment_modules
        .iter()
        .find(|module| module.role() == EnvironmentModuleRole::Core)
    else {
        assert!(functions.is_empty());
        return (Vec::new(), Vec::new(), Vec::new());
    };
    let mut first_claims = [None; StringOperation::ALL.len()];
    let mut claims = Vec::new();
    let mut remainder = Vec::new();
    let mut diagnostics = Vec::new();

    for function in functions {
        let declaration = function.declaration();
        let role_name = declaration.prefix().role().text();
        let Some(operation) = StringOperation::for_role(role_name) else {
            remainder.push(function);
            continue;
        };
        let first = &mut first_claims[operation.index()];
        if let Some(first_span) = first.replace(declaration.span()) {
            diagnostics.push(
                Diagnostic::new(
                    Severity::Error,
                    format!("duplicate Core String operation role `{role_name}`"),
                    Label::new(declaration.span(), "this role was already claimed"),
                )
                .with_secondary_label(Label::new(first_span, "the first claim is here")),
            );
            continue;
        }

        if validate_string_operation_shape(operation, declaration, &mut diagnostics) {
            claims.push(StructurallyValidatedCoreStringOperationClaim {
                operation,
                function,
            });
        }
    }

    let component_span = environment
        .module()
        .chunks()
        .first()
        .expect("an activated Core module has at least one source chunk")
        .module()
        .span();
    for operation in StringOperation::ALL {
        if first_claims[operation.index()].is_none() {
            diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "Core component is missing String operation role `{}`",
                    operation.role_name()
                ),
                Label::new(
                    component_span,
                    format!(
                        "declare the authenticated bodyless `{}` operation",
                        operation.qualified_name()
                    ),
                ),
            ));
        }
    }

    (claims, remainder, diagnostics)
}

/// Validates syntax that must remain obvious before type resolution begins.
fn validate_string_operation_shape(
    operation: StringOperation,
    declaration: &lace_syntax::CoreFunctionDeclarationSyntax,
    diagnostics: &mut Vec<Diagnostic>,
) -> bool {
    let signature = declaration.signature();
    let expected_labels: &[&str] = match operation {
        StringOperation::UTF8CodeUnitCount => &["of"],
        StringOperation::UTF8CodeUnitAt => &["of", "at"],
    };
    let mut valid = true;

    if signature.name().text() != operation.declaration_name() {
        valid = false;
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!(
                "Core String operation role `{}` must declare `{}`",
                operation.role_name(),
                operation.declaration_name()
            ),
            Label::new(
                signature.name().span(),
                format!("expected `{}` for this role", operation.declaration_name()),
            ),
        ));
    }
    let parameters = signature.parameters().parameters();
    if parameters.len() != expected_labels.len() {
        diagnostics.push(Diagnostic::new(
            Severity::Error,
            format!(
                "Core String operation `{}` requires exactly {} parameter{}",
                operation.qualified_name(),
                expected_labels.len(),
                if expected_labels.len() == 1 { "" } else { "s" },
            ),
            Label::new(
                signature.parameters().span(),
                "declare the exact labeled String observation parameters",
            ),
        ));
        return false;
    }
    for (parameter, expected_label) in parameters.iter().zip(expected_labels) {
        let actual_label = parameter.external_label().map(|label| label.text());
        if actual_label != Some(*expected_label) || parameter.type_expression().is_none() {
            valid = false;
            diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!(
                    "Core String operation `{}` requires an explicitly typed `{expected_label}` parameter",
                    operation.qualified_name(),
                ),
                Label::new(
                    parameter.span(),
                    format!("use external label `{expected_label}` and retain the type annotation"),
                ),
            ));
        }
    }
    valid
}

impl CheckedStringOperationRegistry {
    pub(crate) fn empty() -> Self {
        Self {
            operations: std::array::from_fn(|_| None),
        }
    }

    pub(crate) fn insert(&mut self, operation: CheckedStringOperation) {
        let index = operation.id().operation().index();
        assert!(
            self.operations[index].replace(operation).is_none(),
            "one authenticated String operation is published once",
        );
    }

    pub(crate) fn assert_complete(&self, string_is_active: bool) {
        assert!(
            self.operations
                .iter()
                .all(|operation| operation.is_some() == string_is_active),
            "String operations are complete exactly when Core.String is active",
        );
    }

    /// Returns one authenticated String operation by closed meaning.
    pub fn operation(&self, operation: StringOperation) -> Option<&CheckedStringOperation> {
        self.operations[operation.index()].as_ref()
    }

    /// Iterates authenticated operations in stable compiler order.
    pub fn operations(&self) -> impl Iterator<Item = &CheckedStringOperation> {
        self.operations.iter().filter_map(Option::as_ref)
    }
}

// ## Checked HIR Contract
//
// Literal HIR is length-bearing value evidence, not a pointer to source or
// static storage. The explicit byte count and per-scalar provenance remain
// alongside the decoded payload so later operations and lowering do not reopen
// syntax. Construction stays inside this module and, once Core authentication
// is available, requires the one canonical `Core.String` checked type.

/// One checked immutable `Core.String` literal value.
///
/// `utf8_code_unit_count` equals `utf8_code_units.len()`. The explicit field is
/// intentional: it is the length carried by String value semantics and later
/// lowering, not a terminator search or source-text property. Provenance entries
/// partition the code units by decoded Unicode scalar in source order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStringLiteralExpression {
    span: Span,
    utf8_code_units: Box<[u8]>,
    utf8_code_unit_count: usize,
    scalar_provenance: Box<[HIRStringScalarProvenance]>,
    checked_type: CheckedTypeTerm,
}

impl HIRStringLiteralExpression {
    /// Seals decoded literal meaning under the authenticated String identity.
    fn from_decoded(
        span: Span,
        decoded: DecodedStringLiteral,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        let utf8_code_unit_count = decoded.utf8_code_units.len();
        let scalar_provenance = decoded
            .source_segments
            .iter()
            .map(|segment| HIRStringScalarProvenance {
                utf8_code_unit_range: segment.decoded_range.clone(),
                source_span: absolute_literal_subspan(span, &segment.source_range),
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();
        Self {
            span,
            utf8_code_units: decoded.utf8_code_units,
            utf8_code_unit_count,
            scalar_provenance,
            checked_type,
        }
    }

    /// Returns the complete source extent of the literal token.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact canonical UTF-8 bytes, including any embedded NUL.
    pub fn utf8_code_units(&self) -> &[u8] {
        &self.utf8_code_units
    }

    /// Returns the length-bearing String value's exact UTF-8 code-unit count.
    pub fn utf8_code_unit_count(&self) -> usize {
        self.utf8_code_unit_count
    }

    /// Returns source origin for every decoded scalar in source order.
    pub fn scalar_provenance(&self) -> &[HIRStringScalarProvenance] {
        &self.scalar_provenance
    }

    /// Returns the source construct that produced one UTF-8 code unit.
    pub fn source_span_for_code_unit(&self, index: usize) -> Option<Span> {
        self.scalar_provenance
            .iter()
            .find(|origin| origin.utf8_code_unit_range.contains(&index))
            .map(|origin| origin.source_span)
    }

    /// Returns the exact authenticated `Core.String` type.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Source origin of one decoded Unicode scalar in String HIR.
///
/// A raw scalar maps to its written code points. An escaped scalar maps to its
/// complete escape, while `utf8_code_unit_range` covers the one-to-four
/// canonical UTF-8 bytes emitted for that scalar.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStringScalarProvenance {
    utf8_code_unit_range: Range<usize>,
    source_span: Span,
}

impl HIRStringScalarProvenance {
    /// Returns the half-open UTF-8 code-unit range produced by this scalar.
    pub fn utf8_code_unit_range(&self) -> Range<usize> {
        self.utf8_code_unit_range.clone()
    }

    /// Returns the raw scalar or complete escape spelling in source.
    pub fn source_span(&self) -> Span {
        self.source_span
    }
}

/// Runtime obligation retained after checking `utf8_code_unit(of:at:)`.
///
/// There is deliberately no known-out-of-bounds case: an index proven invalid
/// on every reachable execution is a source error and cannot enter checked
/// HIR. `RuntimeGuardRequired` instead preserves the valid dynamic operation's
/// trap contract for later lowering.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HIRStringBoundsEvidence {
    /// Semantic checking proved a known literal index in range.
    KnownInBounds,
    /// The operation must trap unless `0 <= index < runtime byte count`.
    RuntimeGuardRequired,
}

/// Checked evaluation of `Core.utf8_code_unit_count(of:)`.
///
/// The operand remains explicit even when it is a literal. Observing a count
/// never grants permission to erase evaluation of a more general String
/// expression in later phases.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStringCodeUnitCountExpression {
    span: Span,
    operation: StringOperationID,
    operand: Box<HIRExpression>,
    checked_type: CheckedTypeTerm,
}

impl HIRStringCodeUnitCountExpression {
    pub(crate) fn new(
        span: Span,
        operation: StringOperationID,
        operand: HIRExpression,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            span,
            operation,
            operand: Box::new(operand),
            checked_type,
        }
    }

    /// Returns the complete source call extent.
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact authenticated Core operation invoked by source.
    pub const fn operation(&self) -> StringOperationID {
        self.operation
    }

    /// Returns the String expression evaluated before its count is observed.
    pub fn operand(&self) -> &HIRExpression {
        &self.operand
    }

    /// Returns Lace's target-selected `Int` result type.
    pub const fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Checked evaluation of `Core.utf8_code_unit(of:at:)`.
///
/// Semantic checking rejects every index it can prove invalid. The retained
/// bounds evidence tells lowering whether this particular call is already
/// proven safe or needs the operation's dynamic precondition trap.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HIRStringCodeUnitExpression {
    span: Span,
    operation: StringOperationID,
    operand: Box<HIRExpression>,
    index: Box<HIRExpression>,
    bounds_evidence: HIRStringBoundsEvidence,
    checked_type: CheckedTypeTerm,
}

impl HIRStringCodeUnitExpression {
    pub(crate) fn new(
        span: Span,
        operation: StringOperationID,
        operand: HIRExpression,
        index: HIRExpression,
        bounds_evidence: HIRStringBoundsEvidence,
        checked_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            span,
            operation,
            operand: Box::new(operand),
            index: Box::new(index),
            bounds_evidence,
            checked_type,
        }
    }

    /// Returns the complete source call extent.
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact authenticated Core operation invoked by source.
    pub const fn operation(&self) -> StringOperationID {
        self.operation
    }

    /// Returns the String expression evaluated before the index.
    pub fn operand(&self) -> &HIRExpression {
        &self.operand
    }

    /// Returns the checked target-selected `Int` index expression.
    pub fn index(&self) -> &HIRExpression {
        &self.index
    }

    /// Returns the proof or dynamic trap obligation selected by checking.
    pub const fn bounds_evidence(&self) -> HIRStringBoundsEvidence {
        self.bounds_evidence
    }

    /// Returns the authenticated `Core.Byte` result type.
    pub const fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// Canonical UTF-8 meaning of one plain string-literal token.
///
/// Each source segment records the whole source construct that produced one
/// Unicode scalar. A raw scalar maps to its own spelling; an escape maps to the
/// complete escape. This representation lets a consumer identify, for example,
/// the source of a decoded NUL without reverse-engineering escape spelling.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct DecodedStringLiteral {
    utf8_code_units: Box<[u8]>,
    source_segments: Box<[DecodedSourceSegment]>,
}

impl DecodedStringLiteral {
    /// Returns the exact decoded UTF-8 code units without normalization.
    pub(crate) fn utf8_code_units(&self) -> &[u8] {
        &self.utf8_code_units
    }

    /// Returns the exact decoded scalar sequence as UTF-8 text.
    pub(crate) fn as_str(&self) -> &str {
        std::str::from_utf8(&self.utf8_code_units)
            .expect("the string-literal decoder emits only Unicode scalar values")
    }

    /// Transfers ownership of the exact decoded UTF-8 code units.
    pub(crate) fn into_utf8_code_units(self) -> Box<[u8]> {
        self.utf8_code_units
    }

    /// Finds the source construct that produced the first matching code unit.
    ///
    /// The initial foreign-symbol contract uses this operation to diagnose a
    /// NUL byte at `\0`, `\u{0}`, or a raw scalar precisely. General string HIR
    /// retains the complete segment map rather than deriving origins later.
    pub(crate) fn first_source_range_for_code_unit(&self, sought: u8) -> Option<Range<usize>> {
        let decoded_index = self
            .utf8_code_units
            .iter()
            .position(|code_unit| *code_unit == sought)?;
        self.source_segments
            .iter()
            .find(|segment| segment.decoded_range.contains(&decoded_index))
            .map(|segment| segment.source_range.clone())
    }
}

/// Publishes one decoded value only after the exact String type is known.
pub(super) fn materialize_string_literal(
    span: Span,
    decoded: DecodedStringLiteral,
    checked_type: CheckedTypeTerm,
) -> HIRExpression {
    HIRExpression::StringLiteral(HIRStringLiteralExpression::from_decoded(
        span,
        decoded,
        checked_type,
    ))
}

/// Correspondence between one decoded scalar and its source spelling.
#[derive(Clone, Debug, Eq, PartialEq)]
struct DecodedSourceSegment {
    decoded_range: Range<usize>,
    source_range: Range<usize>,
}

/// Failure to decode one source string-literal spelling.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StringLiteralDecodeError {
    source_range: Range<usize>,
    kind: StringLiteralDecodeErrorKind,
}

impl StringLiteralDecodeError {
    fn new(source_range: Range<usize>, kind: StringLiteralDecodeErrorKind) -> Self {
        Self { source_range, kind }
    }

    /// Returns the byte range relative to the opening quote.
    pub(crate) fn relative_start(&self) -> usize {
        self.source_range.start
    }

    /// Returns the exclusive end of the byte range relative to the opening quote.
    pub(crate) fn relative_end(&self) -> usize {
        self.source_range.end
    }

    /// Returns the stable source-facing explanation of this malformed spelling.
    pub(crate) fn message(&self) -> &'static str {
        match self.kind {
            StringLiteralDecodeErrorKind::IncompleteEscape => {
                "incomplete escape sequence in string literal"
            }
            StringLiteralDecodeErrorKind::UnknownEscape => "unknown escape in string literal",
            StringLiteralDecodeErrorKind::UnsupportedInterpolation => {
                "string interpolation is not implemented"
            }
            StringLiteralDecodeErrorKind::UnicodeMissingOpeningBrace => {
                "Unicode escape must use `\\u{...}` form"
            }
            StringLiteralDecodeErrorKind::UnicodeNonHexadecimalDigit => {
                "Unicode escape contains a non-hexadecimal digit"
            }
            StringLiteralDecodeErrorKind::UnicodeMissingClosingBrace => {
                "Unicode escape is missing its closing `}`"
            }
            StringLiteralDecodeErrorKind::UnicodeEmpty => "Unicode escape cannot be empty",
            StringLiteralDecodeErrorKind::UnicodeTooManyDigits => {
                "Unicode escape may contain at most six hexadecimal digits"
            }
            StringLiteralDecodeErrorKind::UnicodeAboveMaximum => "Unicode escape is above U+10FFFF",
            StringLiteralDecodeErrorKind::UnicodeNotScalar => {
                "Unicode escape does not denote a scalar value"
            }
            StringLiteralDecodeErrorKind::UnsupportedMultiline => {
                "multiline string literals are not implemented"
            }
            StringLiteralDecodeErrorKind::RawLineBreak => "plain string literals cannot span lines",
        }
    }
}

/// Closed set of reasons why a token cannot denote an initial-subset string.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StringLiteralDecodeErrorKind {
    IncompleteEscape,
    UnknownEscape,
    UnsupportedInterpolation,
    UnicodeMissingOpeningBrace,
    UnicodeNonHexadecimalDigit,
    UnicodeMissingClosingBrace,
    UnicodeEmpty,
    UnicodeTooManyDigits,
    UnicodeAboveMaximum,
    UnicodeNotScalar,
    UnsupportedMultiline,
    RawLineBreak,
}

/// Decodes one lexer-validated, double-quoted Lace string token.
///
/// Offsets include the opening quote. The accepted escape vocabulary is
/// intentionally closed: `\\`, `\"`, `\'`, `\n`, `\r`, `\t`, `\0`, and a
/// one-to-six-digit `\u{...}` Unicode scalar escape. Raw Unicode scalars pass
/// through unchanged, so canonically equivalent source text remains observably
/// distinct when its UTF-8 code units differ.
pub(crate) fn decode_string_literal(
    spelling: &str,
) -> Result<DecodedStringLiteral, StringLiteralDecodeError> {
    debug_assert!(
        spelling.starts_with('"') && spelling.ends_with('"'),
        "semantic string decoding receives a complete quoted lexer token"
    );

    if spelling.starts_with("\"\"\"") {
        return Err(StringLiteralDecodeError::new(
            0..3,
            StringLiteralDecodeErrorKind::UnsupportedMultiline,
        ));
    }

    let content_end = spelling.len().saturating_sub(1);
    let mut cursor = 1;
    let mut utf8_code_units = Vec::new();
    let mut source_segments = Vec::new();

    while cursor < content_end {
        let character = spelling[cursor..content_end]
            .chars()
            .next()
            .expect("a cursor before the closing quote begins one source scalar");
        if character != '\\' {
            let source_start = cursor;
            cursor += character.len_utf8();
            if matches!(character, '\n' | '\r') {
                return Err(StringLiteralDecodeError::new(
                    source_start..cursor,
                    StringLiteralDecodeErrorKind::RawLineBreak,
                ));
            }
            push_decoded_scalar(
                character,
                source_start..cursor,
                &mut utf8_code_units,
                &mut source_segments,
            );
            continue;
        }

        let escape_start = cursor;
        cursor += 1;
        if cursor >= content_end {
            return Err(StringLiteralDecodeError::new(
                escape_start..cursor,
                StringLiteralDecodeErrorKind::IncompleteEscape,
            ));
        }
        let escape = spelling[cursor..content_end]
            .chars()
            .next()
            .expect("an escape introducer is followed by one source scalar");
        cursor += escape.len_utf8();
        let scalar = match escape {
            '\\' => '\\',
            '"' => '"',
            '\'' => '\'',
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            '0' => '\0',
            '(' => {
                return Err(StringLiteralDecodeError::new(
                    escape_start..cursor,
                    StringLiteralDecodeErrorKind::UnsupportedInterpolation,
                ));
            }
            'u' => {
                let (scalar, end) =
                    decode_unicode_escape(spelling, cursor, content_end, escape_start)?;
                cursor = end;
                scalar
            }
            _ => {
                return Err(StringLiteralDecodeError::new(
                    escape_start..cursor,
                    StringLiteralDecodeErrorKind::UnknownEscape,
                ));
            }
        };
        push_decoded_scalar(
            scalar,
            escape_start..cursor,
            &mut utf8_code_units,
            &mut source_segments,
        );
    }

    Ok(DecodedStringLiteral {
        utf8_code_units: utf8_code_units.into_boxed_slice(),
        source_segments: source_segments.into_boxed_slice(),
    })
}

/// Decodes the suffix of one `\u{...}` escape after its `u`.
fn decode_unicode_escape(
    spelling: &str,
    mut cursor: usize,
    content_end: usize,
    escape_start: usize,
) -> Result<(char, usize), StringLiteralDecodeError> {
    if cursor >= content_end || spelling.as_bytes()[cursor] != b'{' {
        return Err(StringLiteralDecodeError::new(
            escape_start..cursor,
            StringLiteralDecodeErrorKind::UnicodeMissingOpeningBrace,
        ));
    }
    cursor += 1;
    let digits_start = cursor;
    let mut digit_count = 0;

    while cursor < content_end && spelling.as_bytes()[cursor] != b'}' {
        let digit = spelling[cursor..content_end]
            .chars()
            .next()
            .expect("a Unicode escape cursor begins one source scalar");
        if !digit.is_ascii_hexdigit() {
            return Err(StringLiteralDecodeError::new(
                cursor..cursor + digit.len_utf8(),
                StringLiteralDecodeErrorKind::UnicodeNonHexadecimalDigit,
            ));
        }
        if digit_count == 6 {
            return Err(StringLiteralDecodeError::new(
                cursor..cursor + digit.len_utf8(),
                StringLiteralDecodeErrorKind::UnicodeTooManyDigits,
            ));
        }
        digit_count += 1;
        cursor += digit.len_utf8();
    }

    if cursor >= content_end {
        return Err(StringLiteralDecodeError::new(
            escape_start..cursor,
            StringLiteralDecodeErrorKind::UnicodeMissingClosingBrace,
        ));
    }
    if cursor == digits_start {
        return Err(StringLiteralDecodeError::new(
            escape_start..cursor + 1,
            StringLiteralDecodeErrorKind::UnicodeEmpty,
        ));
    }

    let scalar_value = u32::from_str_radix(&spelling[digits_start..cursor], 16)
        .expect("one to six validated hexadecimal digits fit in a u32");
    if scalar_value > 0x10_ffff {
        return Err(StringLiteralDecodeError::new(
            escape_start..cursor + 1,
            StringLiteralDecodeErrorKind::UnicodeAboveMaximum,
        ));
    }
    let Some(scalar) = char::from_u32(scalar_value) else {
        return Err(StringLiteralDecodeError::new(
            escape_start..cursor + 1,
            StringLiteralDecodeErrorKind::UnicodeNotScalar,
        ));
    };
    Ok((scalar, cursor + 1))
}

/// Appends one scalar and preserves the exact source construct that produced it.
fn push_decoded_scalar(
    scalar: char,
    source_range: Range<usize>,
    utf8_code_units: &mut Vec<u8>,
    source_segments: &mut Vec<DecodedSourceSegment>,
) {
    let decoded_start = utf8_code_units.len();
    let mut buffer = [0; 4];
    utf8_code_units.extend_from_slice(scalar.encode_utf8(&mut buffer).as_bytes());
    source_segments.push(DecodedSourceSegment {
        decoded_range: decoded_start..utf8_code_units.len(),
        source_range,
    });
}

/// Maps decoder-relative provenance into the literal token's source domain.
fn absolute_literal_subspan(literal: Span, relative: &Range<usize>) -> Span {
    Span::new(
        literal.source_id(),
        BytePosition::new(literal.start().offset() + relative.start),
        BytePosition::new(literal.start().offset() + relative.end),
    )
    .expect("decoder provenance remains inside one well-ordered literal token")
}

#[cfg(test)]
mod tests {
    use super::decode_string_literal;

    #[test]
    fn decoder_preserves_raw_utf8_and_decodes_the_closed_escape_set() {
        let decoded = decode_string_literal(r#""é\u{e9}\\\"\'\n\r\t\0""#)
            .expect("the documented escape vocabulary should decode");

        assert_eq!(decoded.as_str(), "éé\\\"'\n\r\t\0");
        assert_eq!(decoded.first_source_range_for_code_unit(0), Some(21..23));
    }

    #[test]
    fn decoder_does_not_normalize_canonically_equivalent_text() {
        let composed = decode_string_literal(r#""\u{e9}""#).expect("valid composed scalar");
        let decomposed =
            decode_string_literal(r#""\u{65}\u{301}""#).expect("valid decomposed scalars");

        assert_ne!(composed.utf8_code_units(), decomposed.utf8_code_units());
        assert_eq!(composed.as_str(), "é");
        assert_eq!(decomposed.as_str(), "e\u{301}");
    }

    #[test]
    fn decoder_rejects_every_malformed_unicode_class_and_future_string_form() {
        for spelling in [
            r#""\u12""#,
            r#""\u{é}""#,
            r#""\u{12""#,
            r#""\u{}""#,
            r#""\u{1234567}""#,
            r#""\u{110000}""#,
            r#""\u{d800}""#,
            r#""\(""#,
            r#""""future multiline""""#,
        ] {
            assert!(
                decode_string_literal(spelling).is_err(),
                "`{spelling}` should be outside the initial string subset"
            );
        }
    }
}
