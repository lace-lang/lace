//! Declaration-directed association of flat infix sequences.
//!
//! Parsing deliberately retains symbolic infix expressions as alternating
//! operands and operator tokens. The parser cannot associate that sequence:
//! precedence belongs to provider-visible declarations, and those declarations
//! form a partial order rather than a parser-owned numeric table. This module
//! performs the intervening semantic step. It resolves every occurrence to an
//! exact [`OperatorDeclarationID`] and then turns the flat syntax into an
//! untyped binary tree.
//!
//! Association precedes contextual checking and overload selection. Its input
//! therefore contains no expected type, callable inventory, or inference
//! state, and its output contains no checked call. This dependency boundary is
//! what prevents a type-valid alternative tree from changing the meaning
//! selected by declared precedence.
//!
//! Compile-time generic arguments use the same provider-visible association and
//! ordinary callable selection for their currently supported infix form. Only
//! the exact validated standard-add function may subsequently authorize
//! compile-time integer addition; association itself confers no intrinsic
//! authority on an operator spelling.
//!
//! The implementation uses an operator-precedence stack. Operators on that
//! stack have already been compared as actual neighbors, and every operator to
//! the right of another stacked operator must reduce first. The top can
//! consequently reduce as soon as it outranks the next source occurrence.
//! Each occurrence is shifted once and reduced once, giving linear time and
//! space after the metadata store's constant-time precedence comparison.

use lace_diagnostics::{Diagnostic, Label, Severity};
use lace_source::Span;
use lace_syntax::{
    ExpressionSyntax, InfixOperatorSequenceExpressionSyntax, OperatorFixity, SyntaxToken,
};

use crate::{
    OperatorDeclarationID, OperatorMetadataStore, PrecedenceAssociativity, PrecedenceComparison,
    PrecedenceGroupID, ProviderVisibilityContext,
};

/// One operand or declaration-associated application in an infix tree.
///
/// Operand nodes borrow the original postfix syntax without checking it.
/// Application nodes retain the exact metadata and source occurrence selected
/// before the later expression-elaboration phase examines operand types.
///
#[derive(Debug)]
pub(crate) enum AssociatedInfixExpression<'syntax> {
    /// One original postfix operand, including an independently grouped expression.
    Operand(&'syntax ExpressionSyntax),
    /// One declared operator applied to its associated left and right subtrees.
    Application(Box<AssociatedInfixApplication<'syntax>>),
}

impl<'syntax> AssociatedInfixExpression<'syntax> {
    /// Returns the complete source extent represented by this subtree.
    ///
    pub(crate) fn span(&self) -> Span {
        match self {
            Self::Operand(syntax) => syntax.span(),
            Self::Application(application) => application.span(),
        }
    }

    /// Returns the original operand syntax when this is a leaf.
    ///
    pub(crate) fn operand_syntax(&self) -> Option<&'syntax ExpressionSyntax> {
        match self {
            Self::Operand(syntax) => Some(*syntax),
            Self::Application(_) => None,
        }
    }

    /// Returns the associated application when this is an interior node.
    ///
    pub(crate) fn application(&self) -> Option<&AssociatedInfixApplication<'syntax>> {
        match self {
            Self::Operand(_) => None,
            Self::Application(application) => Some(application),
        }
    }
}

/// One untyped application selected solely from operator metadata.
///
/// The application preserves both semantic and source identity. Later
/// elaboration uses `operator` together with the unchanged provider-visibility
/// context to obtain the exact callable inventory. Diagnostics and checked
/// call-site data use the original spelling and token span. `span` covers both
/// associated operands and the operator between them.
///
#[derive(Debug)]
pub(crate) struct AssociatedInfixApplication<'syntax> {
    span: Span,
    operator: OperatorDeclarationID,
    operator_spelling: &'syntax str,
    operator_span: Span,
    left: AssociatedInfixExpression<'syntax>,
    right: AssociatedInfixExpression<'syntax>,
}

impl<'syntax> AssociatedInfixApplication<'syntax> {
    /// Returns the source extent from the left subtree through the right subtree.
    ///
    pub(crate) fn span(&self) -> Span {
        self.span
    }

    /// Returns the exact visible operator declaration selected for this occurrence.
    ///
    pub(crate) fn operator(&self) -> OperatorDeclarationID {
        self.operator
    }

    /// Returns the symbolic source spelling retained for diagnostics and HIR.
    ///
    pub(crate) fn operator_spelling(&self) -> &str {
        self.operator_spelling
    }

    /// Returns the exact source extent of the operator token.
    ///
    pub(crate) fn operator_span(&self) -> Span {
        self.operator_span
    }

    /// Returns the associated left operand.
    ///
    pub(crate) fn left(&self) -> &AssociatedInfixExpression<'syntax> {
        &self.left
    }

    /// Returns the associated right operand.
    ///
    pub(crate) fn right(&self) -> &AssociatedInfixExpression<'syntax> {
        &self.right
    }
}

/// Source diagnostics that prevented one flat sequence from acquiring a tree.
///
/// Unknown declarations are collected for every occurrence before reduction
/// starts. A precedence conflict contributes one diagnostic for the first
/// left-to-right neighbor pair whose relation is required. The absence of a
/// partial tree prevents later overload checking from cascading from either
/// failure form.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct InfixAssociationFailure {
    diagnostics: Box<[Diagnostic]>,
}

impl InfixAssociationFailure {
    /// Returns every diagnostic owned by the failed association.
    ///
    #[cfg(test)]
    pub(crate) fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// Transfers the diagnostics to the enclosing semantic-checking phase.
    ///
    pub(crate) fn into_diagnostics(self) -> Box<[Diagnostic]> {
        self.diagnostics
    }

    /// Constructs a failure whose diagnostics have already been ordered by source use.
    ///
    fn new(diagnostics: impl Into<Box<[Diagnostic]>>) -> Self {
        let diagnostics = diagnostics.into();
        assert!(
            !diagnostics.is_empty(),
            "a failed infix association must explain at least one source error"
        );

        Self { diagnostics }
    }

    /// Constructs the single-error result of a required neighboring comparison.
    ///
    fn from_relation_diagnostic(diagnostic: Diagnostic) -> Self {
        Self::new(vec![diagnostic])
    }
}

/// Associates one flat infix sequence using exact visible metadata.
///
/// Resolution is deliberately all-or-nothing: every occurrence first resolves
/// the exact `(infix, spelling)` key in `visibility`'s module closure. If any key is absent, the
/// function reports all absent occurrences and performs no reduction. A
/// successful result contains only source operands and exact operator
/// identities; it does not inspect or select ordinary callable declarations.
///
/// Identity lookup failures after an ID has been obtained from `metadata` are
/// compiler invariant violations. Invalid declarations have already prevented
/// metadata sealing and must never be converted into use-site source errors.
///
pub(crate) fn associate_infix_operator_sequence<'syntax>(
    metadata: &OperatorMetadataStore,
    visibility: ProviderVisibilityContext,
    sequence: &'syntax InfixOperatorSequenceExpressionSyntax,
) -> Result<AssociatedInfixExpression<'syntax>, InfixAssociationFailure> {
    let operators = resolve_operator_occurrences(metadata, visibility, sequence)?;
    let operands = sequence.operands();
    assert_eq!(
        operators.len() + 1,
        operands.len(),
        "a flat infix CST must alternate operators with one additional operand"
    );

    // The two stacks retain the unconsumed frontier of the processed source
    // prefix. Expression fragments cover contiguous ranges, and there is
    // always one more fragment than stacked operators. For each neighboring
    // operator pair already on the stack, the right occurrence must reduce
    // before the left occurrence. This makes the top the only possible local
    // reduction while an incoming occurrence is being considered.
    //
    let mut expression_stack = Vec::with_capacity(operands.len());
    let mut operator_stack = Vec::with_capacity(operators.len());
    expression_stack.push(AssociatedInfixExpression::Operand(&operands[0]));

    for (incoming, right_operand) in operators.into_iter().zip(&operands[1..]) {
        while let Some(stacked) = operator_stack.last() {
            match decide_neighboring_order(metadata, visibility, stacked, &incoming) {
                Ok(NeighboringOrder::ReduceLeft) => {
                    reduce_stack_top(&mut expression_stack, &mut operator_stack);
                }
                Ok(NeighboringOrder::ShiftRight) => break,
                Err(diagnostic) => {
                    return Err(InfixAssociationFailure::from_relation_diagnostic(
                        *diagnostic,
                    ));
                }
            }
        }

        operator_stack.push(incoming);
        expression_stack.push(AssociatedInfixExpression::Operand(right_operand));
    }

    // Every operator remaining on the stack was shifted because it must reduce
    // before its left neighbor. With no incoming right neighbor, the top is
    // therefore reducible. Popping to exhaustion creates exactly one tree and
    // proves termination: every source operator is shifted once and reduced
    // once, while each comparison either triggers a reduction or advances the
    // input.
    //
    while !operator_stack.is_empty() {
        reduce_stack_top(&mut expression_stack, &mut operator_stack);
    }

    assert_eq!(
        expression_stack.len(),
        1,
        "reducing a valid nonempty infix sequence leaves one expression"
    );
    Ok(expression_stack
        .pop()
        .expect("the association stack retains its one completed tree"))
}

/// Operator facts needed while occurrences compete as neighbors.
///
/// The exact declaration survives into the output tree. The group is cached
/// only for constant-time neighboring comparisons, and the token remains the
/// single source of spelling and occurrence provenance.
///
struct ResolvedOperatorOccurrence<'syntax> {
    declaration: OperatorDeclarationID,
    precedence_group: PrecedenceGroupID,
    token: &'syntax SyntaxToken,
}

/// Resolves every source occurrence before association can make a tree.
///
/// Collecting unknown occurrences in one pass gives each miss its own precise
/// label while suppressing precedence diagnostics whose neighboring relation
/// would depend on metadata that does not exist.
///
fn resolve_operator_occurrences<'syntax>(
    metadata: &OperatorMetadataStore,
    visibility: ProviderVisibilityContext,
    sequence: &'syntax InfixOperatorSequenceExpressionSyntax,
) -> Result<Vec<ResolvedOperatorOccurrence<'syntax>>, InfixAssociationFailure> {
    let mut resolved = Vec::with_capacity(sequence.operators().len());
    let mut diagnostics = Vec::new();

    for token in sequence.operators() {
        let declaration = metadata
            .operator_declared(
                visibility.module_closure(),
                OperatorFixity::Infix,
                token.text(),
            )
            .expect("the requested closure belongs to this sealed operator metadata store");
        let Some(declaration) = declaration else {
            diagnostics.push(Diagnostic::new(
                Severity::Error,
                format!("unknown infix operator `{}`", token.text()),
                Label::new(
                    token.span(),
                    "no visible infix operator declaration has this exact spelling",
                ),
            ));
            continue;
        };

        let precedence_group = metadata
            .operator(declaration)
            .expect("an operator returned by this store must resolve in the same store")
            .precedence_group()
            .expect("every sealed infix operator must identify one precedence group");
        metadata
            .precedence_group(precedence_group)
            .expect("an infix operator's sealed precedence group must resolve");

        resolved.push(ResolvedOperatorOccurrence {
            declaration,
            precedence_group,
            token,
        });
    }

    if diagnostics.is_empty() {
        Ok(resolved)
    } else {
        Err(InfixAssociationFailure::new(diagnostics))
    }
}

/// Relative reduction choice for two current neighboring occurrences.
///
enum NeighboringOrder {
    /// The earlier occurrence binds first and can reduce now.
    ReduceLeft,
    /// The later occurrence binds first and must be shifted.
    ShiftRight,
}

/// Chooses which of two neighboring occurrences must reduce first.
///
/// Strict precedence supplies the answer directly. Equal identities consult
/// their one shared associativity declaration. Incomparability and `none`
/// associativity are source ambiguities rather than invitations to use source
/// order, spelling, or future type evidence as a tie-breaker.
///
fn decide_neighboring_order(
    metadata: &OperatorMetadataStore,
    visibility: ProviderVisibilityContext,
    left: &ResolvedOperatorOccurrence<'_>,
    right: &ResolvedOperatorOccurrence<'_>,
) -> Result<NeighboringOrder, Box<Diagnostic>> {
    let comparison = metadata
        .compare_precedence(
            visibility.module_closure(),
            left.precedence_group,
            right.precedence_group,
        )
        .expect("resolved operator groups belong to this sealed metadata store");

    match comparison {
        PrecedenceComparison::Higher => Ok(NeighboringOrder::ReduceLeft),
        PrecedenceComparison::Lower => Ok(NeighboringOrder::ShiftRight),
        PrecedenceComparison::Equal => {
            let group = metadata
                .precedence_group(left.precedence_group)
                .expect("an equal resolved precedence identity must remain in the store");
            match group.associativity() {
                PrecedenceAssociativity::Left => Ok(NeighboringOrder::ReduceLeft),
                PrecedenceAssociativity::Right => Ok(NeighboringOrder::ShiftRight),
                PrecedenceAssociativity::None => Err(Box::new(Diagnostic::new(
                    Severity::Error,
                    format!("precedence group `{}` is non-associative", group.name()),
                    Label::new(
                        right.token.span(),
                        "this neighboring occurrence requires explicit association",
                    ),
                )
                .with_secondary_label(Label::new(
                    left.token.span(),
                    "this earlier occurrence belongs to the same precedence group",
                ))
                .with_note("parenthesize either operation to state the intended association"))),
            }
        }
        PrecedenceComparison::Incomparable => Err(Box::new(Diagnostic::new(
            Severity::Error,
            format!(
                "operators `{}` and `{}` have incomparable precedence",
                left.token.text(),
                right.token.text()
            ),
            Label::new(
                right.token.span(),
                "this occurrence has no declared order relative to its left neighbor",
            ),
        )
        .with_secondary_label(Label::new(
            left.token.span(),
            "this is the earlier neighboring occurrence",
        ))
        .with_note(
            "parenthesize either operation or declare a relation between their precedence groups",
        ))),
    }
}

/// Reduces the operator at the top of the association frontier.
///
/// The stack invariant proves that this occurrence has no tighter remaining
/// neighbor. Replacing its two adjacent fragments with their application keeps
/// the source frontier alternating and exposes only the next comparison that
/// the partial order actually requires.
///
fn reduce_stack_top<'syntax>(
    expressions: &mut Vec<AssociatedInfixExpression<'syntax>>,
    operators: &mut Vec<ResolvedOperatorOccurrence<'syntax>>,
) {
    assert_eq!(
        expressions.len(),
        operators.len() + 1,
        "an association frontier has one more expression than operator"
    );

    let right = expressions
        .pop()
        .expect("a reducible operator retains its right expression");
    let left = expressions
        .pop()
        .expect("a reducible operator retains its left expression");
    let operator = operators
        .pop()
        .expect("stack reduction requires one operator occurrence");
    let span = span_covering(left.span(), right.span());

    expressions.push(AssociatedInfixExpression::Application(Box::new(
        AssociatedInfixApplication {
            span,
            operator: operator.declaration,
            operator_spelling: operator.token.text(),
            operator_span: operator.token.span(),
            left,
            right,
        },
    )));
}

/// Returns the source interval covering two ordered expression fragments.
///
fn span_covering(left: Span, right: Span) -> Span {
    assert_eq!(
        left.source_id(),
        right.source_id(),
        "one infix application cannot cross source files"
    );
    assert!(
        left.end() <= right.start(),
        "an infix application's left fragment must precede its right fragment"
    );

    Span::new(left.source_id(), left.start(), right.end())
        .expect("ordered same-source expression fragments form a valid span")
}

#[cfg(test)]
mod tests {
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};
    use lace_syntax::{DeclarationSyntax, ExpressionSyntax, ModuleSyntax, OperatorFixity};

    use super::*;
    use crate::CheckedProgram;

    enum NestedSide {
        Left,
        Right,
    }

    #[test]
    fn transitive_precedence_retains_exact_tree_identities_and_spans() {
        let checked = checked_metadata(
            "precedence High { higher_than: Middle }\n\
             precedence Middle { higher_than: Low }\n\
             precedence Low {}\n\
             infix operator ^^ : High\n\
             infix operator %% : Low\n",
        );
        let visibility = primary_visibility(&checked);
        let metadata = checked.operator_metadata();
        let module = parse_module("alias Result = a %% b ^^ c\n");
        let sequence = only_infix_sequence(&module);
        let [low_token, high_token] = sequence.operators() else {
            panic!("the fixture should contain two operator occurrences");
        };

        let associated = associate_infix_operator_sequence(metadata, visibility, sequence)
            .expect("transitive precedence should determine one tree");
        let low = operator_identity(metadata, visibility, "%%");
        let high = operator_identity(metadata, visibility, "^^");
        let root = associated
            .application()
            .expect("the lower operator should be the tree root");

        assert_eq!(root.operator(), low);
        assert_eq!(root.operator_spelling(), "%%");
        assert_eq!(root.operator_span(), low_token.span());
        assert_eq!(root.span(), sequence.span());
        assert!(std::ptr::eq(
            root.left()
                .operand_syntax()
                .expect("the root's left child should remain the first operand"),
            &sequence.operands()[0]
        ));

        let tighter = root
            .right()
            .application()
            .expect("the transitively higher occurrence should reduce first");
        assert_eq!(tighter.operator(), high);
        assert_eq!(tighter.operator_span(), high_token.span());
        assert_eq!(
            tighter.span(),
            span_covering(sequence.operands()[1].span(), sequence.operands()[2].span())
        );
    }

    #[test]
    fn equal_groups_follow_left_and_right_associativity() {
        for (associativity, root_spelling, nested_side) in [
            ("left", "%%", NestedSide::Left),
            ("right", "^^", NestedSide::Right),
        ] {
            let checked = checked_metadata(&format!(
                "precedence Chain {{ associativity: {associativity} }}\n\
                 infix operator ^^ : Chain\n\
                 infix operator %% : Chain\n"
            ));
            let visibility = primary_visibility(&checked);
            let metadata = checked.operator_metadata();
            let module = parse_module("alias Result = a ^^ b %% c\n");
            let sequence = only_infix_sequence(&module);
            let associated = associate_infix_operator_sequence(metadata, visibility, sequence)
                .expect("declared associativity should determine one tree");
            let root = associated
                .application()
                .expect("the chain should associate");

            assert_eq!(root.operator_spelling(), root_spelling);
            match nested_side {
                NestedSide::Left => assert_eq!(
                    root.left()
                        .application()
                        .expect("left associativity should nest on the left")
                        .operator_spelling(),
                    "^^"
                ),
                NestedSide::Right => assert_eq!(
                    root.right()
                        .application()
                        .expect("right associativity should nest on the right")
                        .operator_spelling(),
                    "%%"
                ),
            }
        }
    }

    #[test]
    fn incomparable_high_sides_never_compete_across_their_lower_neighbor() {
        let checked = checked_metadata(
            "precedence A { higher_than: B }\n\
             precedence B {}\n\
             precedence C { higher_than: B }\n\
             infix operator ^^ : A\n\
             infix operator %% : B\n\
             infix operator &&& : C\n",
        );
        let visibility = primary_visibility(&checked);
        let metadata = checked.operator_metadata();
        let module = parse_module("alias Result = a ^^ b %% c &&& d\n");
        let sequence = only_infix_sequence(&module);
        let associated = associate_infix_operator_sequence(metadata, visibility, sequence)
            .expect("independent high-side reductions should commute");
        let root = associated
            .application()
            .expect("the chain should associate");

        assert_eq!(root.operator_spelling(), "%%");
        assert_eq!(
            root.left()
                .application()
                .expect("the left high side should reduce independently")
                .operator_spelling(),
            "^^"
        );
        assert_eq!(
            root.right()
                .application()
                .expect("the right high side should reduce independently")
                .operator_spelling(),
            "&&&"
        );
    }

    #[test]
    fn reduction_diagnoses_incomparable_operators_only_after_they_become_neighbors() {
        let checked = checked_metadata(
            "precedence Left {}\n\
             precedence Peak { higher_than: Left, Right }\n\
             precedence Right {}\n\
             infix operator ^^ : Left\n\
             infix operator %% : Peak\n\
             infix operator &&& : Right\n",
        );
        let visibility = primary_visibility(&checked);
        let metadata = checked.operator_metadata();
        let module = parse_module("alias Result = a ^^ b %% c &&& d\n");
        let sequence = only_infix_sequence(&module);
        let [left, _, right] = sequence.operators() else {
            panic!("the fixture should contain three operator occurrences");
        };
        let failure = associate_infix_operator_sequence(metadata, visibility, sequence)
            .expect_err("reducing the peak should expose the incomparable outer pair");
        let [diagnostic] = failure.diagnostics() else {
            panic!("one required incomparable comparison should produce one diagnostic");
        };

        assert_eq!(
            diagnostic.message(),
            "operators `^^` and `&&&` have incomparable precedence"
        );
        assert_eq!(diagnostic.primary().span(), right.span());
        let [earlier] = diagnostic.secondary_labels() else {
            panic!("the later primary occurrence should retain its earlier neighbor");
        };
        assert_eq!(earlier.span(), left.span());
    }

    #[test]
    fn unknown_occurrences_are_collected_before_any_reduction() {
        let checked = checked_metadata(
            "precedence Known {}\n\
             infix operator ^^ : Known\n",
        );
        let visibility = primary_visibility(&checked);
        let metadata = checked.operator_metadata();
        let module = parse_module("alias Result = a %% b &&& c\n");
        let sequence = only_infix_sequence(&module);
        let failure = associate_infix_operator_sequence(metadata, visibility, sequence)
            .expect_err("both absent exact keys should diagnose before association");

        assert_eq!(
            failure
                .diagnostics()
                .iter()
                .map(Diagnostic::message)
                .collect::<Vec<_>>(),
            [
                "unknown infix operator `%%`",
                "unknown infix operator `&&&`"
            ]
        );
        assert!(failure
            .diagnostics()
            .iter()
            .all(|diagnostic| diagnostic.secondary_labels().is_empty()));
    }

    fn operator_identity(
        metadata: &OperatorMetadataStore,
        visibility: ProviderVisibilityContext,
        spelling: &str,
    ) -> OperatorDeclarationID {
        metadata
            .operator_declared(visibility.module_closure(), OperatorFixity::Infix, spelling)
            .expect("the fixture closure should belong to its metadata store")
            .expect("the fixture should declare the requested operator")
    }

    fn only_infix_sequence(module: &ModuleSyntax) -> &InfixOperatorSequenceExpressionSyntax {
        let [DeclarationSyntax::Alias(alias)] = module.declarations() else {
            panic!("the expression fixture should contain one alias");
        };
        let ExpressionSyntax::InfixOperatorSequence(sequence) = alias.value() else {
            panic!("the alias value should remain one flat infix sequence");
        };

        sequence
    }

    fn checked_metadata(text: &str) -> CheckedProgram {
        let mut sources = SourceManager::new();
        let kernel = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            crate::EMBEDDED_KERNEL_SOURCE_NAME,
            crate::EMBEDDED_KERNEL_SOURCE,
        )
        .expect("the standard kernel should parse before the metadata fixture");
        let module = lace_frontend_test_support::parse_plain_module(
            &mut sources,
            "operator-association-unit.lace",
            text,
        )
        .expect("the metadata fixture should parse in the kernel source manager");
        crate::check_module(
            crate::KernelSyntaxInput::new(kernel.module()),
            module.module(),
        )
        .unwrap_or_else(|error| {
            panic!(
                "operator metadata fixture should check: {:?}",
                error
                    .diagnostics()
                    .iter()
                    .map(Diagnostic::message)
                    .collect::<Vec<_>>()
            )
        })
    }

    fn primary_visibility(checked: &CheckedProgram) -> ProviderVisibilityContext {
        checked
            .provider_visibility_context(checked.module_scope())
            .expect("the primary module scope owns one provider closure")
    }

    fn parse_module(text: &str) -> ModuleSyntax {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("operator-association-unit.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the complete fixture should form one source span");
        let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("fixture should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

        lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("fixture should parse")
    }
}
