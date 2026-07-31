//! Atomic semantic admission of source foreign-function declarations.
//!
//! Foreign declarations must join ordinary lookup while carrying linkage and
//! target-ABI evidence that ordinary functions do not have. Identity allocation
//! therefore cannot happen during the normal indexing pass: if one declaration
//! fails, publishing its healthy siblings would expose a partial namespace to
//! later semantic queries. This module owns the identity-free transaction from
//! discovery through surface, literal, linkage, signature, and namespace
//! validation. Only a fully validated batch is returned to the central checker,
//! which commits identities at its documented phase boundary.
//!
//! The durable checked representation lives in [`crate::foreign_functions`].
//! Keeping the construction algorithm here separates semantic evidence from
//! the staged procedure that establishes it.

use super::*;

/// One module-root foreign declaration withheld from ordinary lookup.
///
/// Discovery retains source provenance and reserves the occurrence, but no
/// declaration identity is allocated until the complete foreign batch has
/// passed target-aware checking.
#[derive(Clone, Copy)]
pub(super) struct IndexedForeignFunction<'syntax> {
    domain: DeclarationSyntaxDomain,
    module: ModuleID,
    declaration_scope: ScopeID,
    code_block_index: usize,
    syntax: &'syntax ForeignFunctionDeclarationSyntax,
}

/// Decoded but still identity-free linkage retained between batch stages.
struct DecodedForeignFunction<'syntax> {
    indexed: IndexedForeignFunction<'syntax>,
    calling_convention: string_literals::DecodedStringLiteral,
    symbol: string_literals::DecodedStringLiteral,
}

impl<'syntax> SemanticChecker<'syntax> {
    /// Validates every discovered foreign declaration without allocating identity.
    ///
    /// The stages are intentionally global. A failure in placement or surface
    /// shape prevents linkage work; a decoding failure prevents target claims;
    /// and no declaration is bound until all logical signatures, ABI evidence,
    /// imports, and same-name buckets are known to be healthy. This preserves a
    /// true batch transaction and prevents ordinary body checking from seeing a
    /// partial foreign namespace.
    pub(super) fn check_foreign_function_batch(
        &mut self,
    ) -> Result<Vec<foreign_functions::ValidatedForeignFunctionDraft>, ()> {
        if self.invalid_foreign_placement {
            return Err(());
        }
        if self.indexed_foreign_functions.is_empty() {
            return Ok(Vec::new());
        }

        let surface_checkpoint = self.diagnostics.len();
        for indexed in self.indexed_foreign_functions.clone() {
            self.validate_foreign_surface(indexed);
        }
        if self.diagnostics.len() != surface_checkpoint {
            return Err(());
        }

        let decoding_checkpoint = self.diagnostics.len();
        let mut decoded = Vec::with_capacity(self.indexed_foreign_functions.len());
        for indexed in self.indexed_foreign_functions.clone() {
            let linkage = indexed.syntax.linkage();
            let calling_convention = self.decode_foreign_metadata_literal(
                linkage.calling_convention_literal().text(),
                linkage.calling_convention_literal().span(),
            );
            let symbol = self.decode_foreign_metadata_literal(
                linkage.symbol_literal().text(),
                linkage.symbol_literal().span(),
            );
            if let (Some(calling_convention), Some(symbol)) = (calling_convention, symbol) {
                decoded.push(DecodedForeignFunction {
                    indexed,
                    calling_convention,
                    symbol,
                });
            }
        }
        if self.diagnostics.len() != decoding_checkpoint {
            return Err(());
        }

        let linkage_checkpoint = self.diagnostics.len();
        let mut linked = Vec::with_capacity(decoded.len());
        for decoded in decoded {
            let syntax = decoded.indexed.syntax;
            let linkage_syntax = syntax.linkage();
            match CheckedForeignLinkage::validate(
                self.target_description,
                decoded.calling_convention,
                decoded.symbol,
                linkage_syntax.span(),
                linkage_syntax.calling_convention_literal().span(),
                linkage_syntax.symbol_literal().span(),
            ) {
                Ok(linkage) => linked.push((decoded.indexed, linkage)),
                Err(error) => self.diagnose_foreign_linkage_validation_error(syntax, error),
            }
        }
        if self.diagnostics.len() != linkage_checkpoint {
            return Err(());
        }

        let signature_checkpoint = self.diagnostics.len();
        let mut drafts = Vec::with_capacity(linked.len());
        for (indexed, linkage) in linked {
            if let Some(draft) = self.check_foreign_signature(indexed, linkage) {
                drafts.push(draft);
            }
        }
        if self.diagnostics.len() != signature_checkpoint {
            return Err(());
        }

        let namespace_checkpoint = self.diagnostics.len();
        self.validate_identity_free_foreign_namespaces(&drafts);
        if self.diagnostics.len() != namespace_checkpoint {
            return Err(());
        }

        // Signature resolution is allowed to demand aliases and callable
        // signatures, but never the whole declaration namespace before this
        // batch changes it. The database intentionally has no invalidation
        // model, so make that sequencing invariant executable.
        for scope in drafts
            .iter()
            .map(|draft| draft.declaration_scope())
            .collect::<HashSet<_>>()
        {
            assert!(
                self.semantic_database
                    .record(SemanticQuery::RedeclarationValidation(scope))
                    .is_none(),
                "foreign preflight must not cache namespace validation before batch commit",
            );
        }

        Ok(drafts)
    }

    /// Rejects source shapes that cannot describe the initial foreign ABI subset.
    fn validate_foreign_surface(&mut self, indexed: IndexedForeignFunction<'syntax>) {
        let signature = indexed.syntax.signature();
        if let Some(generic_parameters) = signature.generic_parameters() {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "foreign function declarations cannot be generic",
                Label::new(
                    generic_parameters.span(),
                    "foreign symbols require one complete concrete signature",
                ),
            ));
        }
        if let Some(fixity) = signature.fixity_modifier() {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "foreign function declarations cannot declare operator fixity",
                Label::new(fixity.span(), "declare a named foreign callable instead"),
            ));
        }
        if let Some(where_clause) = signature.where_clause() {
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "foreign function declarations cannot have a `where` clause",
                Label::new(
                    where_clause.span(),
                    "foreign signatures cannot depend on generic constraints",
                ),
            ));
        }
        for parameter in signature.parameters().parameters() {
            if parameter.internal_name().text() == "this" {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "foreign function declarations cannot declare a `this` receiver",
                    Label::new(
                        parameter.internal_name().span(),
                        "foreign functions are module-level callables without receivers",
                    ),
                ));
            } else if parameter.annotation().is_none() {
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    "foreign function parameters must declare a type",
                    Label::new(
                        parameter.span(),
                        "write an explicit ABI-admissible parameter type",
                    ),
                ));
            }
        }
    }

    /// Decodes one source string into target-independent linkage metadata.
    fn decode_foreign_metadata_literal(
        &mut self,
        spelling: &str,
        literal_span: Span,
    ) -> Option<string_literals::DecodedStringLiteral> {
        match string_literals::decode_string_literal(spelling) {
            Ok(decoded) => Some(decoded),
            Err(error) => {
                let span = Self::foreign_literal_subspan(
                    literal_span,
                    error.relative_start(),
                    error.relative_end(),
                );
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    error.message(),
                    Label::new(
                        span,
                        "this escape cannot be decoded as static linkage metadata",
                    ),
                ));
                None
            }
        }
    }

    /// Maps an exact decoder byte range back into its source literal.
    fn foreign_literal_subspan(literal: Span, relative_start: usize, relative_end: usize) -> Span {
        Span::new(
            literal.source_id(),
            lace_source::BytePosition::new(literal.start().offset() + relative_start),
            lace_source::BytePosition::new(literal.start().offset() + relative_end),
        )
        .expect("metadata decoder ranges lie within their source literal")
    }

    /// Emits the source-facing form of a failed checked linkage contract.
    fn diagnose_foreign_linkage_validation_error(
        &mut self,
        syntax: &ForeignFunctionDeclarationSyntax,
        error: foreign_functions::ForeignLinkageValidationError,
    ) {
        let linkage = syntax.linkage();
        let (message, span, label) = match error {
            foreign_functions::ForeignLinkageValidationError::UnknownCallingConvention(name) => (
                format!(
                    "unknown foreign calling convention `{}`",
                    foreign_functions::escaped_metadata_text(&name),
                ),
                linkage.calling_convention_literal().span(),
                "the initial foreign boundary recognizes exactly `C`",
            ),
            foreign_functions::ForeignLinkageValidationError::UnsupportedCallingConvention {
                calling_convention,
            } => (
                format!(
                    "calling convention `{}` is not supported by the selected target",
                    calling_convention.name(),
                ),
                linkage.calling_convention_literal().span(),
                "the selected target publishes no audited C ABI evidence",
            ),
            foreign_functions::ForeignLinkageValidationError::EmptySymbol => (
                "foreign symbol cannot be empty".to_owned(),
                linkage.symbol_literal().span(),
                "provide the exact external linker symbol name",
            ),
            foreign_functions::ForeignLinkageValidationError::NulSymbol {
                relative_start,
                relative_end,
            } => (
                "foreign symbol cannot contain a NUL byte".to_owned(),
                Self::foreign_literal_subspan(
                    linkage.symbol_literal().span(),
                    relative_start,
                    relative_end,
                ),
                "a NUL byte cannot be part of a linker symbol",
            ),
        };
        self.emit_diagnostic(Diagnostic::new(
            Severity::Error,
            message,
            Label::new(span, label),
        ));
    }

    /// Checks one logical signature and seals its source/ABI correspondence.
    fn check_foreign_signature(
        &mut self,
        indexed: IndexedForeignFunction<'syntax>,
        linkage: CheckedForeignLinkage,
    ) -> Option<foreign_functions::ValidatedForeignFunctionDraft> {
        let syntax = indexed.syntax;
        let signature_syntax = syntax.signature();
        let diagnostic_count = self.diagnostics.len();
        let root = self
            .solver
            .begin_inference_root(
                &self.types,
                None,
                InferenceRootBoundary::Declaration(signature_syntax.span()),
            )
            .expect("foreign signature checking begins one inference root");
        let signature = self.check_callable_signature_syntax(
            &root,
            signature_syntax,
            CallableSignatureCheckingContext {
                inout_surface: CallableInoutSurface::ForeignFunction,
                signature_scope: indexed.declaration_scope,
                generic_parameters: &[],
                contextual_this_type: None,
                opaque_parameter_types: &[],
            },
        );
        let signature =
            self.finish_declaration_inference(root, Some(signature_syntax.span()), signature);
        if self.diagnostics.len() != diagnostic_count || signature.contains_error() {
            return None;
        }
        let mut direct_region_types_are_exact = true;
        for (source, logical) in signature_syntax
            .parameters()
            .parameters()
            .iter()
            .zip(signature.parameters())
        {
            let Some(kind) = self.types.foreign_byte_region_kind(logical.checked_type()) else {
                continue;
            };
            let type_expression = source
                .type_expression()
                .expect("foreign parameters require explicit types");
            let expected = self
                .target_facilities
                .byte_region_type(kind)
                .expect("an activated C component publishes every region type")
                .id()
                .declaration();
            if self.direct_type_declaration(type_expression, indexed.declaration_scope)
                != Some(expected)
            {
                direct_region_types_are_exact = false;
                self.emit_diagnostic(Diagnostic::new(
                    Severity::Error,
                    format!(
                        "foreign byte-region parameter must name `{}` directly",
                        kind.qualified_name(),
                    ),
                    Label::new(
                        type_expression.span(),
                        "aliases and reconstructed type expressions cannot grant capability authority",
                    ),
                ));
            }
        }
        if !direct_region_types_are_exact {
            return None;
        }

        let parameters = signature_syntax
            .parameters()
            .parameters()
            .iter()
            .zip(signature.parameters())
            .enumerate()
            .map(|(ordinal, (source, logical))| {
                let type_expression = source
                    .type_expression()
                    .expect("foreign surface validation requires parameter annotations");
                ForeignFunctionParameter::new(
                    ordinal,
                    source.external_label().map(|label| label.text().to_owned()),
                    source.internal_name().text().to_owned(),
                    source.span(),
                    source.external_label().map(|label| label.span()),
                    source.internal_name().span(),
                    type_expression.span(),
                    logical.checked_type(),
                )
            })
            .collect::<Vec<_>>();

        match foreign_functions::ValidatedForeignFunctionDraft::seal(
            indexed.domain,
            indexed.module,
            indexed.declaration_scope,
            indexed.code_block_index,
            syntax.span(),
            signature_syntax.name().text().to_owned(),
            signature_syntax.name().span(),
            signature_syntax.span(),
            syntax.terminator().span(),
            parameters,
            signature,
            linkage,
            &self.types,
        ) {
            Ok(draft) => Some(draft),
            Err(errors) => {
                for error in errors {
                    if error.failure() == foreign_functions::ForeignABITypeFailure::Poisoned {
                        continue;
                    }
                    let span = match error.position() {
                        foreign_functions::ForeignABITypePosition::Parameter(ordinal) => {
                            signature_syntax.parameters().parameters()[ordinal]
                                .type_expression()
                                .expect("foreign parameters have explicit types")
                                .span()
                        }
                        foreign_functions::ForeignABITypePosition::Result => signature_syntax
                            .return_type()
                            .map(|result| result.type_expression().span())
                            .unwrap_or_else(|| signature_syntax.span()),
                    };
                    let type_name =
                        format_diagnostic_display(&self.types.display(error.checked_type()));
                    self.emit_diagnostic(Diagnostic::new(
                        Severity::Error,
                        format!(
                            "type `{type_name}` is not admissible in a foreign function signature"
                        ),
                        Label::new(
                            span,
                            "use exact Unit or an authenticated C/POSIX object carrier",
                        ),
                    ));
                }
                None
            }
        }
    }

    /// Resolves a type annotation's declaration without following aliases.
    ///
    /// Ordinary type resolution canonicalizes aliases, which is desirable for
    /// nearly every Lace type. A byte-region annotation is instead a
    /// capability claim: only the exact compiler-authenticated declaration may
    /// authorize foreign transport. This deliberately shallow lookup accepts
    /// either an unqualified binding or one direct member of an already visible
    /// module namespace and returns the declaration selected before any alias
    /// expansion.
    fn direct_type_declaration(
        &self,
        expression: &ExpressionSyntax,
        starting_scope: ScopeID,
    ) -> Option<DeclRef> {
        match expression.unparenthesized() {
            ExpressionSyntax::Identifier(identifier) => {
                match self
                    .declarations
                    .lookup(starting_scope, identifier.name().text())
                {
                    NameLookup::Unique(candidate) => Some(candidate.declaration()),
                    NameLookup::NotFound | NameLookup::Overloaded(_) => None,
                }
            }
            ExpressionSyntax::MemberAccess(member) => {
                let ExpressionSyntax::Identifier(base) = member.base().unparenthesized() else {
                    return None;
                };
                let module = self.visible_module_namespace(starting_scope, base.name().text())?;
                match self.lookup_direct_module_member(module, member.member().text()) {
                    NameLookup::Unique(candidate) => Some(candidate.declaration()),
                    NameLookup::NotFound | NameLookup::Overloaded(_) => None,
                }
            }
            _ => None,
        }
    }

    /// Validates names whose bindings do not exist until batch commit.
    fn validate_identity_free_foreign_namespaces(
        &mut self,
        drafts: &[foreign_functions::ValidatedForeignFunctionDraft],
    ) {
        self.validate_foreign_import_namespace_collisions(drafts);
        self.validate_foreign_redeclarations(drafts);
    }

    /// Diagnoses imported module names that would be hidden by batch commit.
    fn validate_foreign_import_namespace_collisions(
        &mut self,
        drafts: &[foreign_functions::ValidatedForeignFunctionDraft],
    ) {
        let mut diagnosed = HashSet::new();
        for draft in drafts {
            let Some(edge) = self
                .module_imports
                .direct_imports(draft.module())
                .find(|edge| edge.module_name().as_str() == draft.name())
            else {
                continue;
            };
            if !diagnosed.insert((draft.module(), draft.name().to_owned())) {
                continue;
            }
            let message = format!(
                "module namespace `{}` conflicts with a declaration of the same name",
                draft.name(),
            );
            if let Some(module_name_span) =
                edge.provenances()
                    .iter()
                    .find_map(|provenance| match provenance {
                        CheckedModuleImportProvenance::Explicit {
                            module_name_span, ..
                        } => Some(*module_name_span),
                        CheckedModuleImportProvenance::Automatic { .. } => None,
                    })
            {
                self.emit_diagnostic(
                    Diagnostic::new(
                        Severity::Error,
                        message,
                        Label::new(
                            module_name_span,
                            "this import introduces the module namespace",
                        ),
                    )
                    .with_secondary_label(Label::new(
                        draft.name_span(),
                        "same-root declaration is here",
                    )),
                );
            } else {
                self.emit_diagnostic(
                    Diagnostic::new(
                        Severity::Error,
                        message,
                        Label::new(
                            draft.name_span(),
                            "this declaration conflicts with an automatically imported module",
                        ),
                    )
                    .with_note(
                        "the selected environment automatically imports this module into primary source",
                    ),
                );
            }
        }
    }

    /// Compares foreign drafts with existing and earlier foreign callables.
    fn validate_foreign_redeclarations(
        &mut self,
        drafts: &[foreign_functions::ValidatedForeignFunctionDraft],
    ) {
        let mut prior_foreign =
            HashMap::<(ScopeID, String), Vec<(DeclarationSignature, Span)>>::new();
        for draft in drafts {
            let key = (draft.declaration_scope(), draft.name().to_owned());
            let lookup = self
                .declarations
                .lookup_direct(draft.declaration_scope(), draft.name());
            let existing = match lookup {
                NameLookup::NotFound => Vec::new(),
                NameLookup::Unique(candidate) => vec![candidate],
                NameLookup::Overloaded(overloads) => overloads.candidates().to_vec(),
            };
            let candidate_signature = DeclarationSignature::Ordinary(draft.signature().clone());
            let mut diagnosed = false;
            for candidate in existing {
                let declaration = candidate.declaration();
                let Some(previous_signature) =
                    self.foreign_redeclaration_candidate_signature(declaration)
                else {
                    self.emit_foreign_duplicate_declaration(
                        draft,
                        self.diagnostic_name_span_for_declaration(declaration)
                            .expect("same-root source declarations retain name spans"),
                        false,
                    );
                    diagnosed = true;
                    break;
                };
                if previous_signature.equivalent_to(
                    &candidate_signature,
                    &self.types,
                    &self.protocols,
                ) {
                    self.emit_foreign_duplicate_declaration(
                        draft,
                        self.diagnostic_name_span_for_declaration(declaration)
                            .expect("same-root callable declarations retain name spans"),
                        true,
                    );
                    diagnosed = true;
                    break;
                }
            }
            if diagnosed {
                continue;
            }

            let same_name = prior_foreign.entry(key).or_default();
            if let Some((_, previous_span)) = same_name.iter().find(|(previous, _)| {
                previous.equivalent_to(&candidate_signature, &self.types, &self.protocols)
            }) {
                self.emit_foreign_duplicate_declaration(draft, *previous_span, true);
            } else {
                same_name.push((candidate_signature, draft.name_span()));
            }
        }
    }

    /// Derives the callable part of an existing same-name declaration.
    fn foreign_redeclaration_candidate_signature(
        &mut self,
        declaration: DeclRef,
    ) -> Option<DeclarationSignature> {
        let kind = self
            .declarations
            .content(declaration.content())?
            .kind()
            .clone();
        match kind {
            DeclContentKind::Function(_)
            | DeclContentKind::KernelIntrinsic(_)
            | DeclContentKind::CompilerOperation(_) => Some(DeclarationSignature::Ordinary(
                self.query_callable_signature(None, declaration),
            )),
            DeclContentKind::Generic(generic) => {
                if !matches!(
                    self.declarations
                        .content(generic.inner_content())
                        .map(DeclContent::kind),
                    Some(DeclContentKind::Function(_))
                ) {
                    return None;
                }
                let generic_signature = self.query_generic_signature(None, declaration);
                let callable =
                    self.query_callable_signature(None, generic_signature.inner_declaration());
                Some(DeclarationSignature::Generic {
                    generic: generic_signature,
                    callable,
                })
            }
            DeclContentKind::ForeignFunction(_)
            | DeclContentKind::Alias(_)
            | DeclContentKind::Struct(_)
            | DeclContentKind::Enum(_)
            | DeclContentKind::FunctionParameter(_)
            | DeclContentKind::GenericParameter(_)
            | DeclContentKind::Protocol(_)
            | DeclContentKind::FunctionRequirement(_)
            | DeclContentKind::FunctionRequirementParameter(_)
            | DeclContentKind::Implementation(_)
            | DeclContentKind::BuiltinType(_)
            | DeclContentKind::CoreScalarType(_)
            | DeclContentKind::CoreStringType(_)
            | DeclContentKind::CoreStructuralType(_)
            | DeclContentKind::KernelStructuralType(_)
            | DeclContentKind::TargetCarrier(_)
            | DeclContentKind::TargetPointerConstructor(_)
            | DeclContentKind::ForeignByteRegionType(_)
            | DeclContentKind::ForeignByteRegionOperation(_) => None,
        }
    }

    /// Emits the ordinary redeclaration diagnostic before identity allocation.
    fn emit_foreign_duplicate_declaration(
        &mut self,
        draft: &foreign_functions::ValidatedForeignFunctionDraft,
        previous_span: Span,
        callable_signature_duplicate: bool,
    ) {
        let label = if callable_signature_duplicate {
            "callable signature is already declared in this scope"
        } else {
            "this name is already declared in this scope"
        };
        self.emit_diagnostic(
            Diagnostic::new(
                Severity::Error,
                format!("duplicate declaration `{}`", draft.name()),
                Label::new(draft.name_span(), label),
            )
            .with_secondary_label(Label::new(previous_span, "first declared here")),
        );
    }

    /// Reserves one foreign occurrence for the later atomic checking batch.
    ///
    /// Direct parser entry points already restrict this form to a module root,
    /// but a declaration scrap can be expanded inside an implementation. Such
    /// an expansion is diagnosed here and never enters the batch.
    pub(super) fn index_foreign_function(
        &mut self,
        context: DeclarationIndexingContext,
        syntax: &'syntax ForeignFunctionDeclarationSyntax,
    ) {
        if !self.claim_declaration_span(context.declaration_scope, syntax.span()) {
            return;
        }

        if context.implementation_content.is_some() {
            self.invalid_foreign_placement = true;
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "foreign function declarations are only allowed at module scope",
                Label::new(
                    syntax.linkage().foreign_token().span(),
                    "move this foreign declaration to its module root",
                ),
            ));
            return;
        }
        if context.domain == DeclarationSyntaxDomain::Prelude {
            self.invalid_foreign_placement = true;
            self.emit_diagnostic(Diagnostic::new(
                Severity::Error,
                "the compiler prelude cannot declare foreign functions",
                Label::new(
                    syntax.linkage().foreign_token().span(),
                    "place native contracts in an optional environment or runtime module",
                ),
            ));
            return;
        }

        let module = self
            .declarations
            .scope(context.declaration_scope)
            .expect("foreign discovery requires a known module scope")
            .owning_module();
        self.indexed_foreign_functions.push(IndexedForeignFunction {
            domain: context.domain,
            module,
            declaration_scope: context.declaration_scope,
            code_block_index: context.code_block_index,
            syntax,
        });
    }
}
