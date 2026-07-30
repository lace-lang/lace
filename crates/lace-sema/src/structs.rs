//! Program-owned nominal struct definitions and stored-field identities.
//!
//! A struct's name participates in declaration lookup, but neither that name
//! nor the struct's field shape is its semantic identity. This module stores
//! each struct under an owner-qualified [`StructID`] and stores each field
//! under the pair of that owner and its source-order ordinal. The resulting
//! identities remain unambiguous when different structs have the same shape or
//! field spellings.
//!
//! Struct indexing crosses a second boundary that ordinary declarations do
//! not: a literate scrap may splice fields into the middle of the owner-local
//! sequence. [`StructFieldSource`] keeps the exact field syntax together with
//! every reference-to-definition step that led to it. Diagnostics can
//! therefore point at either the leaf declaration or any enclosing expansion
//! without reconstructing provenance from a flattened field list.
//!
//! Indexing reserves a struct identity before declaration and type inventories
//! refer to it, then publishes the corresponding immutable definition after its
//! fields have been flattened. [`StructStore::define_structure`] validates the
//! complete definition before publishing it, so clients never observe a partly
//! defined field sequence.
//!
//! Signature checking joins those indexed identities with checked source types
//! and derives the required-label memberwise constructor without adding field
//! or constructor bindings to declaration lookup. Whole-program runtime and
//! copyable closures then classify the transitive product graph separately:
//! source validity remains independent from the backend's current runtime
//! vocabulary and from the set whose copy behavior is already proved. Target
//! integers and opaque target pointers close both properties directly; a
//! pointer's pointee is not a by-value containment edge.
//!
//! Visibility remains a use-site policy over original declaration syntax.
//! [`DeclarationVisibility`] supplies that policy, while the store applies it
//! uniformly to field lookup and complete memberwise-constructor availability.
//! A field supplied by an opaque scrap therefore stays hidden even when the
//! scrap reference and owning struct are visible.
//!

use std::collections::HashSet;
use std::error::Error;
use std::fmt;

use lace_source::Span;

use crate::{
    CheckedTypeTerm, DeclRef, DeclarationVisibility, FieldID, SemanticProgramID,
    StructConstructorID, StructID, SyntaxID, TypeData, TypeStore,
};

/// Source coordinates for one struct-body scrap reference.
///
/// The token index is local to `code_block_index`, matching syntax and
/// literate-resolver conventions. `raw_name` preserves the exact text between
/// the reference delimiters for diagnostics rather than treating the name as
/// semantic identity.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructFieldScrapReferenceSource {
    code_block_index: usize,
    span: Span,
    token_index: usize,
    raw_name: String,
}

impl StructFieldScrapReferenceSource {
    pub(crate) fn new(
        code_block_index: usize,
        span: Span,
        token_index: usize,
        raw_name: String,
    ) -> Self {
        Self {
            code_block_index,
            span,
            token_index,
            raw_name,
        }
    }

    /// Returns the document-local code-block index containing the reference.
    ///
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the exact source extent of the reference token.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the reference token's index within its lexical code block.
    ///
    pub fn token_index(&self) -> usize {
        self.token_index
    }

    /// Returns the exact scrap name text between the reference delimiters.
    ///
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }
}

/// Source coordinates for the scrap definition selected by one expansion step.
///
/// The token index supplies a stable document-local coordinate, while the
/// introduction span supports source-exact diagnostics. The body span covers
/// the complete sequence parsed under struct-body grammar.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructFieldScrapDefinitionSource {
    code_block_index: usize,
    introduction_token_index: usize,
    introduction_span: Span,
    raw_name: String,
    body_span: Span,
}

impl StructFieldScrapDefinitionSource {
    pub(crate) fn new(
        code_block_index: usize,
        introduction_token_index: usize,
        introduction_span: Span,
        raw_name: String,
        body_span: Span,
    ) -> Self {
        Self {
            code_block_index,
            introduction_token_index,
            introduction_span,
            raw_name,
            body_span,
        }
    }

    /// Returns the document-local code-block index containing the definition.
    ///
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the definition introducer's token index in its lexical block.
    ///
    pub fn introduction_token_index(&self) -> usize {
        self.introduction_token_index
    }

    /// Returns the exact source extent of the definition introduction token.
    ///
    pub fn introduction_span(&self) -> Span {
        self.introduction_span
    }

    /// Returns the exact scrap name text written on the definition.
    ///
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the source extent parsed as this definition's field sequence.
    ///
    pub fn body_span(&self) -> Span {
        self.body_span
    }
}

/// One reference-to-definition edge on a stored field's expansion path.
///
/// Paths are ordered from the reference in the struct declaration toward the
/// definition that directly contains the field. A direct field has no edges;
/// a field reached through a nested scrap has one edge per nesting level.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructFieldScrapExpansion {
    reference: StructFieldScrapReferenceSource,
    definition: StructFieldScrapDefinitionSource,
}

impl StructFieldScrapExpansion {
    pub(crate) fn new(
        reference: StructFieldScrapReferenceSource,
        definition: StructFieldScrapDefinitionSource,
    ) -> Self {
        Self {
            reference,
            definition,
        }
    }

    /// Returns the reference site whose resolved edge this step represents.
    ///
    pub fn reference(&self) -> &StructFieldScrapReferenceSource {
        &self.reference
    }

    /// Returns the selected definition that contributed the next body sequence.
    ///
    pub fn definition(&self) -> &StructFieldScrapDefinitionSource {
        &self.definition
    }
}

/// Exact syntax and literate-expansion provenance for one stored field.
///
/// `syntax` identifies the leaf field occurrence in the declaration inventory.
/// The expansion path explains how that occurrence became part of its owning
/// struct. Keeping these facts together prevents consumers from accidentally
/// treating the leaf's code block as though it were the struct's code block.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructFieldSource {
    syntax: SyntaxID,
    expansion_path: Box<[StructFieldScrapExpansion]>,
}

impl StructFieldSource {
    pub(crate) fn new(syntax: SyntaxID, expansion_path: Vec<StructFieldScrapExpansion>) -> Self {
        Self {
            syntax,
            expansion_path: expansion_path.into_boxed_slice(),
        }
    }

    /// Returns the indexed syntax occurrence for the leaf field declaration.
    ///
    pub fn syntax(&self) -> SyntaxID {
        self.syntax
    }

    /// Returns expansion edges from the owning body toward the leaf field.
    ///
    pub fn expansion_path(&self) -> &[StructFieldScrapExpansion] {
        &self.expansion_path
    }

    /// Reports whether the field was written directly in its struct body.
    ///
    pub fn is_direct(&self) -> bool {
        self.expansion_path.is_empty()
    }
}

/// Whether a stored field permits replacement after construction.
///
/// Mutability is semantic field meaning rather than source-token trivia. It is
/// intentionally independent of the field's eventual checked data type and
/// physical layout.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StoredFieldMutability {
    /// A `let` field that may be initialized but not subsequently assigned.
    ///
    Immutable,
    /// A `var` field whose place permits later assignment.
    ///
    Mutable,
}

impl StoredFieldMutability {
    /// Returns the canonical source introducer represented by this contract.
    ///
    pub fn introducer_spelling(self) -> &'static str {
        match self {
            Self::Immutable => "let",
            Self::Mutable => "var",
        }
    }

    /// Reports whether the declaration permits replacing this field's value.
    ///
    /// Replacement also requires a writable path to the containing struct;
    /// field mutability alone does not make a projected place writable.
    ///
    pub fn permits_replacement(self) -> bool {
        matches!(self, Self::Mutable)
    }
}

/// Exact source extents retained for one indexed stored field.
///
/// Grouping these related coordinates makes it impossible for callers to
/// confuse source identity, spelling, annotation, and type-expression data
/// with the field's semantic owner or mutability. The annotation includes its
/// punctuation, while `type_expression` is the narrow remediation site used by
/// diagnostics that concern only the declared type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct StoredFieldSyntaxSpans {
    declaration: Span,
    name: Span,
    annotation: Span,
    type_expression: Span,
}

impl StoredFieldSyntaxSpans {
    pub(crate) fn new(
        declaration: Span,
        name: Span,
        annotation: Span,
        type_expression: Span,
    ) -> Self {
        Self {
            declaration,
            name,
            annotation,
            type_expression,
        }
    }
}

/// Indexed source meaning for one stored field of a nominal struct.
///
/// The identity carries owner and ordinal; the remaining data preserves the
/// source contract needed by signature checking, diagnostics, and later place
/// elaboration. A checked field type is deliberately absent at this indexing
/// boundary and will be added when struct signatures are validated.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StoredField {
    id: FieldID,
    source: StructFieldSource,
    name: String,
    span: Span,
    name_span: Span,
    annotation_span: Span,
    type_expression_span: Span,
    mutability: StoredFieldMutability,
}

impl StoredField {
    pub(crate) fn new(
        id: FieldID,
        source: StructFieldSource,
        name: String,
        syntax: StoredFieldSyntaxSpans,
        mutability: StoredFieldMutability,
    ) -> Self {
        Self {
            id,
            source,
            name,
            span: syntax.declaration,
            name_span: syntax.name,
            annotation_span: syntax.annotation,
            type_expression_span: syntax.type_expression,
            mutability,
        }
    }

    /// Returns the owner-qualified, source-order field identity.
    ///
    pub fn id(&self) -> FieldID {
        self.id
    }

    /// Returns exact syntax and scrap-expansion provenance for this field.
    ///
    pub fn source(&self) -> &StructFieldSource {
        &self.source
    }

    /// Returns the field's owner-local source spelling.
    ///
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source extent of the complete stored-field declaration.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source extent of the field name.
    ///
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source extent of the required `: Type` annotation.
    ///
    pub fn annotation_span(&self) -> Span {
        self.annotation_span
    }

    /// Returns the exact source extent of the type expression after `:`.
    ///
    /// This narrower provenance supports type-relationship and downstream
    /// capability diagnostics, while [`Self::annotation_span`] retains the
    /// complete colon-prefixed annotation for presentation-level consumers.
    pub fn type_expression_span(&self) -> Span {
        self.type_expression_span
    }

    /// Returns whether the field was introduced with `let` or `var` semantics.
    ///
    pub fn mutability(&self) -> StoredFieldMutability {
        self.mutability
    }
}

/// The immutable indexed definition of one nominal struct.
///
/// Fields are stored in flattened semantic order: direct fields and fields
/// contributed by scraps occupy one sequence, and each field's ordinal equals
/// its position in that sequence. The synthetic constructor identity is
/// derived solely from this struct identity and is not an ordinary declaration.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructDefinition {
    id: StructID,
    syntax: SyntaxID,
    name: String,
    span: Span,
    name_span: Span,
    constructor: StructConstructorID,
    fields: Box<[StoredField]>,
}

impl StructDefinition {
    pub(crate) fn new(
        id: StructID,
        syntax: SyntaxID,
        name: String,
        span: Span,
        name_span: Span,
        fields: Vec<StoredField>,
    ) -> Self {
        Self {
            id,
            syntax,
            name,
            span,
            name_span,
            constructor: StructConstructorID::new(id),
            fields: fields.into_boxed_slice(),
        }
    }

    /// Returns this declaration's owner-qualified nominal identity.
    ///
    pub fn id(&self) -> StructID {
        self.id
    }

    /// Returns the indexed syntax occurrence for the struct declaration.
    ///
    pub fn syntax(&self) -> SyntaxID {
        self.syntax
    }

    /// Returns the declared nominal type name.
    ///
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source extent of the complete struct declaration.
    ///
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source extent of the declared struct name.
    ///
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the synthetic memberwise constructor owned by this struct.
    ///
    pub fn constructor(&self) -> StructConstructorID {
        self.constructor
    }

    /// Returns stored fields in flattened declaration order.
    ///
    pub fn fields(&self) -> &[StoredField] {
        &self.fields
    }
}

// Signature checking translates source annotations into semantic type terms,
// but it does not decide whether those types have a backend representation.
// Keeping that checked source contract separate from runtime readiness lets a
// valid Lace declaration survive semantic checking even when the current
// Generic LIR vocabulary cannot yet carry one of its fields.
//

/// The checked type of one exact stored-field identity.
///
/// Field names, mutability, and source provenance remain in [`StoredField`].
/// This contract adds only the semantic fact established by signature
/// checking, so downstream consumers must join the two representations by
/// [`FieldID`] rather than copy source metadata into phase-local records.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StructFieldSignature {
    field: FieldID,
    checked_type: CheckedTypeTerm,
}

impl StructFieldSignature {
    fn new(field: FieldID, checked_type: CheckedTypeTerm) -> Self {
        Self {
            field,
            checked_type,
        }
    }

    /// Returns the owner-qualified field whose annotation was checked.
    ///
    pub fn field(&self) -> FieldID {
        self.field
    }

    /// Returns the semantic type denoted by the field annotation.
    ///
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// One required labeled argument of a synthesized memberwise constructor.
///
/// Every stored field contributes exactly one parameter. The required external
/// label is the field's source name, and the parameter type is the checked
/// field type. The parameter retains [`FieldID`] so construction elaboration
/// can initialize the exact owner-local slot without repeating name lookup.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemberwiseConstructorParameterSignature {
    field: FieldID,
    required_external_label: String,
    checked_type: CheckedTypeTerm,
}

impl MemberwiseConstructorParameterSignature {
    fn new(field: FieldID, required_external_label: String, checked_type: CheckedTypeTerm) -> Self {
        Self {
            field,
            required_external_label,
            checked_type,
        }
    }

    /// Returns the stored field initialized by this parameter.
    ///
    pub fn field(&self) -> FieldID {
        self.field
    }

    /// Returns the external label that every source argument must write.
    ///
    /// Memberwise parameters are never unlabeled: even a label that happens to
    /// match a Lace keyword is preserved as an ordinary external-label string.
    ///
    pub fn required_external_label(&self) -> &str {
        &self.required_external_label
    }

    /// Returns the checked type required for this constructor argument.
    ///
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// The complete callable contract of one synthesized memberwise constructor.
///
/// The constructor is not an ordinary declaration. Its identity is derived
/// from the nominal struct, its parameters follow flattened field order, and
/// its result is the owning nominal type. This dedicated representation lets
/// overload and call elaboration consume callable facts without inserting a
/// synthetic binding into declaration lookup.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemberwiseConstructorSignature {
    constructor: StructConstructorID,
    parameters: Box<[MemberwiseConstructorParameterSignature]>,
    result_type: CheckedTypeTerm,
}

impl MemberwiseConstructorSignature {
    fn new(
        constructor: StructConstructorID,
        parameters: Vec<MemberwiseConstructorParameterSignature>,
        result_type: CheckedTypeTerm,
    ) -> Self {
        Self {
            constructor,
            parameters: parameters.into_boxed_slice(),
            result_type,
        }
    }

    /// Returns the owner-derived identity of this synthesized constructor.
    ///
    pub fn constructor(&self) -> StructConstructorID {
        self.constructor
    }

    /// Returns required labeled parameters in flattened stored-field order.
    ///
    pub fn parameters(&self) -> &[MemberwiseConstructorParameterSignature] {
        &self.parameters
    }

    /// Returns the owning nominal struct type produced by construction.
    ///
    pub fn result_type(&self) -> CheckedTypeTerm {
        self.result_type
    }

    fn contains_error(&self) -> bool {
        self.result_type.contains_error()
            || self
                .parameters
                .iter()
                .any(|parameter| parameter.checked_type().contains_error())
    }
}

/// Checked template or applied view for one nominal struct declaration.
///
/// A source query publishes exactly one signature checked under rigid generic
/// parameters. Construction and projection may derive additional values of
/// this same representation by substituting a selected application through
/// that template. A healthy signature joins the exact declaration reference
/// used by semantic queries, the matching nominal type term, the ordered
/// field-type facts, and the callable contract of the synthesized memberwise
/// constructor. A source error in the generic telescope instead retains the
/// ordinary poisoned type, because no valid application environment exists to
/// select. The crate-private constructor accepts the indexed definition and
/// only field types, deriving every redundant identity, order, label, and
/// result-type fact in one place so clients cannot assemble an inconsistent
/// healthy signature.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructSignature {
    structure: StructID,
    declaration: DeclRef,
    checked_type: CheckedTypeTerm,
    fields: Box<[StructFieldSignature]>,
    constructor: MemberwiseConstructorSignature,
}

impl StructSignature {
    /// Builds a signature whose redundant field and constructor facts agree.
    ///
    /// Signature checking supplies exactly one checked type per indexed field,
    /// in flattened declaration order. A mismatch is an internal compiler bug:
    /// source validation errors belong in the supplied checked terms as poison,
    /// while identity and sequence disagreement violates the checked-program
    /// representation itself.
    ///
    pub(crate) fn new(
        structures: &StructStore,
        types: &TypeStore,
        definition: &StructDefinition,
        declaration: DeclRef,
        checked_type: CheckedTypeTerm,
        checked_field_types: impl IntoIterator<Item = CheckedTypeTerm>,
    ) -> Self {
        let structure = definition.id();
        let program = structures.program();
        let checked_field_types = checked_field_types.into_iter().collect::<Vec<_>>();

        assert_eq!(
            structures
                .definition(structure)
                .expect("a checked signature selects a completely indexed local struct"),
            definition,
            "a checked signature derives from the authoritative indexed definition"
        );
        assert_eq!(
            definition.fields().len(),
            checked_field_types.len(),
            "a checked struct signature has one type per indexed field"
        );
        assert!(
            declaration.content().belongs_to(program)
                && declaration.substitutions().belongs_to(program),
            "a checked struct declaration reference belongs to its nominal owner"
        );
        assert!(
            checked_type.contains_error()
                || matches!(
                    types.data(checked_type.type_id()),
                    Some(TypeData::Struct(data))
                        if data.structure() == structure && data.declaration() == declaration
                ),
            "a healthy checked struct signature denotes its exact selected nominal application"
        );

        // Derive the field contract and constructor parameters in one traversal
        // of the authoritative indexed sequence. This makes ordinal agreement,
        // label spelling, and parameter ordering consequences of one source of
        // truth rather than conventions maintained by several callers.
        //
        let mut fields = Vec::with_capacity(definition.fields().len());
        let mut parameters = Vec::with_capacity(definition.fields().len());
        for (stored_field, field_type) in definition.fields().iter().zip(checked_field_types) {
            assert!(
                types.data(field_type.type_id()).is_some(),
                "every checked field type belongs to the signature's type store"
            );
            assert!(
                field_type.contains_error() || types.is_data_type(field_type),
                "every healthy stored-field annotation denotes a data type"
            );
            fields.push(StructFieldSignature::new(stored_field.id(), field_type));
            parameters.push(MemberwiseConstructorParameterSignature::new(
                stored_field.id(),
                stored_field.name().to_owned(),
                field_type,
            ));
        }

        let constructor =
            MemberwiseConstructorSignature::new(definition.constructor(), parameters, checked_type);
        Self {
            structure,
            declaration,
            checked_type,
            fields: fields.into_boxed_slice(),
            constructor,
        }
    }

    /// Returns the nominal struct whose checked contract this represents.
    ///
    pub fn structure(&self) -> StructID {
        self.structure
    }

    /// Returns the exact declaration-content selection checked for this struct.
    ///
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the checked term denoting this nominal struct type.
    ///
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }

    /// Returns checked field types in flattened declaration order.
    ///
    pub fn fields(&self) -> &[StructFieldSignature] {
        &self.fields
    }

    /// Resolves one exact owner-qualified field in this checked signature.
    ///
    /// Owner and ordinal are both verified. Consumers therefore cannot use an
    /// equal spelling or a plausible position from another nominal struct to
    /// obtain a checked field type.
    pub fn field(&self, field: FieldID) -> Option<&StructFieldSignature> {
        (field.owner() == self.structure)
            .then(|| self.fields.get(field.ordinal()))
            .flatten()
            .filter(|signature| signature.field() == field)
    }

    /// Returns the synthesized constructor's complete callable contract.
    ///
    pub fn constructor(&self) -> &MemberwiseConstructorSignature {
        &self.constructor
    }

    /// Reports whether an earlier diagnostic poisoned any type in the signature.
    ///
    /// Poison is valid recovery state during semantic checking but must not
    /// escape in a successfully published [`crate::CheckedProgram`].
    ///
    pub(crate) fn contains_error(&self) -> bool {
        self.checked_type.contains_error()
            || self
                .fields
                .iter()
                .any(|field| field.checked_type().contains_error())
            || self.constructor.contains_error()
    }
}

// Runtime readiness and copyability answer different downstream questions.
// Runtime readiness establishes that containment is finite and every leaf has
// a known runtime carrier, making the struct eligible for aggregate lowering;
// it does not claim that the current LIR already represents aggregates. The
// initial copyable closure asks whether value copying is proved for the
// selected subset. Separate closures prevent a backend limitation from being
// misreported as invalid source or an unproved copy from being mistaken for a
// missing runtime carrier.
//

/// Asserts that one field path agrees with the checked signature inventory.
///
/// Gap values are published semantic evidence, so an owner-safe list of field
/// identities is insufficient: every edge must be actual by-value containment,
/// possibly through transparent structural-product layers, and the terminal
/// field must contain the retained checked type through those layers alone.
/// Tuple ordinals and array element positions remain intentionally absent from
/// this public evidence. Centralizing the proof here gives runtime-readiness
/// and copyability gaps the same path invariant while leaving their distinct
/// closure policies in semantic checking.
///
fn assert_checked_struct_field_path(
    structures: &StructStore,
    types: &TypeStore,
    signatures: &[StructSignature],
    root: StructID,
    field_path: &[FieldID],
    terminal_type: CheckedTypeTerm,
) {
    assert_eq!(
        signatures.len(),
        structures.definition_count(),
        "checked field paths require one signature per local struct"
    );

    // Interpret each field through its owner's identity-ordered signature.
    // A structurally transparent nonterminal field must contain the next owner
    // by value; the last field must similarly contain the reported terminal
    // type without crossing another nominal boundary.
    //
    for (position, field) in field_path.iter().copied().enumerate() {
        let signature = &signatures[field.owner().index()];
        assert_eq!(
            signature.structure(),
            field.owner(),
            "checked field paths use an identity-ordered signature inventory"
        );
        let field_signature = &signature.fields()[field.ordinal()];
        assert_eq!(
            field_signature.field(),
            field,
            "checked field paths preserve exact owner-qualified field identity"
        );
        assert!(
            !field_signature.checked_type().contains_error(),
            "capability gaps cannot traverse a poisoned field"
        );

        if let Some(next_field) = field_path.get(position + 1) {
            let next_signature = &signatures[next_field.owner().index()];
            assert!(
                type_contains_through_structural_products(
                    types,
                    field_signature.checked_type(),
                    next_signature.checked_type(),
                ),
                "each nonterminal field must contain the next path owner by value through structural products"
            );
        } else {
            assert!(
                type_contains_through_structural_products(
                    types,
                    field_signature.checked_type(),
                    terminal_type,
                ),
                "the terminal field must contain the retained checked type through structural products"
            );
        }
    }

    assert_eq!(
        field_path[0].owner(),
        root,
        "a checked field path begins at its reported root"
    );
}

/// Returns whether structural-product-only descent reaches one exact checked type.
///
/// Nominal structs are opaque to this helper because each nominal transition
/// must remain explicit in the public `FieldID` path. Pointer pointees are
/// likewise excluded: they are not by-value containment.
///
fn type_contains_through_structural_products(
    types: &TypeStore,
    containing_type: CheckedTypeTerm,
    sought_type: CheckedTypeTerm,
) -> bool {
    if containing_type == sought_type {
        return true;
    }

    match types.data(containing_type.type_id()) {
        Some(TypeData::Tuple(tuple)) => {
            let tuple = types
                .tuple_type(tuple)
                .expect("a checked tuple field retains program-owned structure");
            tuple.elements().iter().any(|element| {
                type_contains_through_structural_products(types, *element, sought_type)
            })
        }
        Some(TypeData::Array(array)) => {
            let array = types
                .array_type(array)
                .expect("a checked array field retains program-owned structure");
            type_contains_through_structural_products(types, array.element(), sought_type)
        }
        _ => false,
    }
}

/// A root-to-leaf path to the first field type outside runtime readiness.
///
/// `field_path` starts with a field owned by `root` and proceeds through nested
/// by-value struct fields toward the unsupported leaf. Structural-product
/// layers between those fields are transparent and add no path identity. The
/// terminal field contains the retained checked type through those layers
/// alone, even when that type is valid Lace source surface; a later lowering
/// diagnostic can therefore explain the current backend gap without
/// reclassifying the source declaration as ill-typed.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructRuntimeGap {
    root: StructID,
    field_path: Box<[FieldID]>,
    unsupported_type: CheckedTypeTerm,
}

impl StructRuntimeGap {
    /// Builds a checked, nonempty containment path to one unsupported field type.
    ///
    /// `signatures` must contain every local struct in identity order. Each
    /// nonterminal field must contain the next path owner's nominal type
    /// through structural-product layers, and the final field must similarly
    /// contain `unsupported_type`.
    ///
    pub(crate) fn new(
        structures: &StructStore,
        types: &TypeStore,
        signatures: &[StructSignature],
        root: StructID,
        field_path: impl Into<Box<[FieldID]>>,
        unsupported_type: CheckedTypeTerm,
    ) -> Self {
        let field_path = field_path.into();
        let program = structures.program();

        structures
            .definition(root)
            .expect("a runtime-readiness gap starts at a local indexed struct");
        assert!(
            !field_path.is_empty(),
            "a runtime-readiness gap identifies at least one field edge"
        );
        assert_eq!(
            field_path[0].owner(),
            root,
            "a runtime-readiness path starts at its reported root"
        );
        assert!(
            field_path.iter().all(|field| field.belongs_to(program)),
            "every runtime-readiness path identity belongs to its root program"
        );
        for field in field_path.iter().copied() {
            structures
                .field(field)
                .expect("every runtime-readiness path edge selects an indexed field");
        }
        assert!(
            unsupported_type.type_id().belongs_to(program),
            "an unsupported runtime type belongs to its root program"
        );
        assert!(
            !unsupported_type.contains_error(),
            "poisoned runtime knowledge uses StructRuntimeReadiness::Poisoned"
        );
        assert_checked_struct_field_path(
            structures,
            types,
            signatures,
            root,
            &field_path,
            unsupported_type,
        );

        Self {
            root,
            field_path,
            unsupported_type,
        }
    }

    /// Returns the struct whose by-value readiness traversal exposed the gap.
    ///
    pub fn root(&self) -> StructID {
        self.root
    }

    /// Returns owner-qualified field edges from the root toward the unsupported leaf.
    ///
    /// The path is always nonempty. Its final identity selects the field whose
    /// checked type contains [`Self::unsupported_type`] through transparent
    /// structural-product layers.
    ///
    pub fn field_path(&self) -> &[FieldID] {
        &self.field_path
    }

    /// Returns the valid checked type outside the current runtime vocabulary.
    ///
    pub fn unsupported_type(&self) -> CheckedTypeTerm {
        self.unsupported_type
    }
}

/// Runtime-materialization readiness of one nominal struct in a checked program.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StructRuntimeReadiness {
    /// Every by-value field transitively belongs to the runtime-ready closure.
    ///
    Ready,
    /// A source generic template has no single runtime representation.
    ///
    /// Runtime planning must classify each reachable closed application
    /// independently; this source-level status makes no validity claim about
    /// any particular application.
    DeferredGeneric,
    /// The retained path reaches the first valid type outside the runtime carrier set.
    ///
    Unsupported(StructRuntimeGap),
    /// A field error, poisoned dependency, or diagnosed containment cycle
    /// prevents readiness.
    ///
    Poisoned,
}

/// Failure to select a struct from a whole-program semantic closure.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StructClosureLookupError {
    /// The supplied nominal identity belongs to another semantic program.
    ///
    ForeignStructure { structure: StructID },
    /// The local nominal identity lies outside this closure's complete inventory.
    ///
    UnknownStructure { structure: StructID },
}

impl fmt::Display for StructClosureLookupError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignStructure { structure } => {
                write!(formatter, "struct {structure:?} belongs to another program")
            }
            Self::UnknownStructure { structure } => {
                write!(
                    formatter,
                    "struct {structure:?} is not present in this closure"
                )
            }
        }
    }
}

impl Error for StructClosureLookupError {}

/// Whole-program runtime readiness indexed by nominal struct identity.
///
/// The closure contains exactly one status for every completely indexed struct
/// in its [`StructStore`], in identity order. Lookup rechecks the program owner
/// before interpreting an ordinal, preventing a same-index identity from a
/// different checked program from selecting unrelated readiness knowledge.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructRuntimeClosure {
    program: SemanticProgramID,
    readiness: Box<[StructRuntimeReadiness]>,
}

impl StructRuntimeClosure {
    /// Seals one status for every struct in a completely defined store.
    ///
    pub(crate) fn new(
        structures: &StructStore,
        readiness: impl Into<Box<[StructRuntimeReadiness]>>,
    ) -> Self {
        let readiness = readiness.into();
        assert!(
            structures.all_reserved_structures_are_defined(),
            "runtime-readiness closure formation requires a completely defined struct store"
        );
        assert_eq!(
            structures.definition_count(),
            readiness.len(),
            "runtime-readiness closure formation supplies one status per struct"
        );

        // Unsupported entries carry a root for diagnostic traversal. Match it
        // against the positional identity here so lookup clients can trust the
        // retained path without revalidating its owner.
        //
        for (index, status) in readiness.iter().enumerate() {
            if let StructRuntimeReadiness::Unsupported(gap) = status {
                assert_eq!(
                    gap.root(),
                    StructID::new(structures.program(), index),
                    "an unsupported runtime entry reports its indexed root"
                );
            }
        }

        Self {
            program: structures.program(),
            readiness,
        }
    }

    /// Returns the number of nominal structs classified by this closure.
    ///
    pub fn len(&self) -> usize {
        self.readiness.len()
    }

    /// Reports whether the checked program contains no nominal structs.
    ///
    pub fn is_empty(&self) -> bool {
        self.readiness.is_empty()
    }

    /// Returns runtime readiness for one exact nominal identity.
    ///
    pub fn readiness(
        &self,
        structure: StructID,
    ) -> Result<&StructRuntimeReadiness, StructClosureLookupError> {
        if !structure.belongs_to(self.program) {
            return Err(StructClosureLookupError::ForeignStructure { structure });
        }

        self.readiness
            .get(structure.index())
            .ok_or(StructClosureLookupError::UnknownStructure { structure })
    }

    /// Iterates over nominal identities and statuses in identity order.
    ///
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (StructID, &StructRuntimeReadiness)> {
        self.readiness
            .iter()
            .enumerate()
            .map(|(index, readiness)| (StructID::new(self.program, index), readiness))
    }
}

/// The first checked field type outside the initial copyable closure.
///
/// This is proof-boundary information, not a claim that the type can never be
/// copied. The initial copyable closure deliberately admits only the types for
/// which the current compiler has established value-copy behavior, including
/// authenticated target integers and opaque pointer carriers. The path retains
/// enough owner-qualified evidence for diagnostics and later closure expansion
/// without conflating that limitation with runtime representation.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructCopyableClosureGap {
    root: StructID,
    field_path: Box<[FieldID]>,
    outside_type: CheckedTypeTerm,
}

impl StructCopyableClosureGap {
    /// Builds a checked path to a type outside the initial copyable closure.
    ///
    /// `signatures` must contain every local struct in identity order. Each
    /// nonterminal field must contain the next path owner's nominal type
    /// through structural-product layers, and the final field must similarly
    /// contain `outside_type`.
    ///
    pub(crate) fn new(
        structures: &StructStore,
        types: &TypeStore,
        signatures: &[StructSignature],
        root: StructID,
        field_path: impl Into<Box<[FieldID]>>,
        outside_type: CheckedTypeTerm,
    ) -> Self {
        let field_path = field_path.into();
        let program = structures.program();

        structures
            .definition(root)
            .expect("an outside-copyable-closure gap starts at a local indexed struct");
        assert!(
            !field_path.is_empty(),
            "an outside-copyable-closure gap identifies at least one field edge"
        );
        assert_eq!(
            field_path[0].owner(),
            root,
            "an outside-copyable-closure path starts at its reported root"
        );
        assert!(
            field_path.iter().all(|field| field.belongs_to(program)),
            "every outside-copyable-closure field belongs to its root program"
        );
        for field in field_path.iter().copied() {
            structures
                .field(field)
                .expect("every outside-copyable-closure path edge selects an indexed field");
        }
        assert!(
            outside_type.type_id().belongs_to(program),
            "a type outside the initial copyable closure belongs to its root program"
        );
        assert!(
            !outside_type.contains_error(),
            "poisoned copyability knowledge uses StructCopyableClosureMembership::Poisoned"
        );
        assert_checked_struct_field_path(
            structures,
            types,
            signatures,
            root,
            &field_path,
            outside_type,
        );

        Self {
            root,
            field_path,
            outside_type,
        }
    }

    /// Returns the struct whose by-value traversal left the initial copyable closure.
    ///
    pub fn root(&self) -> StructID {
        self.root
    }

    /// Returns field edges from the root to the first type outside the initial copyable closure.
    ///
    /// The path is always nonempty, and its final field contains
    /// [`Self::outside_type`] through transparent structural-product layers.
    ///
    pub fn field_path(&self) -> &[FieldID] {
        &self.field_path
    }

    /// Returns the checked field type outside the initial copyable closure.
    ///
    pub fn outside_type(&self) -> CheckedTypeTerm {
        self.outside_type
    }
}

/// Initial copyable-closure membership of one nominal struct.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StructCopyableClosureMembership {
    /// The struct and all by-value fields belong to the initial copyable closure.
    ///
    Member,
    /// Copyability depends on a reachable closed application of this template.
    ///
    /// Source-level containment deliberately does not infer one answer for all
    /// applications of a generic struct.
    DeferredGeneric,
    /// The retained path reaches the first type outside the initial copyable closure.
    ///
    Outside(StructCopyableClosureGap),
    /// A field error, poisoned dependency, or diagnosed containment cycle
    /// blocks proof.
    ///
    Poisoned,
}

/// Whole-program membership in the compiler's initial copyable closure.
///
/// Copyability is stored independently from runtime readiness because a type
/// may have a current runtime representation without yet belonging to the
/// deliberately small set whose value-copy behavior has been proved. Like the
/// runtime closure, this inventory rejects foreign same-index identities.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StructCopyableClosure {
    program: SemanticProgramID,
    membership: Box<[StructCopyableClosureMembership]>,
}

impl StructCopyableClosure {
    /// Seals one copyable-closure membership fact for every indexed struct.
    ///
    pub(crate) fn new(
        structures: &StructStore,
        membership: impl Into<Box<[StructCopyableClosureMembership]>>,
    ) -> Self {
        let membership = membership.into();
        assert!(
            structures.all_reserved_structures_are_defined(),
            "copyable closure formation requires a completely defined struct store"
        );
        assert_eq!(
            structures.definition_count(),
            membership.len(),
            "copyable closure formation supplies one membership fact per struct"
        );

        // Retained gaps are indexed facts rather than free-standing reports.
        // Validate their roots once at closure formation so every later lookup
        // receives an owner-consistent path.
        //
        for (index, status) in membership.iter().enumerate() {
            if let StructCopyableClosureMembership::Outside(gap) = status {
                assert_eq!(
                    gap.root(),
                    StructID::new(structures.program(), index),
                    "an outside-copyable-closure entry reports its indexed root"
                );
            }
        }

        Self {
            program: structures.program(),
            membership,
        }
    }

    /// Returns the number of nominal structs classified by this closure.
    ///
    pub fn len(&self) -> usize {
        self.membership.len()
    }

    /// Reports whether the checked program contains no nominal structs.
    ///
    pub fn is_empty(&self) -> bool {
        self.membership.is_empty()
    }

    /// Returns initial copyable-closure membership for one nominal identity.
    ///
    pub fn membership(
        &self,
        structure: StructID,
    ) -> Result<&StructCopyableClosureMembership, StructClosureLookupError> {
        if !structure.belongs_to(self.program) {
            return Err(StructClosureLookupError::ForeignStructure { structure });
        }

        self.membership
            .get(structure.index())
            .ok_or(StructClosureLookupError::UnknownStructure { structure })
    }

    /// Iterates over nominal identities and membership facts in identity order.
    ///
    pub fn iter(
        &self,
    ) -> impl ExactSizeIterator<Item = (StructID, &StructCopyableClosureMembership)> {
        self.membership
            .iter()
            .enumerate()
            .map(|(index, membership)| (StructID::new(self.program, index), membership))
    }
}

/// The first source declaration that hides a memberwise constructor.
///
/// Blockers follow semantic construction order: the owning struct is checked
/// first, then leaf fields in flattened declaration order. Reporting the first
/// blocker gives diagnostics stable source evidence without exposing a reduced
/// constructor that would leave hidden fields uninitialized.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemberwiseConstructorVisibilityBlocker {
    /// The owning nominal declaration itself is not visible at the use site.
    ///
    OwningStruct {
        /// The nominal identity whose constructor is hidden.
        ///
        structure: StructID,
        /// The owning declaration syntax rejected by the visibility policy.
        ///
        syntax: SyntaxID,
    },
    /// One required field's leaf declaration is not visible at the use site.
    ///
    StoredField {
        /// The required owner-qualified field that blocks construction.
        ///
        field: FieldID,
        /// The leaf field syntax rejected by the visibility policy.
        ///
        syntax: SyntaxID,
    },
}

/// Whether one synthesized memberwise constructor is visible at a use site.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MemberwiseConstructorVisibility {
    /// The owning declaration and every required stored field are visible.
    ///
    Visible(StructConstructorID),
    /// The first invisible owner or required field suppresses the candidate.
    ///
    Blocked(MemberwiseConstructorVisibilityBlocker),
}

/// A malformed, foreign, or incomplete request at the struct-store boundary.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StructStoreError {
    /// The supplied struct identity belongs to another semantic program.
    ///
    ForeignStructure { structure: StructID },
    /// The supplied struct index has never been reserved in this store.
    ///
    UnknownStructure { structure: StructID },
    /// The supplied struct identity is reserved but has not yet been defined.
    ///
    ReservedStructure { structure: StructID },
    /// A definition has already been published for the reserved identity.
    ///
    StructureAlreadyDefined { structure: StructID },
    /// The struct declaration syntax belongs to another semantic program.
    ///
    ForeignStructSyntax {
        structure: StructID,
        syntax: SyntaxID,
    },
    /// A field identity belongs to another semantic program.
    ///
    ForeignField { field: FieldID },
    /// A field identity names a different struct from its containing definition.
    ///
    FieldOwnerMismatch { structure: StructID, field: FieldID },
    /// A field's identity ordinal differs from its sequence position.
    ///
    FieldOrdinalMismatch { field: FieldID, expected: usize },
    /// A field's leaf syntax belongs to another semantic program.
    ///
    ForeignFieldSyntax { field: FieldID, syntax: SyntaxID },
    /// Two fields in one struct use the same owner-local spelling.
    ///
    DuplicateFieldName { structure: StructID, name: String },
    /// The supplied field ordinal lies outside its owning definition.
    ///
    UnknownField { field: FieldID },
    /// The supplied constructor identity belongs to another semantic program.
    ///
    ForeignConstructor { constructor: StructConstructorID },
}

impl fmt::Display for StructStoreError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignStructure { structure } => {
                write!(formatter, "struct {structure:?} belongs to another program")
            }
            Self::UnknownStructure { structure } => {
                write!(
                    formatter,
                    "struct {structure:?} is not reserved in this store"
                )
            }
            Self::ReservedStructure { structure } => {
                write!(formatter, "struct {structure:?} has not been defined yet")
            }
            Self::StructureAlreadyDefined { structure } => {
                write!(formatter, "struct {structure:?} is already defined")
            }
            Self::ForeignStructSyntax { structure, syntax } => write!(
                formatter,
                "struct {structure:?} uses syntax {syntax:?} from another program"
            ),
            Self::ForeignField { field } => {
                write!(formatter, "field {field:?} belongs to another program")
            }
            Self::FieldOwnerMismatch { structure, field } => write!(
                formatter,
                "field {field:?} is not owned by struct {structure:?}"
            ),
            Self::FieldOrdinalMismatch { field, expected } => write!(
                formatter,
                "field {field:?} does not occupy expected ordinal {expected}"
            ),
            Self::ForeignFieldSyntax { field, syntax } => write!(
                formatter,
                "field {field:?} uses syntax {syntax:?} from another program"
            ),
            Self::DuplicateFieldName { structure, name } => write!(
                formatter,
                "struct {structure:?} contains duplicate field name `{name}`"
            ),
            Self::UnknownField { field } => {
                write!(formatter, "field {field:?} is not defined in this store")
            }
            Self::ForeignConstructor { constructor } => write!(
                formatter,
                "struct constructor {constructor:?} belongs to another program"
            ),
        }
    }
}

impl Error for StructStoreError {}

/// Owner-qualified inventory of indexed nominal struct definitions.
///
/// Reservation and definition are separate because declaration indexing must
/// publish a struct's nominal identity before every related inventory can refer
/// to it. A reserved slot is an internal construction state; a successful
/// [`crate::CheckedProgram`] contains only completely defined slots.
///
#[derive(Debug, Eq, PartialEq)]
pub struct StructStore {
    program: SemanticProgramID,
    structures: Vec<Option<StructDefinition>>,
}

impl StructStore {
    pub(crate) fn new(program: SemanticProgramID) -> Self {
        Self {
            program,
            structures: Vec::new(),
        }
    }

    /// Returns the semantic-program owner shared by every stored identity.
    ///
    pub(crate) fn program(&self) -> SemanticProgramID {
        self.program
    }

    /// Reports whether every reserved nominal identity has been defined.
    ///
    /// Successful semantic output must satisfy this sealing invariant. A
    /// failed source program may leave reserved slots behind because its
    /// partially built store is discarded with the checker.
    ///
    pub(crate) fn all_reserved_structures_are_defined(&self) -> bool {
        self.structures.iter().all(Option::is_some)
    }

    /// Reserves the next stable nominal identity before related indexing.
    ///
    /// Only semantic indexing may observe this construction state. It must
    /// later call [`Self::define_structure`] with the returned identity before
    /// publishing a successful checked program.
    ///
    pub(crate) fn reserve_structure(&mut self) -> StructID {
        let structure = StructID::new(self.program, self.structures.len());
        self.structures.push(None);
        structure
    }

    /// Atomically publishes one completely validated reserved definition.
    ///
    /// Validation covers owner identity, syntax ownership, contiguous field
    /// ordinals, field ownership, and owner-local name uniqueness. On error the
    /// reserved slot remains empty, so no client can observe a partial definition.
    ///
    pub(crate) fn define_structure(
        &mut self,
        definition: StructDefinition,
    ) -> Result<(), StructStoreError> {
        self.validate_definition(&definition)?;

        let structure = definition.id();
        let slot = self
            .structures
            .get_mut(structure.index())
            .expect("a validated definition has one reserved local slot");
        assert!(slot.is_none(), "a validated definition slot remains empty");

        *slot = Some(definition);
        Ok(())
    }

    /// Returns the number of completely defined nominal structs.
    ///
    pub fn definition_count(&self) -> usize {
        self.structures
            .iter()
            .filter(|definition| definition.is_some())
            .count()
    }

    /// Reports whether this store contains no completely defined structs.
    ///
    pub fn is_empty(&self) -> bool {
        self.definition_count() == 0
    }

    /// Iterates over completely defined structs in identity order.
    ///
    pub fn definitions(&self) -> impl Iterator<Item = &StructDefinition> {
        self.structures.iter().filter_map(Option::as_ref)
    }

    /// Returns the definition selected by one nominal struct identity.
    ///
    pub fn definition(&self, structure: StructID) -> Result<&StructDefinition, StructStoreError> {
        if !structure.belongs_to(self.program) {
            return Err(StructStoreError::ForeignStructure { structure });
        }

        self.structures
            .get(structure.index())
            .ok_or(StructStoreError::UnknownStructure { structure })?
            .as_ref()
            .ok_or(StructStoreError::ReservedStructure { structure })
    }

    /// Resolves a field through its owner and source-order ordinal.
    ///
    pub fn field(&self, field: FieldID) -> Result<&StoredField, StructStoreError> {
        if !field.belongs_to(self.program) {
            return Err(StructStoreError::ForeignField { field });
        }

        self.definition(field.owner())?
            .fields()
            .get(field.ordinal())
            .filter(|stored| stored.id() == field)
            .ok_or(StructStoreError::UnknownField { field })
    }

    /// Finds one owner-local field spelling without crossing struct boundaries.
    ///
    pub fn field_named(
        &self,
        structure: StructID,
        name: &str,
    ) -> Result<Option<&StoredField>, StructStoreError> {
        Ok(self
            .definition(structure)?
            .fields()
            .iter()
            .find(|field| field.name() == name))
    }

    /// Finds one visible owner-local field spelling at a semantic use site.
    ///
    /// An invisible field behaves as absent rather than leaking a declaration
    /// from an opaque scrap definition. Visibility is tested against the leaf
    /// field syntax retained by [`StructFieldSource`], not against the owning
    /// struct or the reference site where a scrap was expanded.
    ///
    pub fn visible_field_named<V: DeclarationVisibility + ?Sized>(
        &self,
        structure: StructID,
        name: &str,
        visibility: &V,
    ) -> Result<Option<&StoredField>, StructStoreError> {
        Ok(self
            .field_named(structure, name)?
            .filter(|field| visibility.is_declaration_visible(field.source().syntax())))
    }

    /// Determines whether the complete memberwise constructor is visible.
    ///
    /// The owning declaration must be visible first, and then every required
    /// field's leaf declaration must be visible in flattened order. The first
    /// rejected syntax is returned as structured evidence. No partial
    /// constructor is synthesized when only a prefix or subset of fields is
    /// visible.
    ///
    pub fn memberwise_constructor_visibility<V: DeclarationVisibility + ?Sized>(
        &self,
        structure: StructID,
        visibility: &V,
    ) -> Result<MemberwiseConstructorVisibility, StructStoreError> {
        let definition = self.definition(structure)?;

        // The owner gates the existence of the constructor candidate itself.
        // Checking it before child fields also gives callers one deterministic
        // source explanation when several declarations are hidden.
        //
        if !visibility.is_declaration_visible(definition.syntax()) {
            return Ok(MemberwiseConstructorVisibility::Blocked(
                MemberwiseConstructorVisibilityBlocker::OwningStruct {
                    structure,
                    syntax: definition.syntax(),
                },
            ));
        }

        // Construction initializes every stored field. Traverse the canonical
        // flattened order and stop at the first leaf that the use site cannot
        // name, including a leaf originating in an opaque scrap definition.
        //
        for field in definition.fields() {
            let syntax = field.source().syntax();
            if !visibility.is_declaration_visible(syntax) {
                return Ok(MemberwiseConstructorVisibility::Blocked(
                    MemberwiseConstructorVisibilityBlocker::StoredField {
                        field: field.id(),
                        syntax,
                    },
                ));
            }
        }

        Ok(MemberwiseConstructorVisibility::Visible(
            definition.constructor(),
        ))
    }

    /// Returns the definition that owns a synthetic constructor identity.
    ///
    pub fn definition_for_constructor(
        &self,
        constructor: StructConstructorID,
    ) -> Result<&StructDefinition, StructStoreError> {
        if !constructor.belongs_to(self.program) {
            return Err(StructStoreError::ForeignConstructor { constructor });
        }

        self.definition(constructor.owner())
    }

    fn validate_definition(&self, definition: &StructDefinition) -> Result<(), StructStoreError> {
        let structure = definition.id();

        // Establish that the nominal owner selects one empty local slot before
        // inspecting any child identity. Validation itself is read-only, so a
        // later field failure cannot partially publish this definition.
        //
        if !structure.belongs_to(self.program) {
            return Err(StructStoreError::ForeignStructure { structure });
        }
        match self.structures.get(structure.index()) {
            None => return Err(StructStoreError::UnknownStructure { structure }),
            Some(Some(_)) => {
                return Err(StructStoreError::StructureAlreadyDefined { structure });
            }
            Some(None) => {}
        }
        if !definition.syntax().belongs_to(self.program) {
            return Err(StructStoreError::ForeignStructSyntax {
                structure,
                syntax: definition.syntax(),
            });
        }

        // Walk the entire source-ordered field sequence and prove every fact
        // that later lookup assumes: local ownership, contiguous ordinals,
        // local syntax identities, and unique owner-local names.
        //
        let mut field_names = HashSet::new();
        for (expected_ordinal, field) in definition.fields().iter().enumerate() {
            let field_id = field.id();
            if !field_id.belongs_to(self.program) {
                return Err(StructStoreError::ForeignField { field: field_id });
            }
            if field_id.owner() != structure {
                return Err(StructStoreError::FieldOwnerMismatch {
                    structure,
                    field: field_id,
                });
            }
            if field_id.ordinal() != expected_ordinal {
                return Err(StructStoreError::FieldOrdinalMismatch {
                    field: field_id,
                    expected: expected_ordinal,
                });
            }
            let field_syntax = field.source().syntax();
            if !field_syntax.belongs_to(self.program) {
                return Err(StructStoreError::ForeignFieldSyntax {
                    field: field_id,
                    syntax: field_syntax,
                });
            }
            if !field_names.insert(field.name()) {
                return Err(StructStoreError::DuplicateFieldName {
                    structure,
                    name: field.name().to_owned(),
                });
            }
        }

        Ok(())
    }
}

// Public compiler contracts exercise checked programs through integration
// tests. These white-box tests protect the representation invariants beneath
// that boundary: identity and closure lookup remain owner-qualified, signature
// derivation cannot drift from indexed field order, visibility consults exact
// leaf syntax, and validation publishes definitions atomically.
//

#[cfg(test)]
mod tests {
    use lace_source::{BytePosition, SourceManager};

    use super::*;
    use crate::{DeclContentID, SubstitutionEnvironmentID};

    #[test]
    fn same_shaped_structs_and_empty_structs_retain_distinct_nominal_identity() {
        let program = SemanticProgramID::fresh();
        let mut store = StructStore::new(program);
        let spans = test_spans(8);
        let first = store.reserve_structure();
        let second = store.reserve_structure();
        let empty = store.reserve_structure();

        define_single_field_structure(&mut store, program, first, 0, "First", "value", spans[0]);
        define_single_field_structure(&mut store, program, second, 2, "Second", "value", spans[1]);
        store
            .define_structure(StructDefinition::new(
                empty,
                SyntaxID::new(program, 4),
                "Empty".to_owned(),
                spans[2],
                spans[2],
                Vec::new(),
            ))
            .expect("an empty struct is still a complete nominal definition");

        let first_field = store
            .field_named(first, "value")
            .expect("the first owner should resolve")
            .expect("the first owner should contain its value field");
        let second_field = store
            .field_named(second, "value")
            .expect("the second owner should resolve")
            .expect("the second owner should contain its value field");

        assert_eq!(first.index(), 0);
        assert_eq!(second.index(), 1);
        assert_eq!(empty.index(), 2);
        assert_ne!(first_field.id(), second_field.id());
        assert_eq!(first_field.id().owner(), first);
        assert_eq!(second_field.id().owner(), second);
        assert_eq!(first_field.id().ordinal(), 0);
        assert_eq!(second_field.id().ordinal(), 0);
        assert!(first_field.source().is_direct());
        assert_eq!(first_field.mutability(), StoredFieldMutability::Immutable);
        assert_eq!(store.definition(empty).unwrap().fields(), &[]);
        assert_eq!(
            store.definition(first).unwrap().constructor().owner(),
            first
        );
        assert_eq!(
            store.definition(second).unwrap().constructor().owner(),
            second
        );
        let first_constructor = store.definition(first).unwrap().constructor();
        assert_eq!(
            store
                .definition_for_constructor(first_constructor)
                .expect("the derived constructor should resolve its exact owner")
                .id(),
            first
        );
        assert_eq!(store.definition_count(), 3);
        assert!(store.all_reserved_structures_are_defined());
        assert_eq!(
            store
                .definitions()
                .map(StructDefinition::id)
                .collect::<Vec<_>>(),
            vec![first, second, empty]
        );
    }

    #[test]
    fn nested_scrap_expansion_keeps_every_reference_and_definition_edge_in_order() {
        let program = SemanticProgramID::fresh();
        let mut store = StructStore::new(program);
        let structure = store.reserve_structure();
        let spans = test_spans(12);
        let outer = StructFieldScrapExpansion::new(
            StructFieldScrapReferenceSource::new(0, spans[0], 3, "coordinates".to_owned()),
            StructFieldScrapDefinitionSource::new(
                1,
                5,
                spans[1],
                "coordinates".to_owned(),
                spans[2],
            ),
        );
        let inner = StructFieldScrapExpansion::new(
            StructFieldScrapReferenceSource::new(1, spans[3], 8, "tail".to_owned()),
            StructFieldScrapDefinitionSource::new(2, 1, spans[4], "tail".to_owned(), spans[5]),
        );
        let field = StoredField::new(
            FieldID::new(structure, 0),
            StructFieldSource::new(SyntaxID::new(program, 1), vec![outer, inner]),
            "y".to_owned(),
            StoredFieldSyntaxSpans::new(spans[6], spans[7], spans[8], spans[8]),
            StoredFieldMutability::Mutable,
        );
        store
            .define_structure(StructDefinition::new(
                structure,
                SyntaxID::new(program, 0),
                "Point".to_owned(),
                spans[9],
                spans[10],
                vec![field],
            ))
            .unwrap();

        let stored_field = store.field(FieldID::new(structure, 0)).unwrap();
        let source = stored_field.source();
        let [outer, inner] = source.expansion_path() else {
            panic!("the nested field should retain both expansion edges");
        };

        assert!(!source.is_direct());
        assert_eq!(stored_field.mutability(), StoredFieldMutability::Mutable);
        assert_eq!(outer.reference().code_block_index(), 0);
        assert_eq!(outer.reference().token_index(), 3);
        assert_eq!(outer.reference().raw_name(), "coordinates");
        assert_eq!(outer.definition().code_block_index(), 1);
        assert_eq!(outer.definition().introduction_token_index(), 5);
        assert_eq!(outer.definition().introduction_span(), spans[1]);
        assert_eq!(outer.definition().body_span(), spans[2]);
        assert_eq!(inner.reference().code_block_index(), 1);
        assert_eq!(inner.reference().span(), spans[3]);
        assert_eq!(inner.definition().code_block_index(), 2);
        assert_eq!(inner.definition().raw_name(), "tail");
        assert_eq!(inner.definition().introduction_span(), spans[4]);
        assert_eq!(inner.definition().body_span(), spans[5]);
    }

    #[test]
    fn checked_signature_derives_ordered_field_and_constructor_contracts() {
        let program = SemanticProgramID::fresh();
        let mut structures = StructStore::new(program);
        let mut types = TypeStore::new(program);
        let structure = structures.reserve_structure();
        let spans = test_spans(6);
        let fields = vec![
            test_stored_field(
                program,
                structure,
                0,
                1,
                "in",
                spans[1],
                StoredFieldMutability::Immutable,
            ),
            test_stored_field(
                program,
                structure,
                1,
                2,
                "flag",
                spans[2],
                StoredFieldMutability::Mutable,
            ),
        ];
        structures
            .define_structure(StructDefinition::new(
                structure,
                SyntaxID::new(program, 0),
                "Packet".to_owned(),
                spans[0],
                spans[0],
                fields,
            ))
            .unwrap();

        let declaration = test_declaration_reference(program, 0);
        let checked_type = types.intern_test_struct_type(structure, declaration, "Packet");
        let signature = StructSignature::new(
            &structures,
            &types,
            structures.definition(structure).unwrap(),
            declaration,
            checked_type,
            [types.int32(), types.bool_type()],
        );

        assert_eq!(signature.structure(), structure);
        assert_eq!(signature.declaration(), declaration);
        assert_eq!(signature.checked_type(), checked_type);
        assert_eq!(
            signature
                .fields()
                .iter()
                .map(StructFieldSignature::field)
                .collect::<Vec<_>>(),
            vec![FieldID::new(structure, 0), FieldID::new(structure, 1)]
        );
        assert_eq!(signature.fields()[0].checked_type(), types.int32());
        assert_eq!(signature.fields()[1].checked_type(), types.bool_type());

        let constructor = signature.constructor();
        assert_eq!(constructor.constructor().owner(), structure);
        assert_eq!(constructor.result_type(), checked_type);
        assert_eq!(constructor.parameters().len(), 2);
        assert_eq!(
            constructor.parameters()[0].field(),
            FieldID::new(structure, 0)
        );
        assert_eq!(constructor.parameters()[0].required_external_label(), "in");
        assert_eq!(constructor.parameters()[0].checked_type(), types.int32());
        assert_eq!(
            constructor.parameters()[1].field(),
            FieldID::new(structure, 1)
        );
        assert_eq!(
            constructor.parameters()[1].required_external_label(),
            "flag"
        );
        assert!(!signature.contains_error());
    }

    #[test]
    fn zero_field_signature_and_closures_are_complete_without_value_slots() {
        let program = SemanticProgramID::fresh();
        let mut structures = StructStore::new(program);
        let mut types = TypeStore::new(program);
        let structure = structures.reserve_structure();
        let spans = test_spans(2);
        structures
            .define_structure(StructDefinition::new(
                structure,
                SyntaxID::new(program, 0),
                "Empty".to_owned(),
                spans[0],
                spans[0],
                Vec::new(),
            ))
            .unwrap();

        let declaration = test_declaration_reference(program, 0);
        let checked_type = types.intern_test_struct_type(structure, declaration, "Empty");
        let signature = StructSignature::new(
            &structures,
            &types,
            structures.definition(structure).unwrap(),
            declaration,
            checked_type,
            [],
        );
        let runtime = StructRuntimeClosure::new(&structures, vec![StructRuntimeReadiness::Ready]);
        let copyable =
            StructCopyableClosure::new(&structures, vec![StructCopyableClosureMembership::Member]);
        let owner_visible = TestVisibility::new([SyntaxID::new(program, 0)]);

        assert!(signature.fields().is_empty());
        assert!(signature.constructor().parameters().is_empty());
        assert_eq!(signature.constructor().result_type(), checked_type);
        assert_eq!(runtime.len(), 1);
        assert!(!runtime.is_empty());
        assert_eq!(
            runtime.readiness(structure),
            Ok(&StructRuntimeReadiness::Ready)
        );
        assert_eq!(copyable.len(), 1);
        assert!(!copyable.is_empty());
        assert_eq!(
            copyable.membership(structure),
            Ok(&StructCopyableClosureMembership::Member)
        );
        assert_eq!(
            structures
                .memberwise_constructor_visibility(structure, &owner_visible)
                .unwrap(),
            MemberwiseConstructorVisibility::Visible(
                structures.definition(structure).unwrap().constructor()
            )
        );
    }

    #[test]
    fn runtime_and_copyable_closures_keep_owner_safe_root_to_leaf_gaps() {
        let program = SemanticProgramID::fresh();
        let foreign_program = SemanticProgramID::fresh();
        let mut structures = StructStore::new(program);
        let mut types = TypeStore::new(program);
        let spans = test_spans(8);
        let root = structures.reserve_structure();
        let leaf = structures.reserve_structure();
        define_single_field_structure(&mut structures, program, root, 0, "Root", "child", spans[0]);
        define_single_field_structure(
            &mut structures,
            program,
            leaf,
            2,
            "Leaf",
            "payload",
            spans[1],
        );
        let root_declaration = test_declaration_reference(program, 0);
        let leaf_declaration = test_declaration_reference(program, 1);
        let root_type = types.intern_test_struct_type(root, root_declaration, "Root");
        let leaf_type = types.intern_test_struct_type(leaf, leaf_declaration, "Leaf");
        let unsupported_type = types
            .rigid_parameter_type(test_declaration_reference(program, 6), "T")
            .expect("the symbolic test type belongs to this semantic program");
        let signatures = [
            StructSignature::new(
                &structures,
                &types,
                structures.definition(root).unwrap(),
                root_declaration,
                root_type,
                [leaf_type],
            ),
            StructSignature::new(
                &structures,
                &types,
                structures.definition(leaf).unwrap(),
                leaf_declaration,
                leaf_type,
                [unsupported_type],
            ),
        ];
        let path = [FieldID::new(root, 0), FieldID::new(leaf, 0)];
        let runtime_gap = StructRuntimeGap::new(
            &structures,
            &types,
            &signatures,
            root,
            path,
            unsupported_type,
        );
        let copyable_gap = StructCopyableClosureGap::new(
            &structures,
            &types,
            &signatures,
            root,
            path,
            unsupported_type,
        );
        let runtime = StructRuntimeClosure::new(
            &structures,
            vec![
                StructRuntimeReadiness::Unsupported(runtime_gap),
                StructRuntimeReadiness::Ready,
            ],
        );
        let copyable = StructCopyableClosure::new(
            &structures,
            vec![
                StructCopyableClosureMembership::Outside(copyable_gap),
                StructCopyableClosureMembership::Member,
            ],
        );

        let StructRuntimeReadiness::Unsupported(runtime_gap) = runtime.readiness(root).unwrap()
        else {
            panic!("the root should retain its runtime-readiness gap");
        };
        assert_eq!(runtime_gap.root(), root);
        assert_eq!(runtime_gap.field_path(), path);
        assert_eq!(runtime_gap.unsupported_type(), unsupported_type);
        let StructCopyableClosureMembership::Outside(copyable_gap) =
            copyable.membership(root).unwrap()
        else {
            panic!("the root should retain its outside-copyable-closure gap");
        };
        assert_eq!(copyable_gap.root(), root);
        assert_eq!(copyable_gap.field_path(), path);
        assert_eq!(copyable_gap.outside_type(), unsupported_type);
        assert_eq!(
            runtime.iter().map(|(id, _)| id).collect::<Vec<_>>(),
            vec![root, leaf]
        );
        assert_eq!(
            copyable.iter().map(|(id, _)| id).collect::<Vec<_>>(),
            vec![root, leaf]
        );

        let foreign = StructID::new(foreign_program, root.index());
        assert_eq!(
            runtime.readiness(foreign),
            Err(StructClosureLookupError::ForeignStructure { structure: foreign })
        );
        assert_eq!(
            copyable.membership(foreign),
            Err(StructClosureLookupError::ForeignStructure { structure: foreign })
        );
        let unknown = StructID::new(program, 99);
        assert_eq!(
            runtime.readiness(unknown),
            Err(StructClosureLookupError::UnknownStructure { structure: unknown })
        );
    }

    #[test]
    fn visibility_uses_owner_and_leaf_syntax_and_returns_the_first_blocker() {
        let program = SemanticProgramID::fresh();
        let mut structures = StructStore::new(program);
        let spans = test_spans(6);
        let structure = structures.reserve_structure();
        let owner_syntax = SyntaxID::new(program, 0);
        let first_syntax = SyntaxID::new(program, 1);
        let second_syntax = SyntaxID::new(program, 2);
        structures
            .define_structure(StructDefinition::new(
                structure,
                owner_syntax,
                "VisibleShape".to_owned(),
                spans[0],
                spans[0],
                vec![
                    test_stored_field(
                        program,
                        structure,
                        0,
                        1,
                        "publicPart",
                        spans[1],
                        StoredFieldMutability::Immutable,
                    ),
                    test_stored_field(
                        program,
                        structure,
                        1,
                        2,
                        "privatePart",
                        spans[2],
                        StoredFieldMutability::Immutable,
                    ),
                ],
            ))
            .unwrap();

        let field_limited = TestVisibility::new([owner_syntax, first_syntax]);
        assert!(structures
            .visible_field_named(structure, "publicPart", &field_limited)
            .unwrap()
            .is_some());
        assert!(structures
            .visible_field_named(structure, "privatePart", &field_limited)
            .unwrap()
            .is_none());
        assert_eq!(
            structures
                .memberwise_constructor_visibility(structure, &field_limited)
                .unwrap(),
            MemberwiseConstructorVisibility::Blocked(
                MemberwiseConstructorVisibilityBlocker::StoredField {
                    field: FieldID::new(structure, 1),
                    syntax: second_syntax,
                }
            )
        );

        let none_visible = TestVisibility::new([]);
        assert_eq!(
            structures
                .memberwise_constructor_visibility(structure, &none_visible)
                .unwrap(),
            MemberwiseConstructorVisibility::Blocked(
                MemberwiseConstructorVisibilityBlocker::OwningStruct {
                    structure,
                    syntax: owner_syntax,
                }
            )
        );

        let all_visible = TestVisibility::new([owner_syntax, first_syntax, second_syntax]);
        assert_eq!(
            structures
                .memberwise_constructor_visibility(structure, &all_visible)
                .unwrap(),
            MemberwiseConstructorVisibility::Visible(
                structures.definition(structure).unwrap().constructor()
            )
        );
    }

    #[test]
    fn a_visible_scrap_reference_does_not_promote_its_invisible_leaf_field() {
        let program = SemanticProgramID::fresh();
        let mut structures = StructStore::new(program);
        let spans = test_spans(7);
        let structure = structures.reserve_structure();
        let owner_syntax = SyntaxID::new(program, 0);
        let leaf_syntax = SyntaxID::new(program, 1);
        let reference =
            StructFieldScrapReferenceSource::new(0, spans[3], 4, "private fields".to_owned());
        let definition = StructFieldScrapDefinitionSource::new(
            1,
            2,
            spans[4],
            "private fields".to_owned(),
            spans[5],
        );
        let private_field = StoredField::new(
            FieldID::new(structure, 0),
            StructFieldSource::new(
                leaf_syntax,
                vec![StructFieldScrapExpansion::new(
                    reference.clone(),
                    definition.clone(),
                )],
            ),
            "secret".to_owned(),
            StoredFieldSyntaxSpans::new(spans[6], spans[6], spans[6], spans[6]),
            StoredFieldMutability::Immutable,
        );
        structures
            .define_structure(StructDefinition::new(
                structure,
                owner_syntax,
                "PublicEnvelope".to_owned(),
                spans[0],
                spans[1],
                vec![private_field],
            ))
            .unwrap();

        // This client sees the owner and its scrap reference in code block 0,
        // but not the leaf declaration contributed from the definition in code
        // block 1. The production policy receives only declaration syntax;
        // recording reference visibility separately proves that expansion-site
        // visibility cannot accidentally substitute for leaf visibility.
        //
        let client_visibility = TestVisibility::new([owner_syntax])
            .with_visible_scrap_reference(reference.code_block_index(), reference.token_index());
        assert!(client_visibility.is_scrap_reference_visible(&reference));
        assert_ne!(reference.code_block_index(), definition.code_block_index());
        assert!(!client_visibility.is_declaration_visible(leaf_syntax));
        assert!(structures
            .visible_field_named(structure, "secret", &client_visibility)
            .unwrap()
            .is_none());
        assert_eq!(
            structures
                .memberwise_constructor_visibility(structure, &client_visibility)
                .unwrap(),
            MemberwiseConstructorVisibility::Blocked(
                MemberwiseConstructorVisibilityBlocker::StoredField {
                    field: FieldID::new(structure, 0),
                    syntax: leaf_syntax,
                }
            )
        );
    }

    #[test]
    #[should_panic(expected = "one type per indexed field")]
    fn signature_construction_rejects_a_field_count_mismatch() {
        let program = SemanticProgramID::fresh();
        let mut structures = StructStore::new(program);
        let mut types = TypeStore::new(program);
        let structure = structures.reserve_structure();
        let spans = test_spans(3);
        define_single_field_structure(
            &mut structures,
            program,
            structure,
            0,
            "One",
            "field",
            spans[0],
        );
        let declaration = test_declaration_reference(program, 0);
        let checked_type = types.intern_test_struct_type(structure, declaration, "One");

        let _ = StructSignature::new(
            &structures,
            &types,
            structures.definition(structure).unwrap(),
            declaration,
            checked_type,
            [],
        );
    }

    #[test]
    fn invalid_or_foreign_definitions_leave_the_reserved_slot_unpublished() {
        let program = SemanticProgramID::fresh();
        let foreign_program = SemanticProgramID::fresh();
        let mut store = StructStore::new(program);
        let structure = store.reserve_structure();
        let spans = test_spans(8);
        let foreign_syntax_definition = StructDefinition::new(
            structure,
            SyntaxID::new(foreign_program, 0),
            "Broken".to_owned(),
            spans[0],
            spans[1],
            Vec::new(),
        );

        assert!(matches!(
            store.define_structure(foreign_syntax_definition),
            Err(StructStoreError::ForeignStructSyntax { .. })
        ));
        assert!(matches!(
            store.definition(structure),
            Err(StructStoreError::ReservedStructure { .. })
        ));

        store
            .define_structure(StructDefinition::new(
                structure,
                SyntaxID::new(program, 0),
                "Valid".to_owned(),
                spans[0],
                spans[1],
                Vec::new(),
            ))
            .unwrap();
        assert!(matches!(
            store.define_structure(StructDefinition::new(
                structure,
                SyntaxID::new(program, 1),
                "Second".to_owned(),
                spans[2],
                spans[3],
                Vec::new(),
            )),
            Err(StructStoreError::StructureAlreadyDefined { .. })
        ));
        assert!(matches!(
            store.field(FieldID::new(StructID::new(foreign_program, 0), 0)),
            Err(StructStoreError::ForeignField { .. })
        ));
    }

    fn define_single_field_structure(
        store: &mut StructStore,
        program: SemanticProgramID,
        structure: StructID,
        syntax_index: usize,
        structure_name: &str,
        field_name: &str,
        span: Span,
    ) {
        let field_syntax = SyntaxID::new(program, syntax_index + 1);
        let field = StoredField::new(
            FieldID::new(structure, 0),
            StructFieldSource::new(field_syntax, Vec::new()),
            field_name.to_owned(),
            StoredFieldSyntaxSpans::new(span, span, span, span),
            StoredFieldMutability::Immutable,
        );
        store
            .define_structure(StructDefinition::new(
                structure,
                SyntaxID::new(program, syntax_index),
                structure_name.to_owned(),
                span,
                span,
                vec![field],
            ))
            .unwrap();
    }

    fn test_stored_field(
        program: SemanticProgramID,
        structure: StructID,
        ordinal: usize,
        syntax_index: usize,
        name: &str,
        span: Span,
        mutability: StoredFieldMutability,
    ) -> StoredField {
        StoredField::new(
            FieldID::new(structure, ordinal),
            StructFieldSource::new(SyntaxID::new(program, syntax_index), Vec::new()),
            name.to_owned(),
            StoredFieldSyntaxSpans::new(span, span, span, span),
            mutability,
        )
    }

    fn test_declaration_reference(program: SemanticProgramID, index: usize) -> DeclRef {
        DeclRef::new(
            DeclContentID::new(program, index),
            SubstitutionEnvironmentID::new(program, 0),
        )
    }

    struct TestVisibility {
        visible_declarations: HashSet<SyntaxID>,
        visible_scrap_references: HashSet<(usize, usize)>,
    }

    impl TestVisibility {
        fn new(visible: impl IntoIterator<Item = SyntaxID>) -> Self {
            Self {
                visible_declarations: visible.into_iter().collect(),
                visible_scrap_references: HashSet::new(),
            }
        }

        fn with_visible_scrap_reference(
            mut self,
            code_block_index: usize,
            token_index: usize,
        ) -> Self {
            self.visible_scrap_references
                .insert((code_block_index, token_index));
            self
        }

        fn is_scrap_reference_visible(&self, reference: &StructFieldScrapReferenceSource) -> bool {
            self.visible_scrap_references
                .contains(&(reference.code_block_index(), reference.token_index()))
        }
    }

    impl DeclarationVisibility for TestVisibility {
        fn is_declaration_visible(&self, syntax: SyntaxID) -> bool {
            self.visible_declarations.contains(&syntax)
        }
    }

    fn test_spans(count: usize) -> Vec<Span> {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("struct-store-test.lace", "x".repeat(count));
        let source = sources.source(source_id).expect("test source should exist");

        (0..count)
            .map(|offset| {
                source
                    .span(BytePosition::new(offset), BytePosition::new(offset + 1))
                    .expect("each test byte should form a valid span")
            })
            .collect()
    }
}
