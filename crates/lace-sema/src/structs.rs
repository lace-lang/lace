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

use std::collections::HashSet;
use std::error::Error;
use std::fmt;

use lace_source::Span;

use crate::{FieldID, SemanticProgramID, StructConstructorID, StructID, SyntaxID};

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
    mutability: StoredFieldMutability,
}

impl StoredField {
    pub(crate) fn new(
        id: FieldID,
        source: StructFieldSource,
        name: String,
        span: Span,
        name_span: Span,
        annotation_span: Span,
        mutability: StoredFieldMutability,
    ) -> Self {
        Self {
            id,
            source,
            name,
            span,
            name_span,
            annotation_span,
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

// The public semantic contract cannot inspect a successful struct inventory
// until field-signature checking is implemented. These white-box tests protect
// the lower indexing boundary in the meantime: identity is owner-qualified,
// provenance remains ordered, and validation publishes definitions atomically.
//

#[cfg(test)]
mod tests {
    use lace_source::{BytePosition, SourceManager};

    use super::*;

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
            spans[6],
            spans[7],
            spans[8],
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
            span,
            span,
            span,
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
