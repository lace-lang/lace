//! Nominal product definitions in generic LIR.
//!
//! A struct's identity is nominal: two definitions remain different even when
//! every field has the same spelling and type. Fields are not a second flat
//! arena. Their identity is the pair of their owning struct and declaration
//! ordinal, which makes projection and update validation local to one product
//! definition and prevents an equal-looking foreign field from aliasing it.
//!
//! This layer retains logical field types and order, including `Unit` fields.
//! It does not choose byte offsets, erase zero-sized storage, or define an ABI;
//! those decisions belong to physical lowering after specialization.
//!

use lace_source::Span;

use crate::{GenericLIRDeclarationID, GenericLIRProgramID, GenericLIRType, GenericLIRValueID};

/// Identifies one nominal struct definition owned by a generic-LIR program.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRStructID {
    pub(crate) owner: GenericLIRProgramID,
    index: usize,
}

impl GenericLIRStructID {
    /// Creates the identity for one exact struct arena slot.
    ///
    pub(crate) const fn new(owner: GenericLIRProgramID, index: usize) -> Self {
        Self { owner, index }
    }

    /// Returns the stable arena index within the owning program.
    ///
    pub const fn index(self) -> usize {
        self.index
    }
}

/// Identifies one stored field by its nominal owner and declaration ordinal.
///
/// The struct identity transitively carries the generic-LIR program owner, so
/// the pair cannot accidentally resolve a same-position field in another
/// nominal definition or another program.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct GenericLIRFieldID {
    structure: GenericLIRStructID,
    ordinal: usize,
}

impl GenericLIRFieldID {
    /// Creates the field identity at one validated owner-local position.
    ///
    pub(crate) const fn new(structure: GenericLIRStructID, ordinal: usize) -> Self {
        Self { structure, ordinal }
    }

    /// Returns the nominal definition that owns this field.
    ///
    pub const fn structure(self) -> GenericLIRStructID {
        self.structure
    }

    /// Returns the field's zero-based declaration position within its owner.
    ///
    pub const fn ordinal(self) -> usize {
        self.ordinal
    }
}

/// One exact field operand of a generic-LIR struct construction.
///
/// Field identity is intentionally redundant with vector position. That
/// redundancy lets publication validation reject omitted, reordered, or
/// foreign same-shaped fields before later aggregate operations consume the
/// instruction. `value` remains an ordinary typed SSA operand, including for
/// logical `Unit` fields that a physical backend may eventually erase.
///
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GenericLIRStructFieldInitializer {
    pub(crate) field: GenericLIRFieldID,
    pub(crate) value: GenericLIRValueID,
}

impl GenericLIRStructFieldInitializer {
    /// Returns the exact nominal field initialized by this operand.
    ///
    pub const fn field(self) -> GenericLIRFieldID {
        self.field
    }

    /// Returns the typed SSA value assigned to the field.
    ///
    pub const fn value(self) -> GenericLIRValueID {
        self.value
    }
}

/// Whether a stored field permits replacement after construction.
///
/// This is source-level place meaning, not a claim about physical storage.
/// Replacing a mutable field will also require a writable base place when field
/// operations are introduced.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum GenericLIRStoredFieldMutability {
    /// A `let` field that can be initialized but not subsequently replaced.
    ///
    Immutable,
    /// A `var` field whose value may be replaced through a writable base.
    ///
    Mutable,
}

impl GenericLIRStoredFieldMutability {
    /// Returns the canonical source introducer represented by this value.
    ///
    pub const fn introducer_spelling(self) -> &'static str {
        match self {
            Self::Immutable => "let",
            Self::Mutable => "var",
        }
    }

    /// Reports whether the declaration permits replacing this field's value.
    ///
    pub const fn permits_replacement(self) -> bool {
        matches!(self, Self::Mutable)
    }
}

/// One complete stored-field definition in a nominal generic-LIR struct.
///
/// The record keeps source evidence for later diagnostics while `id` and
/// `declared_type` carry the semantic contract consumed by aggregate
/// operations. Fields are stored in ordinal order by their owner.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRStoredField {
    pub(crate) id: GenericLIRFieldID,
    pub(crate) name: String,
    pub(crate) source_span: Span,
    pub(crate) name_span: Span,
    pub(crate) annotation_span: Span,
    pub(crate) declared_type: GenericLIRType,
    pub(crate) mutability: GenericLIRStoredFieldMutability,
}

impl GenericLIRStoredField {
    /// Returns this field's exact nominal owner and ordinal.
    ///
    pub const fn id(&self) -> GenericLIRFieldID {
        self.id
    }

    /// Returns the owner-local field spelling.
    ///
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source extent of the complete field declaration.
    ///
    pub const fn source_span(&self) -> Span {
        self.source_span
    }

    /// Returns the source extent of the field name.
    ///
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns the source extent of the field's written type annotation.
    ///
    pub const fn annotation_span(&self) -> Span {
        self.annotation_span
    }

    /// Returns the alias-normalized logical type stored in this field.
    ///
    pub const fn declared_type(&self) -> GenericLIRType {
        self.declared_type
    }

    /// Returns whether the field has `let` or `var` replacement semantics.
    ///
    pub const fn mutability(&self) -> GenericLIRStoredFieldMutability {
        self.mutability
    }
}

/// One complete nominal product definition in generic LIR.
///
/// `declaration` connects the definition to ordinary module and name identity,
/// while `type_` is the canonical nominal term used to type runtime values.
/// The field sequence is complete and ordered; publication validation checks
/// every redundant owner, ordinal, and type relation before the program can
/// escape.
///
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GenericLIRStructDefinition {
    pub(crate) id: GenericLIRStructID,
    pub(crate) declaration: GenericLIRDeclarationID,
    pub(crate) type_: GenericLIRType,
    pub(crate) source_span: Span,
    pub(crate) name_span: Span,
    /// Field count copied from the indexed definition before type-fact joining.
    ///
    /// The separately retained count lets publication validation detect a
    /// lowering bug that drops a prefix or suffix while assembling `fields`.
    /// Clients consume the validated field slice rather than this checksum.
    ///
    pub(crate) indexed_field_count: usize,
    pub(crate) fields: Vec<GenericLIRStoredField>,
}

impl GenericLIRStructDefinition {
    /// Returns this definition's owner-qualified nominal identity.
    ///
    pub const fn id(&self) -> GenericLIRStructID {
        self.id
    }

    /// Returns the exact declaration-content layer that denotes this struct.
    ///
    pub const fn declaration(&self) -> GenericLIRDeclarationID {
        self.declaration
    }

    /// Returns the canonical nominal type used by fields and runtime values.
    ///
    pub const fn type_(&self) -> GenericLIRType {
        self.type_
    }

    /// Returns the source extent of the complete struct declaration.
    ///
    pub const fn source_span(&self) -> Span {
        self.source_span
    }

    /// Returns the source extent of the declared nominal name.
    ///
    pub const fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns complete stored fields in declaration order.
    ///
    pub fn fields(&self) -> &[GenericLIRStoredField] {
        &self.fields
    }

    /// Resolves one exact owner-qualified field in this nominal definition.
    ///
    /// Owner, ordinal, and stored identity must all agree. Validation and
    /// dumping share this operation so neither can accidentally accept a field
    /// from an equal-shaped foreign nominal definition.
    pub fn field(&self, field: GenericLIRFieldID) -> Option<&GenericLIRStoredField> {
        (field.structure() == self.id)
            .then(|| self.fields.get(field.ordinal()))
            .flatten()
            .filter(|stored| stored.id() == field)
    }
}
