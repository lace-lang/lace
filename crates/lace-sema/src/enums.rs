//! Program-owned nominal enum definitions and case identities.
//!
//! An enum's declaration name participates in ordinary lexical lookup, but its
//! cases do not. [`EnumStore`] instead gives each declaration one owner-qualified
//! [`EnumID`] and each flattened case the pair of that owner and its source-order
//! ordinal. These identities describe closed-sum meaning independently of any
//! physical tag representation chosen by lowering.
//!
//! Literate enum-body scraps can splice cases into the owner-local sequence.
//! [`EnumCaseSource`] retains both the indexed leaf syntax and every
//! reference-to-definition edge that reached it. Flattening therefore does not
//! erase the evidence required by visibility or diagnostics.
//!
//! Visibility and coverage are projections over the complete compiler-owned
//! definition. The declaration-only store can conservatively project every
//! visible source case. A checked program refines that view to visible cases
//! that may be inhabited plus one opaque fact about hidden alternatives that
//! may be inhabited. Neither projection exposes hidden names, counts,
//! identities, or source coordinates.

use std::collections::HashMap;
use std::error::Error;
use std::fmt;

use lace_source::Span;

use crate::{DeclarationVisibility, EnumCaseID, EnumID, SemanticProgramID, SyntaxID};

/// Source coordinates for one enum-body scrap reference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCaseScrapReferenceSource {
    code_block_index: usize,
    span: Span,
    token_index: usize,
    raw_name: String,
}

impl EnumCaseScrapReferenceSource {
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
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the exact source extent of the reference token.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the reference token's index within its lexical code block.
    pub fn token_index(&self) -> usize {
        self.token_index
    }

    /// Returns the exact scrap-name text between the reference delimiters.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }
}

/// Source coordinates for the scrap definition selected by one expansion step.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCaseScrapDefinitionSource {
    code_block_index: usize,
    introduction_token_index: usize,
    introduction_span: Span,
    raw_name: String,
    body_span: Span,
}

impl EnumCaseScrapDefinitionSource {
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
    pub fn code_block_index(&self) -> usize {
        self.code_block_index
    }

    /// Returns the definition introducer's token index in its lexical block.
    pub fn introduction_token_index(&self) -> usize {
        self.introduction_token_index
    }

    /// Returns the exact source extent of the definition introduction token.
    pub fn introduction_span(&self) -> Span {
        self.introduction_span
    }

    /// Returns the exact scrap-name text written on the definition.
    pub fn raw_name(&self) -> &str {
        &self.raw_name
    }

    /// Returns the source extent parsed as this definition's case sequence.
    pub fn body_span(&self) -> Span {
        self.body_span
    }
}

/// One reference-to-definition edge on an enum case's expansion path.
///
/// Paths run from the owning enum body toward the definition containing the
/// leaf case. A direct case has no edges.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCaseScrapExpansion {
    reference: EnumCaseScrapReferenceSource,
    definition: EnumCaseScrapDefinitionSource,
}

impl EnumCaseScrapExpansion {
    pub(crate) fn new(
        reference: EnumCaseScrapReferenceSource,
        definition: EnumCaseScrapDefinitionSource,
    ) -> Self {
        Self {
            reference,
            definition,
        }
    }

    /// Returns the reference site represented by this edge.
    pub fn reference(&self) -> &EnumCaseScrapReferenceSource {
        &self.reference
    }

    /// Returns the selected definition contributing the next body sequence.
    pub fn definition(&self) -> &EnumCaseScrapDefinitionSource {
        &self.definition
    }
}

/// Exact leaf syntax and literate-expansion provenance for one enum case.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCaseSource {
    syntax: SyntaxID,
    expansion_path: Box<[EnumCaseScrapExpansion]>,
}

impl EnumCaseSource {
    pub(crate) fn new(syntax: SyntaxID, expansion_path: Vec<EnumCaseScrapExpansion>) -> Self {
        Self {
            syntax,
            expansion_path: expansion_path.into_boxed_slice(),
        }
    }

    /// Returns the indexed syntax occurrence for the leaf case declaration.
    pub fn syntax(&self) -> SyntaxID {
        self.syntax
    }

    /// Returns expansion edges from the owning body toward the leaf case.
    pub fn expansion_path(&self) -> &[EnumCaseScrapExpansion] {
        &self.expansion_path
    }

    /// Reports whether the case was written directly in its enum body.
    pub fn is_direct(&self) -> bool {
        self.expansion_path.is_empty()
    }
}

/// Indexed identity and source provenance for one enum case.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCase {
    id: EnumCaseID,
    source: EnumCaseSource,
    name: String,
    span: Span,
    name_span: Span,
}

impl EnumCase {
    pub(crate) fn new(
        id: EnumCaseID,
        source: EnumCaseSource,
        name: String,
        span: Span,
        name_span: Span,
    ) -> Self {
        Self {
            id,
            source,
            name,
            span,
            name_span,
        }
    }

    /// Returns this case's owner-qualified flattened identity.
    pub fn id(&self) -> EnumCaseID {
        self.id
    }

    /// Returns exact syntax and scrap-expansion provenance for this case.
    pub fn source(&self) -> &EnumCaseSource {
        &self.source
    }

    /// Returns the owner-local case spelling.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source extent of the complete case declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source extent of the case name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }
}

/// Immutable indexed definition of one nominal enum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumDefinition {
    id: EnumID,
    syntax: SyntaxID,
    name: String,
    span: Span,
    name_span: Span,
    cases: Box<[EnumCase]>,
}

impl EnumDefinition {
    pub(crate) fn new(
        id: EnumID,
        syntax: SyntaxID,
        name: String,
        span: Span,
        name_span: Span,
        cases: Vec<EnumCase>,
    ) -> Self {
        Self {
            id,
            syntax,
            name,
            span,
            name_span,
            cases: cases.into_boxed_slice(),
        }
    }

    /// Returns this declaration's owner-qualified nominal identity.
    pub fn id(&self) -> EnumID {
        self.id
    }

    /// Returns the indexed syntax occurrence for the enum declaration.
    pub fn syntax(&self) -> SyntaxID {
        self.syntax
    }

    /// Returns the declared nominal type name.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Returns the source extent of the complete enum declaration.
    pub fn span(&self) -> Span {
        self.span
    }

    /// Returns the source extent of the declared enum name.
    pub fn name_span(&self) -> Span {
        self.name_span
    }

    /// Returns cases in flattened declaration order.
    pub fn cases(&self) -> &[EnumCase] {
        &self.cases
    }
}

/// Visibility-safe coverage inventory for one enum use site.
///
/// This is not a lookup inventory: an impossible but visible case remains
/// nameable for the focused unreachable-pattern diagnostic, while it is absent
/// here because it contributes no value to exhaustiveness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumCaseUseSiteInventory {
    enumeration: EnumID,
    visible_potentially_inhabited_cases: Box<[EnumCaseID]>,
    has_additional_potentially_inhabited_cases: bool,
}

impl EnumCaseUseSiteInventory {
    #[cfg(test)]
    pub(crate) fn for_test(
        enumeration: EnumID,
        visible_potentially_inhabited_cases: impl Into<Box<[EnumCaseID]>>,
        has_additional_potentially_inhabited_cases: bool,
    ) -> Self {
        Self {
            enumeration,
            visible_potentially_inhabited_cases: visible_potentially_inhabited_cases.into(),
            has_additional_potentially_inhabited_cases,
        }
    }

    /// Returns the nominal enum being viewed.
    pub fn enum_id(&self) -> EnumID {
        self.enumeration
    }

    /// Returns visible cases that may contribute values to coverage.
    ///
    /// The sequence contains conservative unknowns as well as cases with a
    /// concrete construction witness. Absence proves that a visible case is
    /// uninhabited; presence does not expose its payload evidence.
    pub fn visible_potentially_inhabited_cases(&self) -> &[EnumCaseID] {
        &self.visible_potentially_inhabited_cases
    }

    /// Reports opaquely whether a hidden case may contribute to coverage.
    ///
    /// `true` includes conservative unknowns as well as proven construction
    /// witnesses. The flag deliberately reveals no hidden count, identity,
    /// spelling, source location, or payload evidence.
    pub fn has_additional_potentially_inhabited_cases(&self) -> bool {
        self.has_additional_potentially_inhabited_cases
    }
}

/// A malformed, foreign, or incomplete request at the enum-store boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EnumStoreError {
    ForeignEnum {
        enumeration: EnumID,
    },
    UnknownEnum {
        enumeration: EnumID,
    },
    ReservedEnum {
        enumeration: EnumID,
    },
    EnumAlreadyDefined {
        enumeration: EnumID,
    },
    /// The injected use-site policy hides the owning enum declaration.
    EnumNotVisible {
        enumeration: EnumID,
    },
    ForeignEnumSyntax {
        enumeration: EnumID,
        syntax: SyntaxID,
    },
    ForeignCase {
        case: EnumCaseID,
    },
    CaseOwnerMismatch {
        enumeration: EnumID,
        case: EnumCaseID,
    },
    CaseOrdinalMismatch {
        case: EnumCaseID,
        expected: usize,
    },
    ForeignCaseSyntax {
        case: EnumCaseID,
        syntax: SyntaxID,
    },
    DuplicateCaseName {
        enumeration: EnumID,
        first: EnumCaseID,
        duplicate: EnumCaseID,
        name: String,
    },
    UnknownCase {
        case: EnumCaseID,
    },
}

impl fmt::Display for EnumStoreError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignEnum { enumeration } => {
                write!(formatter, "enum {enumeration:?} belongs to another program")
            }
            Self::UnknownEnum { enumeration } => {
                write!(
                    formatter,
                    "enum {enumeration:?} is not reserved in this store"
                )
            }
            Self::ReservedEnum { enumeration } => {
                write!(formatter, "enum {enumeration:?} has not been defined yet")
            }
            Self::EnumAlreadyDefined { enumeration } => {
                write!(formatter, "enum {enumeration:?} is already defined")
            }
            Self::EnumNotVisible { enumeration } => {
                write!(
                    formatter,
                    "enum {enumeration:?} is not visible at this use site"
                )
            }
            Self::ForeignEnumSyntax {
                enumeration,
                syntax,
            } => write!(
                formatter,
                "enum {enumeration:?} uses syntax {syntax:?} from another program"
            ),
            Self::ForeignCase { case } => {
                write!(formatter, "enum case {case:?} belongs to another program")
            }
            Self::CaseOwnerMismatch { enumeration, case } => write!(
                formatter,
                "enum case {case:?} is not owned by enum {enumeration:?}"
            ),
            Self::CaseOrdinalMismatch { case, expected } => write!(
                formatter,
                "enum case {case:?} does not occupy expected ordinal {expected}"
            ),
            Self::ForeignCaseSyntax { case, syntax } => write!(
                formatter,
                "enum case {case:?} uses syntax {syntax:?} from another program"
            ),
            Self::DuplicateCaseName {
                enumeration, name, ..
            } => write!(
                formatter,
                "enum {enumeration:?} contains duplicate case name `{name}`"
            ),
            Self::UnknownCase { case } => {
                write!(formatter, "enum case {case:?} is not defined in this store")
            }
        }
    }
}

impl Error for EnumStoreError {}

/// Owner-qualified inventory of indexed nominal enum definitions.
///
/// Reservation lets declaration and type inventories refer to the nominal
/// owner before body scraps are flattened. Definition publishes one complete
/// validated case sequence atomically.
#[derive(Debug, Eq, PartialEq)]
pub struct EnumStore {
    program: SemanticProgramID,
    enumerations: Vec<Option<EnumDefinition>>,
}

impl EnumStore {
    pub(crate) fn new(program: SemanticProgramID) -> Self {
        Self {
            program,
            enumerations: Vec::new(),
        }
    }

    pub(crate) fn program(&self) -> SemanticProgramID {
        self.program
    }

    pub(crate) fn all_reserved_enums_are_defined(&self) -> bool {
        self.enumerations.iter().all(Option::is_some)
    }

    pub(crate) fn reserve_enum(&mut self) -> EnumID {
        let enumeration = EnumID::new(self.program, self.enumerations.len());
        self.enumerations.push(None);
        enumeration
    }

    pub(crate) fn define_enum(&mut self, definition: EnumDefinition) -> Result<(), EnumStoreError> {
        self.validate_definition(&definition)?;
        let slot = self
            .enumerations
            .get_mut(definition.id().index())
            .expect("a validated enum definition has one reserved local slot");
        *slot = Some(definition);
        Ok(())
    }

    /// Returns the number of completely defined nominal enums.
    pub fn definition_count(&self) -> usize {
        self.enumerations
            .iter()
            .filter(|entry| entry.is_some())
            .count()
    }

    /// Reports whether this store contains no completely defined enums.
    pub fn is_empty(&self) -> bool {
        self.definition_count() == 0
    }

    /// Iterates over completely defined enums in identity order.
    pub fn definitions(&self) -> impl Iterator<Item = &EnumDefinition> {
        self.enumerations.iter().filter_map(Option::as_ref)
    }

    /// Returns the definition selected by one nominal enum identity.
    pub fn definition(&self, enumeration: EnumID) -> Result<&EnumDefinition, EnumStoreError> {
        if !enumeration.belongs_to(self.program) {
            return Err(EnumStoreError::ForeignEnum { enumeration });
        }
        self.enumerations
            .get(enumeration.index())
            .ok_or(EnumStoreError::UnknownEnum { enumeration })?
            .as_ref()
            .ok_or(EnumStoreError::ReservedEnum { enumeration })
    }

    /// Resolves one case through its owner and flattened ordinal.
    pub fn case(&self, case: EnumCaseID) -> Result<&EnumCase, EnumStoreError> {
        if !case.belongs_to(self.program) {
            return Err(EnumStoreError::ForeignCase { case });
        }
        self.definition(case.owner())?
            .cases()
            .get(case.ordinal())
            .filter(|stored| stored.id() == case)
            .ok_or(EnumStoreError::UnknownCase { case })
    }

    /// Finds one owner-local case spelling without crossing enum boundaries.
    pub fn case_named(
        &self,
        enumeration: EnumID,
        name: &str,
    ) -> Result<Option<&EnumCase>, EnumStoreError> {
        Ok(self
            .definition(enumeration)?
            .cases()
            .iter()
            .find(|case| case.name() == name))
    }

    /// Finds one visible owner-local case spelling at a semantic use site.
    ///
    /// Hidden and nonexistent spellings both appear absent, preventing an
    /// opaque scrap from leaking case details through lookup behavior.
    pub fn visible_case_named<V: DeclarationVisibility + ?Sized>(
        &self,
        enumeration: EnumID,
        name: &str,
        visibility: &V,
    ) -> Result<Option<&EnumCase>, EnumStoreError> {
        let definition = self.definition(enumeration)?;
        if !visibility.is_declaration_visible(definition.syntax()) {
            return Err(EnumStoreError::EnumNotVisible { enumeration });
        }
        Ok(self
            .case_named(enumeration, name)?
            .filter(|case| visibility.is_declaration_visible(case.source().syntax())))
    }

    /// Conservatively projects the compiler-owned source inventory.
    ///
    /// The declaration store does not own checked payload types, so this
    /// low-level view treats every source case as potentially inhabited. Match
    /// checking and downstream clients with a [`crate::CheckedProgram`] should
    /// use its inhabitation-aware projection instead.
    pub fn case_use_site_inventory<V: DeclarationVisibility + ?Sized>(
        &self,
        enumeration: EnumID,
        visibility: &V,
    ) -> Result<EnumCaseUseSiteInventory, EnumStoreError> {
        self.potentially_inhabited_case_use_site_inventory(enumeration, visibility, |_| true)
    }

    /// Projects only cases not disproved by compiler-owned inhabitation evidence.
    ///
    /// The predicate runs inside the complete enum boundary, before visibility
    /// projection. A hidden case that is not disproved contributes only the
    /// aggregate remainder bit; its identity is never returned to the use-site
    /// client.
    pub(crate) fn potentially_inhabited_case_use_site_inventory<
        V: DeclarationVisibility + ?Sized,
        I: FnMut(EnumCaseID) -> bool,
    >(
        &self,
        enumeration: EnumID,
        visibility: &V,
        mut may_be_inhabited: I,
    ) -> Result<EnumCaseUseSiteInventory, EnumStoreError> {
        let definition = self.definition(enumeration)?;
        if !visibility.is_declaration_visible(definition.syntax()) {
            return Err(EnumStoreError::EnumNotVisible { enumeration });
        }
        let mut visible_potentially_inhabited_cases = Vec::new();
        let mut has_additional_potentially_inhabited_cases = false;
        for case in definition.cases() {
            if !may_be_inhabited(case.id()) {
                continue;
            }
            if visibility.is_declaration_visible(case.source().syntax()) {
                visible_potentially_inhabited_cases.push(case.id());
            } else {
                has_additional_potentially_inhabited_cases = true;
            }
        }
        Ok(EnumCaseUseSiteInventory {
            enumeration,
            visible_potentially_inhabited_cases: visible_potentially_inhabited_cases
                .into_boxed_slice(),
            has_additional_potentially_inhabited_cases,
        })
    }

    fn validate_definition(&self, definition: &EnumDefinition) -> Result<(), EnumStoreError> {
        let enumeration = definition.id();
        if !enumeration.belongs_to(self.program) {
            return Err(EnumStoreError::ForeignEnum { enumeration });
        }
        match self.enumerations.get(enumeration.index()) {
            None => return Err(EnumStoreError::UnknownEnum { enumeration }),
            Some(Some(_)) => return Err(EnumStoreError::EnumAlreadyDefined { enumeration }),
            Some(None) => {}
        }
        if !definition.syntax().belongs_to(self.program) {
            return Err(EnumStoreError::ForeignEnumSyntax {
                enumeration,
                syntax: definition.syntax(),
            });
        }

        let mut case_names = HashMap::new();
        for (expected, case) in definition.cases().iter().enumerate() {
            let case_id = case.id();
            if !case_id.belongs_to(self.program) {
                return Err(EnumStoreError::ForeignCase { case: case_id });
            }
            if case_id.owner() != enumeration {
                return Err(EnumStoreError::CaseOwnerMismatch {
                    enumeration,
                    case: case_id,
                });
            }
            if case_id.ordinal() != expected {
                return Err(EnumStoreError::CaseOrdinalMismatch {
                    case: case_id,
                    expected,
                });
            }
            let syntax = case.source().syntax();
            if !syntax.belongs_to(self.program) {
                return Err(EnumStoreError::ForeignCaseSyntax {
                    case: case_id,
                    syntax,
                });
            }
            if let Some(first) = case_names.get(case.name()) {
                return Err(EnumStoreError::DuplicateCaseName {
                    enumeration,
                    first: *first,
                    duplicate: case_id,
                    name: case.name().to_owned(),
                });
            }
            case_names.insert(case.name(), case_id);
        }

        Ok(())
    }
}

// Integration contracts exercise enum meaning through complete checked
// programs. These focused tests protect the store's atomic owner boundary and
// the non-leaking visibility projection beneath that public seam.
#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use lace_source::{BytePosition, SourceManager};

    use super::*;

    #[test]
    fn nominal_cases_and_visibility_views_remain_owner_qualified() {
        let program = SemanticProgramID::fresh();
        let mut store = EnumStore::new(program);
        let spans = test_spans(8);
        let direction = store.reserve_enum();
        let empty = store.reserve_enum();
        let north = EnumCaseID::new(direction, 0);
        let south = EnumCaseID::new(direction, 1);

        store
            .define_enum(EnumDefinition::new(
                direction,
                SyntaxID::new(program, 0),
                "Direction".to_owned(),
                spans[0],
                spans[1],
                vec![
                    EnumCase::new(
                        north,
                        EnumCaseSource::new(SyntaxID::new(program, 1), Vec::new()),
                        "North".to_owned(),
                        spans[2],
                        spans[3],
                    ),
                    EnumCase::new(
                        south,
                        EnumCaseSource::new(SyntaxID::new(program, 2), Vec::new()),
                        "South".to_owned(),
                        spans[4],
                        spans[5],
                    ),
                ],
            ))
            .unwrap();
        store
            .define_enum(EnumDefinition::new(
                empty,
                SyntaxID::new(program, 3),
                "Empty".to_owned(),
                spans[6],
                spans[7],
                Vec::new(),
            ))
            .unwrap();

        assert_eq!(store.case(north).unwrap().id().owner(), direction);
        assert_eq!(store.case(south).unwrap().id().ordinal(), 1);
        assert_eq!(
            store
                .definitions()
                .map(EnumDefinition::id)
                .collect::<Vec<_>>(),
            [direction, empty]
        );
        assert!(store.all_reserved_enums_are_defined());

        let selected = TestVisibility::new([
            SyntaxID::new(program, 0),
            SyntaxID::new(program, 1),
            SyntaxID::new(program, 3),
        ]);
        let inventory = store.case_use_site_inventory(direction, &selected).unwrap();
        assert_eq!(inventory.visible_potentially_inhabited_cases(), [north]);
        assert!(inventory.has_additional_potentially_inhabited_cases());
        let empty_inventory = store.case_use_site_inventory(empty, &selected).unwrap();
        assert!(empty_inventory
            .visible_potentially_inhabited_cases()
            .is_empty());
        assert!(!empty_inventory.has_additional_potentially_inhabited_cases());

        let hidden_owner = TestVisibility::new([SyntaxID::new(program, 1)]);
        assert_eq!(
            store.visible_case_named(direction, "North", &hidden_owner),
            Err(EnumStoreError::EnumNotVisible {
                enumeration: direction,
            })
        );
        assert_eq!(
            store.case_use_site_inventory(direction, &hidden_owner),
            Err(EnumStoreError::EnumNotVisible {
                enumeration: direction,
            })
        );
    }

    #[test]
    fn invalid_definitions_never_partially_publish_reserved_slots() {
        let program = SemanticProgramID::fresh();
        let foreign_program = SemanticProgramID::fresh();
        let mut store = EnumStore::new(program);
        let spans = test_spans(7);
        let enumeration = store.reserve_enum();

        let wrong_ordinal = EnumCaseID::new(enumeration, 1);
        assert_eq!(
            store.define_enum(EnumDefinition::new(
                enumeration,
                SyntaxID::new(program, 0),
                "Direction".to_owned(),
                spans[0],
                spans[1],
                vec![EnumCase::new(
                    wrong_ordinal,
                    EnumCaseSource::new(SyntaxID::new(program, 1), Vec::new()),
                    "North".to_owned(),
                    spans[2],
                    spans[3],
                )],
            )),
            Err(EnumStoreError::CaseOrdinalMismatch {
                case: wrong_ordinal,
                expected: 0,
            })
        );
        assert_eq!(
            store.definition(enumeration),
            Err(EnumStoreError::ReservedEnum { enumeration })
        );

        let first = EnumCaseID::new(enumeration, 0);
        let duplicate = EnumCaseID::new(enumeration, 1);
        assert_eq!(
            store.define_enum(EnumDefinition::new(
                enumeration,
                SyntaxID::new(program, 0),
                "Direction".to_owned(),
                spans[0],
                spans[1],
                vec![
                    EnumCase::new(
                        first,
                        EnumCaseSource::new(SyntaxID::new(program, 1), Vec::new()),
                        "North".to_owned(),
                        spans[2],
                        spans[3],
                    ),
                    EnumCase::new(
                        duplicate,
                        EnumCaseSource::new(SyntaxID::new(program, 2), Vec::new()),
                        "North".to_owned(),
                        spans[4],
                        spans[5],
                    ),
                ],
            )),
            Err(EnumStoreError::DuplicateCaseName {
                enumeration,
                first,
                duplicate,
                name: "North".to_owned(),
            })
        );
        assert_eq!(
            store.case(EnumCaseID::new(EnumID::new(foreign_program, 0), 0)),
            Err(EnumStoreError::ForeignCase {
                case: EnumCaseID::new(EnumID::new(foreign_program, 0), 0),
            })
        );

        store
            .define_enum(EnumDefinition::new(
                enumeration,
                SyntaxID::new(program, 0),
                "Direction".to_owned(),
                spans[0],
                spans[1],
                vec![EnumCase::new(
                    first,
                    EnumCaseSource::new(SyntaxID::new(program, 1), Vec::new()),
                    "North".to_owned(),
                    spans[2],
                    spans[3],
                )],
            ))
            .unwrap();
        assert_eq!(store.definition_count(), 1);
    }

    struct TestVisibility {
        visible: HashSet<SyntaxID>,
    }

    impl TestVisibility {
        fn new(visible: impl IntoIterator<Item = SyntaxID>) -> Self {
            Self {
                visible: visible.into_iter().collect(),
            }
        }
    }

    impl DeclarationVisibility for TestVisibility {
        fn is_declaration_visible(&self, syntax: SyntaxID) -> bool {
            self.visible.contains(&syntax)
        }
    }

    fn test_spans(count: usize) -> Vec<Span> {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("enum-store-test.lace", "x".repeat(count));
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
