//! Program-owned protocol propositions and the values that prove them.
//!
//! A protocol constructor is a nominal compile-time value attached to one
//! exact generic declaration. Applying its complete internal telescope yields
//! a canonical protocol-proposition type whose values are
//! conformance witnesses. The witness, in turn, records the implementation
//! declaration and the exact requirement implementations that justify the
//! proof. Keeping all three identities in one program-owned store prevents
//! source spellings, lookup order, or a structurally similar declaration in a
//! different checked program from standing in for semantic evidence.

use std::collections::{HashMap, HashSet};
use std::error::Error;
use std::fmt;

use crate::{
    CheckedTypeTerm, CompileTimeNormalForm, ConcreteValue, ConformanceWitnessID, DeclContentID,
    DeclContentKind, DeclRef, DeclarationIndex, NeutralCompileTimeTerm, ProtocolConstructorID,
    ProtocolPropositionID, SemanticProgramID, SubstitutionEnvironment, TypeID, TypeStore,
};

/// One nominal protocol proposition constructor.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ProtocolConstructor {
    declaration: DeclRef,
    parameter_count: usize,
    requirements: Box<[DeclContentID]>,
}

impl ProtocolConstructor {
    /// Returns the exact generic declaration denoted by this constructor.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns the full internal arity, including an interface's implicit `This`.
    pub fn parameter_count(&self) -> usize {
        self.parameter_count
    }

    /// Returns requirement content in protocol declaration order.
    pub fn requirements(&self) -> &[DeclContentID] {
        &self.requirements
    }
}

/// One canonical specialized protocol proposition.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ProtocolProposition {
    constructor: ProtocolConstructorID,
    declaration: DeclRef,
    arguments: Box<[CompileTimeNormalForm]>,
    checked_type: CheckedTypeTerm,
}

impl ProtocolProposition {
    /// Returns the nominal constructor being applied.
    pub fn constructor(&self) -> ProtocolConstructorID {
        self.constructor
    }

    /// Returns the inner protocol declaration under its exact specialization.
    ///
    /// This reference carries the substitution frame that binds the
    /// constructor's complete telescope. Selecting a requirement under the
    /// same environment therefore preserves the proposition's subject and
    /// every written interface argument.
    pub fn declaration(&self) -> DeclRef {
        self.declaration
    }

    /// Returns canonical arguments in full internal telescope order.
    pub fn arguments(&self) -> &[CompileTimeNormalForm] {
        &self.arguments
    }

    /// Returns this proposition as the type inhabited by its witnesses.
    pub fn checked_type(&self) -> CheckedTypeTerm {
        self.checked_type
    }
}

/// The implementation selected for one exact protocol requirement.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct RequirementImplementation {
    requirement: DeclRef,
    implementation: DeclRef,
}

impl RequirementImplementation {
    pub(crate) fn new(requirement: DeclRef, implementation: DeclRef) -> Self {
        Self {
            requirement,
            implementation,
        }
    }

    /// Returns the specialized protocol requirement being satisfied.
    pub fn requirement(self) -> DeclRef {
        self.requirement
    }

    /// Returns the declaration selected to satisfy that requirement.
    pub fn implementation(self) -> DeclRef {
        self.implementation
    }
}

/// One concrete proof of a specialized protocol proposition.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ConformanceWitness {
    proposition: ProtocolPropositionID,
    implementation: DeclRef,
    requirement_implementations: Box<[RequirementImplementation]>,
}

impl ConformanceWitness {
    /// Returns the proposition proved by this witness.
    pub fn proposition(&self) -> ProtocolPropositionID {
        self.proposition
    }

    /// Returns the exact conformance implementation selected for the proof.
    pub fn implementation(&self) -> DeclRef {
        self.implementation
    }

    /// Returns the specialization context of the selected implementation.
    pub fn substitutions(&self) -> crate::SubstitutionEnvironmentID {
        self.implementation.substitutions()
    }

    /// Returns implementations in the constructor's requirement order.
    pub fn requirement_implementations(&self) -> &[RequirementImplementation] {
        &self.requirement_implementations
    }
}

/// A malformed or foreign request at the protocol-store boundary.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProtocolStoreError {
    ForeignSemanticProgram,
    ForeignConstructorDeclaration {
        declaration: DeclRef,
    },
    UnknownConstructorDeclaration {
        declaration: DeclRef,
    },
    ExpectedGenericConstructor {
        declaration: DeclRef,
    },
    ConstructorParameterCountMismatch {
        declaration: DeclRef,
        expected: usize,
        actual: usize,
    },
    ForeignRequirement {
        requirement: DeclContentID,
    },
    UnknownRequirement {
        requirement: DeclContentID,
    },
    DuplicateRequirement {
        requirement: DeclContentID,
    },
    ConflictingConstructorDefinition {
        declaration: DeclRef,
    },
    ForeignProtocolConstructor {
        constructor: ProtocolConstructorID,
    },
    UnknownProtocolConstructor {
        constructor: ProtocolConstructorID,
    },
    ForeignPropositionDeclaration {
        declaration: DeclRef,
    },
    UnknownPropositionDeclaration {
        declaration: DeclRef,
    },
    ExpectedProtocolPropositionDeclaration {
        declaration: DeclRef,
    },
    PropositionDeclarationConstructorMismatch {
        declaration: DeclRef,
        constructor: ProtocolConstructorID,
    },
    PropositionDeclarationArgumentsMismatch {
        declaration: DeclRef,
        constructor: ProtocolConstructorID,
    },
    PropositionArgumentCountMismatch {
        constructor: ProtocolConstructorID,
        expected: usize,
        actual: usize,
    },
    ForeignPropositionArgumentType {
        argument_index: usize,
        type_id: TypeID,
    },
    UnknownPropositionArgumentType {
        argument_index: usize,
        type_id: TypeID,
    },
    PoisonedPropositionArgument {
        argument_index: usize,
        type_id: TypeID,
    },
    ForeignPropositionArgumentDeclaration {
        argument_index: usize,
        declaration: DeclRef,
    },
    UnknownPropositionArgumentDeclaration {
        argument_index: usize,
        declaration: DeclRef,
    },
    ForeignPropositionArgumentConstructor {
        argument_index: usize,
        constructor: ProtocolConstructorID,
    },
    UnknownPropositionArgumentConstructor {
        argument_index: usize,
        constructor: ProtocolConstructorID,
    },
    ForeignPropositionArgumentWitness {
        argument_index: usize,
        witness: ConformanceWitnessID,
    },
    UnknownPropositionArgumentWitness {
        argument_index: usize,
        witness: ConformanceWitnessID,
    },
    ForeignProtocolProposition {
        proposition: ProtocolPropositionID,
    },
    UnknownProtocolProposition {
        proposition: ProtocolPropositionID,
    },
    ForeignWitnessImplementation {
        implementation: DeclRef,
    },
    UnknownWitnessImplementation {
        implementation: DeclRef,
    },
    RequirementImplementationCountMismatch {
        proposition: ProtocolPropositionID,
        expected: usize,
        actual: usize,
    },
    UndeclaredRequirementImplementation {
        requirement: DeclRef,
    },
    ForeignRequirementReference {
        requirement: DeclRef,
    },
    UnknownRequirementReference {
        requirement: DeclRef,
    },
    ForeignRequirementImplementation {
        implementation: DeclRef,
    },
    UnknownRequirementImplementation {
        implementation: DeclRef,
    },
    ForeignConformanceWitness {
        witness: ConformanceWitnessID,
    },
    UnknownConformanceWitness {
        witness: ConformanceWitnessID,
    },
}

impl fmt::Display for ProtocolStoreError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ForeignSemanticProgram => {
                formatter.write_str("protocol operation crossed checked-program owners")
            }
            Self::ForeignConstructorDeclaration { .. }
            | Self::ForeignPropositionDeclaration { .. }
            | Self::ForeignRequirement { .. }
            | Self::ForeignProtocolConstructor { .. }
            | Self::ForeignPropositionArgumentType { .. }
            | Self::ForeignPropositionArgumentDeclaration { .. }
            | Self::ForeignPropositionArgumentConstructor { .. }
            | Self::ForeignPropositionArgumentWitness { .. }
            | Self::ForeignProtocolProposition { .. }
            | Self::ForeignWitnessImplementation { .. }
            | Self::ForeignRequirementReference { .. }
            | Self::ForeignRequirementImplementation { .. }
            | Self::ForeignConformanceWitness { .. } => {
                formatter.write_str("protocol identity belongs to another checked program")
            }
            Self::UnknownConstructorDeclaration { .. }
            | Self::UnknownPropositionDeclaration { .. }
            | Self::UnknownRequirement { .. }
            | Self::UnknownPropositionArgumentType { .. }
            | Self::UnknownPropositionArgumentDeclaration { .. }
            | Self::UnknownProtocolConstructor { .. }
            | Self::UnknownPropositionArgumentConstructor { .. }
            | Self::UnknownPropositionArgumentWitness { .. }
            | Self::UnknownProtocolProposition { .. }
            | Self::UnknownWitnessImplementation { .. }
            | Self::UnknownRequirementReference { .. }
            | Self::UnknownRequirementImplementation { .. }
            | Self::UnknownConformanceWitness { .. } => {
                formatter.write_str("protocol identity does not resolve in its checked program")
            }
            Self::ExpectedGenericConstructor { .. } => {
                formatter.write_str("protocol constructor declaration is not generic")
            }
            Self::ExpectedProtocolPropositionDeclaration { .. } => {
                formatter.write_str("protocol proposition declaration is not protocol content")
            }
            Self::PropositionDeclarationConstructorMismatch { .. } => formatter
                .write_str("protocol proposition declaration belongs to another constructor"),
            Self::PropositionDeclarationArgumentsMismatch { .. } => formatter.write_str(
                "protocol proposition declaration does not carry its canonical arguments",
            ),
            Self::ConstructorParameterCountMismatch {
                expected, actual, ..
            }
            | Self::PropositionArgumentCountMismatch {
                expected, actual, ..
            }
            | Self::RequirementImplementationCountMismatch {
                expected, actual, ..
            } => write!(
                formatter,
                "protocol structure expects {expected} entries but received {actual}"
            ),
            Self::DuplicateRequirement { .. } => {
                formatter.write_str("protocol requirement appears more than once")
            }
            Self::PoisonedPropositionArgument { .. } => formatter
                .write_str("poisoned recovery knowledge cannot identify a protocol proposition"),
            Self::ConflictingConstructorDefinition { .. } => formatter
                .write_str("protocol constructor declaration was registered with conflicting data"),
            Self::UndeclaredRequirementImplementation { .. } => {
                formatter.write_str("conformance map contains a requirement from another protocol")
            }
        }
    }
}

impl Error for ProtocolStoreError {}

/// Canonical protocol identities owned by one checked semantic program.
#[derive(Debug, Eq, PartialEq)]
pub struct ProtocolStore {
    program: SemanticProgramID,
    constructors: Vec<ProtocolConstructor>,
    constructor_ids: HashMap<DeclRef, ProtocolConstructorID>,
    propositions: Vec<ProtocolProposition>,
    proposition_ids:
        HashMap<(ProtocolConstructorID, Box<[CompileTimeNormalForm]>), ProtocolPropositionID>,
    witnesses: Vec<ConformanceWitness>,
    witness_ids: HashMap<ConformanceWitness, ConformanceWitnessID>,
}

impl ProtocolStore {
    pub(crate) fn new(program: SemanticProgramID) -> Self {
        Self {
            program,
            constructors: Vec::new(),
            constructor_ids: HashMap::new(),
            propositions: Vec::new(),
            proposition_ids: HashMap::new(),
            witnesses: Vec::new(),
            witness_ids: HashMap::new(),
        }
    }

    /// Returns whether all semantic inventories share this store's owner.
    pub(crate) fn shares_program_with(
        &self,
        types: &TypeStore,
        declarations: &DeclarationIndex,
    ) -> bool {
        types.belongs_to_program(self.program) && declarations.belongs_to_program(self.program)
    }

    /// Returns the number of nominal constructors registered in this program.
    pub fn constructor_count(&self) -> usize {
        self.constructors.len()
    }

    /// Iterates nominal constructors in their stable program-owned order.
    ///
    /// Whole-program representation gates need to inspect interface contracts
    /// even when no executable body references a conformance. Returning each
    /// exact identity with its record lets those clients query retained
    /// signatures without reconstructing IDs from declaration spellings or
    /// exposing the store's owner token.
    pub fn constructors(
        &self,
    ) -> impl ExactSizeIterator<Item = (ProtocolConstructorID, &ProtocolConstructor)> {
        let program = self.program;
        self.constructors
            .iter()
            .enumerate()
            .map(move |(index, constructor)| {
                (ProtocolConstructorID::new(program, index), constructor)
            })
    }

    /// Returns the number of canonical specialized propositions.
    pub fn proposition_count(&self) -> usize {
        self.propositions.len()
    }

    /// Returns the number of canonical conformance witnesses.
    pub fn witness_count(&self) -> usize {
        self.witnesses.len()
    }

    /// Resolves a constructor without reinterpreting a foreign identity.
    pub fn constructor(&self, id: ProtocolConstructorID) -> Option<&ProtocolConstructor> {
        id.belongs_to(self.program)
            .then(|| self.constructors.get(id.index()))
            .flatten()
    }

    /// Returns the nominal constructor registered for an exact declaration.
    ///
    /// The declaration includes its substitution environment, so a nested or
    /// otherwise specialized interface cannot alias the unspecialized source
    /// binding. Foreign and unregistered references both return `None` rather
    /// than being reinterpreted under this store's owner.
    pub fn constructor_for_declaration(
        &self,
        declaration: DeclRef,
    ) -> Option<ProtocolConstructorID> {
        self.constructor_ids.get(&declaration).copied()
    }

    /// Resolves a proposition without reinterpreting a foreign identity.
    pub fn proposition(&self, id: ProtocolPropositionID) -> Option<&ProtocolProposition> {
        id.belongs_to(self.program)
            .then(|| self.propositions.get(id.index()))
            .flatten()
    }

    /// Resolves a conformance witness without reinterpreting a foreign identity.
    pub fn witness(&self, id: ConformanceWitnessID) -> Option<&ConformanceWitness> {
        id.belongs_to(self.program)
            .then(|| self.witnesses.get(id.index()))
            .flatten()
    }

    /// Registers the one constructor denoted by an exact generic declaration.
    pub(crate) fn intern_constructor(
        &mut self,
        declarations: &DeclarationIndex,
        declaration: DeclRef,
        parameter_count: usize,
        requirements: Box<[DeclContentID]>,
    ) -> Result<ProtocolConstructorID, ProtocolStoreError> {
        if !declarations.belongs_to_program(self.program) {
            return Err(ProtocolStoreError::ForeignSemanticProgram);
        }
        self.validate_declaration_owner(declaration)
            .map_err(|_| ProtocolStoreError::ForeignConstructorDeclaration { declaration })?;
        let content = declarations
            .content(declaration.content())
            .ok_or(ProtocolStoreError::UnknownConstructorDeclaration { declaration })?;
        if declarations
            .substitution_environment(declaration.substitutions())
            .is_none()
        {
            return Err(ProtocolStoreError::UnknownConstructorDeclaration { declaration });
        }
        let DeclContentKind::Generic(generic) = content.kind() else {
            return Err(ProtocolStoreError::ExpectedGenericConstructor { declaration });
        };
        let actual = generic.parameters().len();
        if actual != parameter_count {
            return Err(ProtocolStoreError::ConstructorParameterCountMismatch {
                declaration,
                expected: actual,
                actual: parameter_count,
            });
        }

        let mut seen_requirements = HashSet::with_capacity(requirements.len());
        for requirement in requirements.iter().copied() {
            if !requirement.belongs_to(self.program) {
                return Err(ProtocolStoreError::ForeignRequirement { requirement });
            }
            if declarations.content(requirement).is_none() {
                return Err(ProtocolStoreError::UnknownRequirement { requirement });
            }
            if !seen_requirements.insert(requirement) {
                return Err(ProtocolStoreError::DuplicateRequirement { requirement });
            }
        }

        let candidate = ProtocolConstructor {
            declaration,
            parameter_count,
            requirements,
        };
        if let Some(existing) = self.constructor_ids.get(&declaration).copied() {
            if self.constructor(existing) == Some(&candidate) {
                return Ok(existing);
            }
            return Err(ProtocolStoreError::ConflictingConstructorDefinition { declaration });
        }

        let id = ProtocolConstructorID::new(self.program, self.constructors.len());
        self.constructors.push(candidate);
        let previous = self.constructor_ids.insert(declaration, id);
        debug_assert!(previous.is_none());
        Ok(id)
    }

    /// Interns one constructor application after validating every argument.
    pub(crate) fn intern_proposition(
        &mut self,
        types: &mut TypeStore,
        declarations: &DeclarationIndex,
        constructor: ProtocolConstructorID,
        declaration: DeclRef,
        arguments: Box<[CompileTimeNormalForm]>,
    ) -> Result<ProtocolPropositionID, ProtocolStoreError> {
        if !self.shares_program_with(types, declarations) {
            return Err(ProtocolStoreError::ForeignSemanticProgram);
        }
        let constructor_data = self.require_constructor(constructor)?;
        let expected = constructor_data.parameter_count();
        if arguments.len() != expected {
            return Err(ProtocolStoreError::PropositionArgumentCountMismatch {
                constructor,
                expected,
                actual: arguments.len(),
            });
        }
        for (argument_index, argument) in arguments.iter().enumerate() {
            self.validate_normal_form(types, declarations, argument_index, argument)?;
        }
        self.validate_proposition_declaration(
            declarations,
            constructor,
            constructor_data,
            declaration,
            &arguments,
        )?;

        let key = (constructor, arguments);
        if let Some(existing) = self.proposition_ids.get(&key) {
            return Ok(*existing);
        }

        let id = ProtocolPropositionID::new(self.program, self.propositions.len());
        let checked_type = types.intern_protocol_proposition(id);
        let proposition = ProtocolProposition {
            constructor,
            declaration,
            arguments: key.1.clone(),
            checked_type,
        };
        self.propositions.push(proposition);
        let previous = self.proposition_ids.insert(key, id);
        debug_assert!(previous.is_none());
        Ok(id)
    }

    /// Interns one complete proof after canonicalizing its requirement map.
    #[allow(
        dead_code,
        reason = "witness construction precedes automatic conformance resolution in the semantic pipeline"
    )]
    pub(crate) fn intern_witness(
        &mut self,
        declarations: &DeclarationIndex,
        proposition: ProtocolPropositionID,
        implementation: DeclRef,
        requirement_implementations: Vec<RequirementImplementation>,
    ) -> Result<ConformanceWitnessID, ProtocolStoreError> {
        if !declarations.belongs_to_program(self.program) {
            return Err(ProtocolStoreError::ForeignSemanticProgram);
        }
        let proposition_data = self.require_proposition(proposition)?;
        self.validate_reference(declarations, implementation)
            .map_err(|foreign| {
                if foreign {
                    ProtocolStoreError::ForeignWitnessImplementation { implementation }
                } else {
                    ProtocolStoreError::UnknownWitnessImplementation { implementation }
                }
            })?;

        let constructor_requirements = self
            .constructor(proposition_data.constructor())
            .expect("an interned proposition retains its constructor")
            .requirements()
            .to_vec();
        let expected = constructor_requirements.len();
        if requirement_implementations.len() != expected {
            return Err(ProtocolStoreError::RequirementImplementationCountMismatch {
                proposition,
                expected,
                actual: requirement_implementations.len(),
            });
        }
        let expected_requirements: HashSet<_> = constructor_requirements.iter().copied().collect();
        let mut implementations_by_requirement = HashMap::with_capacity(expected);
        for mapping in requirement_implementations.iter().copied() {
            self.validate_reference(declarations, mapping.requirement())
                .map_err(|foreign| {
                    if foreign {
                        ProtocolStoreError::ForeignRequirementReference {
                            requirement: mapping.requirement(),
                        }
                    } else {
                        ProtocolStoreError::UnknownRequirementReference {
                            requirement: mapping.requirement(),
                        }
                    }
                })?;
            let requirement = mapping.requirement().content();
            if !expected_requirements.contains(&requirement) {
                return Err(ProtocolStoreError::UndeclaredRequirementImplementation {
                    requirement: mapping.requirement(),
                });
            }
            if implementations_by_requirement
                .insert(requirement, mapping)
                .is_some()
            {
                return Err(ProtocolStoreError::DuplicateRequirement { requirement });
            }
            self.validate_reference(declarations, mapping.implementation())
                .map_err(|foreign| {
                    if foreign {
                        ProtocolStoreError::ForeignRequirementImplementation {
                            implementation: mapping.implementation(),
                        }
                    } else {
                        ProtocolStoreError::UnknownRequirementImplementation {
                            implementation: mapping.implementation(),
                        }
                    }
                })?;
        }

        let requirement_implementations = constructor_requirements
            .iter()
            .map(|requirement| {
                implementations_by_requirement
                    .get(requirement)
                    .copied()
                    .expect("a complete validated requirement map contains every declaration")
            })
            .collect::<Vec<_>>()
            .into_boxed_slice();

        let witness = ConformanceWitness {
            proposition,
            implementation,
            requirement_implementations,
        };
        if let Some(existing) = self.witness_ids.get(&witness) {
            return Ok(*existing);
        }

        let id = ConformanceWitnessID::new(self.program, self.witnesses.len());
        self.witnesses.push(witness.clone());
        let previous = self.witness_ids.insert(witness, id);
        debug_assert!(previous.is_none());
        Ok(id)
    }

    /// Reifies a constructor as a concrete compile-time value.
    pub fn constructor_value(
        &self,
        constructor: ProtocolConstructorID,
    ) -> Result<ConcreteValue, ProtocolStoreError> {
        self.require_constructor(constructor)?;
        Ok(ConcreteValue::protocol_constructor(constructor))
    }

    /// Reifies a conformance proof as a concrete compile-time value.
    pub fn witness_value(
        &self,
        witness: ConformanceWitnessID,
    ) -> Result<ConcreteValue, ProtocolStoreError> {
        self.require_witness(witness)?;
        Ok(ConcreteValue::conformance_witness(witness))
    }

    fn require_constructor(
        &self,
        constructor: ProtocolConstructorID,
    ) -> Result<&ProtocolConstructor, ProtocolStoreError> {
        if !constructor.belongs_to(self.program) {
            return Err(ProtocolStoreError::ForeignProtocolConstructor { constructor });
        }
        self.constructor(constructor)
            .ok_or(ProtocolStoreError::UnknownProtocolConstructor { constructor })
    }

    fn require_proposition(
        &self,
        proposition: ProtocolPropositionID,
    ) -> Result<&ProtocolProposition, ProtocolStoreError> {
        if !proposition.belongs_to(self.program) {
            return Err(ProtocolStoreError::ForeignProtocolProposition { proposition });
        }
        self.proposition(proposition)
            .ok_or(ProtocolStoreError::UnknownProtocolProposition { proposition })
    }

    fn require_witness(
        &self,
        witness: ConformanceWitnessID,
    ) -> Result<&ConformanceWitness, ProtocolStoreError> {
        if !witness.belongs_to(self.program) {
            return Err(ProtocolStoreError::ForeignConformanceWitness { witness });
        }
        self.witness(witness)
            .ok_or(ProtocolStoreError::UnknownConformanceWitness { witness })
    }

    fn validate_declaration_owner(&self, declaration: DeclRef) -> Result<(), ()> {
        if declaration.content().belongs_to(self.program)
            && declaration.substitutions().belongs_to(self.program)
        {
            Ok(())
        } else {
            Err(())
        }
    }

    fn validate_proposition_declaration(
        &self,
        declarations: &DeclarationIndex,
        constructor: ProtocolConstructorID,
        constructor_data: &ProtocolConstructor,
        declaration: DeclRef,
        arguments: &[CompileTimeNormalForm],
    ) -> Result<(), ProtocolStoreError> {
        self.validate_declaration_owner(declaration)
            .map_err(|()| ProtocolStoreError::ForeignPropositionDeclaration { declaration })?;
        let declaration_content = declarations
            .content(declaration.content())
            .ok_or(ProtocolStoreError::UnknownPropositionDeclaration { declaration })?;
        let environment = declarations
            .substitution_environment(declaration.substitutions())
            .ok_or(ProtocolStoreError::UnknownPropositionDeclaration { declaration })?;

        if !matches!(declaration_content.kind(), DeclContentKind::Protocol(_)) {
            return Err(ProtocolStoreError::ExpectedProtocolPropositionDeclaration { declaration });
        }

        let constructor_content = declarations
            .content(constructor_data.declaration().content())
            .expect("an interned constructor retains generic content");
        let DeclContentKind::Generic(constructor_generic) = constructor_content.kind() else {
            unreachable!("an interned constructor retains generic content");
        };
        let SubstitutionEnvironment::Frame {
            generic,
            arguments: specialized_arguments,
            ..
        } = environment
        else {
            return Err(
                ProtocolStoreError::PropositionDeclarationConstructorMismatch {
                    declaration,
                    constructor,
                },
            );
        };

        if declaration.content() != constructor_generic.inner_content()
            || *generic != constructor_data.declaration()
        {
            return Err(
                ProtocolStoreError::PropositionDeclarationConstructorMismatch {
                    declaration,
                    constructor,
                },
            );
        }
        if specialized_arguments.as_ref() != arguments {
            return Err(
                ProtocolStoreError::PropositionDeclarationArgumentsMismatch {
                    declaration,
                    constructor,
                },
            );
        }

        Ok(())
    }

    /// Returns `Err(true)` for a foreign owner and `Err(false)` for an unknown ID.
    fn validate_reference(
        &self,
        declarations: &DeclarationIndex,
        declaration: DeclRef,
    ) -> Result<(), bool> {
        if self.validate_declaration_owner(declaration).is_err() {
            return Err(true);
        }
        if declarations.contains_reference(declaration) {
            Ok(())
        } else {
            Err(false)
        }
    }

    fn validate_normal_form(
        &self,
        types: &TypeStore,
        declarations: &DeclarationIndex,
        argument_index: usize,
        normal: &CompileTimeNormalForm,
    ) -> Result<(), ProtocolStoreError> {
        match normal {
            CompileTimeNormalForm::Concrete(value) => {
                if let Some(type_id) = value.as_type_value() {
                    if !types.owns(type_id) {
                        return Err(ProtocolStoreError::ForeignPropositionArgumentType {
                            argument_index,
                            type_id,
                        });
                    }
                    if types.data(type_id).is_none() {
                        return Err(ProtocolStoreError::UnknownPropositionArgumentType {
                            argument_index,
                            type_id,
                        });
                    }
                } else if let Some((type_id, _, _)) = value.as_signed_integer() {
                    if !types.owns(type_id) {
                        return Err(ProtocolStoreError::ForeignPropositionArgumentType {
                            argument_index,
                            type_id,
                        });
                    }
                    if types.data(type_id).is_none() {
                        return Err(ProtocolStoreError::UnknownPropositionArgumentType {
                            argument_index,
                            type_id,
                        });
                    }
                } else if let Some(constructor) = value.as_protocol_constructor() {
                    if !constructor.belongs_to(self.program) {
                        return Err(ProtocolStoreError::ForeignPropositionArgumentConstructor {
                            argument_index,
                            constructor,
                        });
                    }
                    if self.constructor(constructor).is_none() {
                        return Err(ProtocolStoreError::UnknownPropositionArgumentConstructor {
                            argument_index,
                            constructor,
                        });
                    }
                } else if let Some(witness) = value.as_conformance_witness() {
                    if !witness.belongs_to(self.program) {
                        return Err(ProtocolStoreError::ForeignPropositionArgumentWitness {
                            argument_index,
                            witness,
                        });
                    }
                    if self.witness(witness).is_none() {
                        return Err(ProtocolStoreError::UnknownPropositionArgumentWitness {
                            argument_index,
                            witness,
                        });
                    }
                }
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::RigidParameter(declaration)) => {
                self.validate_argument_declaration(declarations, argument_index, *declaration)?;
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::IntrinsicApplication {
                arguments,
                ..
            }) => {
                for argument in arguments {
                    self.validate_normal_form(types, declarations, argument_index, argument)?;
                }
            }
            CompileTimeNormalForm::Neutral(NeutralCompileTimeTerm::Specialization {
                declaration,
                arguments,
            }) => {
                self.validate_argument_declaration(declarations, argument_index, *declaration)?;
                for argument in arguments {
                    self.validate_normal_form(types, declarations, argument_index, argument)?;
                }
            }
            CompileTimeNormalForm::Poisoned { type_id } => {
                if !types.owns(*type_id) {
                    return Err(ProtocolStoreError::ForeignPropositionArgumentType {
                        argument_index,
                        type_id: *type_id,
                    });
                }
                if types.data(*type_id).is_none() {
                    return Err(ProtocolStoreError::UnknownPropositionArgumentType {
                        argument_index,
                        type_id: *type_id,
                    });
                }
                return Err(ProtocolStoreError::PoisonedPropositionArgument {
                    argument_index,
                    type_id: *type_id,
                });
            }
        }
        Ok(())
    }

    fn validate_argument_declaration(
        &self,
        declarations: &DeclarationIndex,
        argument_index: usize,
        declaration: DeclRef,
    ) -> Result<(), ProtocolStoreError> {
        self.validate_reference(declarations, declaration)
            .map_err(|foreign| {
                if foreign {
                    ProtocolStoreError::ForeignPropositionArgumentDeclaration {
                        argument_index,
                        declaration,
                    }
                } else {
                    ProtocolStoreError::UnknownPropositionArgumentDeclaration {
                        argument_index,
                        declaration,
                    }
                }
            })
    }
}
