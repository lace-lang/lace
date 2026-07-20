//! Typed-SSA validation at the generic-LIR publication boundary.
//!
//! Generic lowering constructs arena records incrementally, but every client of
//! [`GenericLIRProgram`] receives a sealed, typed program. The seal therefore
//! validates more than handle ownership: each runtime value has one type, every
//! use observes an earlier definition, and each operation agrees with the
//! instantiated signature of the callable or compile-time value that produced
//! it. A violation is a compiler bug in lowering, never a source diagnostic.
//!
//! The current representation presents blocks and instructions in executable
//! order, so "earlier" means earlier in that presentation. Once later implementation introduces
//! general control-flow graphs, the same value/type ledger remains useful, but
//! definition-before-use must become a dominance check rather than a linear
//! order check.

use std::collections::{HashMap, HashSet};

use crate::{
    GenericLIRBinderID, GenericLIRBuiltinType, GenericLIRCallableReference,
    GenericLIRCompileTimeIntrinsic, GenericLIRCompileTimeTermID, GenericLIRCompileTimeTermKind,
    GenericLIRCompileTimeTermType, GenericLIRConcreteValue, GenericLIRDeclarationID,
    GenericLIRDeclarationKind, GenericLIRFunction, GenericLIRFunctionReference,
    GenericLIRGenericID, GenericLIRInstruction, GenericLIRInstructionKind,
    GenericLIRKernelIntrinsic, GenericLIRProgram, GenericLIRSubstitutionEnvironmentID,
    GenericLIRSubstitutionEnvironmentKind, GenericLIRTerminatorKind, GenericLIRType,
    GenericLIRValueID,
};

/// Proves that one function can be published as well-typed generic LIR.
///
/// Arena-wide validation has already established canonical terms and
/// well-formed substitution frames. This validator consumes those facts to
/// check the runtime program. Its central ledger records the declared type of
/// every SSA value at the point where that value becomes available.
pub(crate) fn assert_function_is_well_formed(
    program: &GenericLIRProgram,
    function: &GenericLIRFunction,
) {
    FunctionValidator::new(program, function).validate();
}

struct FunctionValidator<'program> {
    program: &'program GenericLIRProgram,
    function: &'program GenericLIRFunction,
    value_types: HashMap<GenericLIRValueID, GenericLIRType>,
}

impl<'program> FunctionValidator<'program> {
    fn new(program: &'program GenericLIRProgram, function: &'program GenericLIRFunction) -> Self {
        Self {
            program,
            function,
            value_types: HashMap::new(),
        }
    }

    fn validate(mut self) {
        self.validate_declaration();
        self.validate_parameters();

        // Until generic LIR gains CFG edges in later implementation, block presentation order is
        // its execution order. Retaining one ledger across blocks consequently
        // captures the representation's current definition-before-use rule.
        for block in self.function.blocks() {
            for instruction in block.instructions() {
                self.validate_instruction(instruction);
                self.publish_value(instruction.result(), instruction.result_type());
            }
            self.validate_terminator(block.terminator().kind());
        }
    }

    fn validate_declaration(&self) {
        let declaration = self
            .program
            .declaration(self.function.declaration())
            .expect("function declarations belong to their generic LIR program");
        assert_eq!(
            declaration.kind(),
            GenericLIRDeclarationKind::Function(self.function.id()),
            "function declaration content resolves back to its function"
        );
        self.type_shape(self.function.return_type());
    }

    fn validate_parameters(&mut self) {
        for (ordinal, parameter) in self.function.parameters().iter().enumerate() {
            let declaration = self
                .program
                .declaration(parameter.declaration())
                .expect("function parameter declarations belong to their generic LIR program");
            let GenericLIRDeclarationKind::FunctionParameter {
                function,
                ordinal: declared_ordinal,
                ..
            } = declaration.kind()
            else {
                panic!("function parameter entries name parameter declaration content")
            };
            assert_eq!(
                (function, declared_ordinal),
                (self.function.declaration(), ordinal),
                "function parameters preserve owner and declaration order"
            );
            self.type_shape(parameter.type_());
            self.publish_value(parameter.value(), parameter.type_());
        }
    }

    fn validate_instruction(&self, instruction: &GenericLIRInstruction) {
        assert_eq!(
            instruction.result().function(),
            self.function.id(),
            "an instruction result belongs to its enclosing function"
        );
        let result_type = self.type_shape(instruction.result_type());

        match instruction.kind() {
            GenericLIRInstructionKind::UnitConstant => assert_eq!(
                result_type,
                RuntimeType::builtin(GenericLIRBuiltinType::Unit),
                "a Unit constant has the canonical Unit type"
            ),
            GenericLIRInstructionKind::BooleanConstant(_) => assert_eq!(
                result_type,
                RuntimeType::builtin(GenericLIRBuiltinType::Bool),
                "a Boolean constant has the canonical Bool type"
            ),
            GenericLIRInstructionKind::IntegerConstant(_) => assert!(
                result_type.is_builtin_integer(),
                "an integer constant has a built-in integer type"
            ),
            GenericLIRInstructionKind::MaterializeCompileTimeTerm { term } => {
                let materialized_type = self.materialized_term_runtime_type(*term);
                self.assert_same_type(
                    instruction.result_type(),
                    materialized_type,
                    "a materialization result has the compile-time term's runtime type",
                );
            }
            GenericLIRInstructionKind::Call {
                callable,
                arguments,
            } => self.validate_call(instruction.result_type(), *callable, arguments),
        }
    }

    fn validate_call(
        &self,
        result_type: GenericLIRType,
        callable: GenericLIRCallableReference,
        arguments: &[GenericLIRValueID],
    ) {
        let signature = self.callable_signature(callable);
        assert_eq!(
            arguments.len(),
            signature.parameter_types.len(),
            "a generic LIR call supplies exactly one operand per callable parameter"
        );

        for (argument, expected_type) in arguments.iter().zip(&signature.parameter_types) {
            let actual_type = self.require_available_value(*argument);
            assert_eq!(
                self.type_shape(actual_type),
                *expected_type,
                "a generic LIR call operand has its instantiated parameter type"
            );
        }
        assert_eq!(
            self.type_shape(result_type),
            signature.result_type,
            "a generic LIR call result has its instantiated callable result type"
        );
    }

    fn callable_signature(&self, callable: GenericLIRCallableReference) -> CallableSignature {
        match callable {
            GenericLIRCallableReference::Function(reference) => self.function_signature(reference),
            GenericLIRCallableReference::KernelIntrinsic(intrinsic) => {
                kernel_intrinsic_signature(intrinsic)
            }
        }
    }

    fn function_signature(&self, reference: GenericLIRFunctionReference) -> CallableSignature {
        let function = self
            .program
            .function(reference.template())
            .expect("called function templates belong to their generic LIR program");
        let substitutions =
            SubstitutionMap::from_environment(self.program, reference.environment());
        let target_telescope = self.enclosing_generic_telescope(function);
        // Frames that interpret the call's arguments may precede the target's
        // own frames. The terminal telescope must nevertheless be the exact
        // generic wrapper chain around the selected function template.
        let environment_has_target_telescope = if target_telescope.is_empty() {
            substitutions.frame_generics.is_empty()
        } else {
            substitutions.frame_generics.ends_with(&target_telescope)
        };
        assert!(
            environment_has_target_telescope,
            "a function-call environment applies exactly the target template's generic telescope"
        );
        let parameter_types = function
            .parameters()
            .iter()
            .map(|parameter| self.type_shape_under(parameter.type_(), &substitutions))
            .collect();
        let result_type = self.type_shape_under(function.return_type(), &substitutions);
        CallableSignature {
            parameter_types,
            result_type,
        }
    }

    fn enclosing_generic_telescope(
        &self,
        function: &GenericLIRFunction,
    ) -> Vec<GenericLIRGenericID> {
        let mut inner_to_outer = Vec::new();
        let mut cursor = function.declaration();
        loop {
            let declaration = self
                .program
                .declaration(cursor)
                .expect("a callable template's declaration chain belongs to its program");
            let Some(outer) = declaration.outer_content() else {
                break;
            };
            let outer_declaration = self
                .program
                .declaration(outer)
                .expect("a callable template's outer content belongs to its program");
            if let GenericLIRDeclarationKind::Generic(generic) = outer_declaration.kind() {
                inner_to_outer.push(generic);
            }
            cursor = outer;
        }
        inner_to_outer.reverse();
        inner_to_outer
    }

    /// Classifies the runtime value obtained by crossing the phase boundary.
    ///
    /// A materialized term's compile-time classifier is its runtime SSA type.
    /// Universe successors classify universes and are not ordinary runtime
    /// types, so lowering must never publish them as materializations.
    fn materialized_term_runtime_type(&self, term: GenericLIRCompileTimeTermID) -> GenericLIRType {
        let term = self
            .program
            .term(term)
            .expect("materialized compile-time terms belong to their generic LIR program");
        let GenericLIRCompileTimeTermType::Known(type_) = term.type_descriptor() else {
            panic!("a materialized compile-time term has an ordinary runtime classifier")
        };
        type_
    }

    fn validate_terminator(&self, terminator: &GenericLIRTerminatorKind) {
        match terminator {
            GenericLIRTerminatorKind::Return(value) => {
                let actual_type = self.require_available_value(*value);
                self.assert_same_type(
                    actual_type,
                    self.function.return_type(),
                    "a returned value has its enclosing function's result type",
                );
            }
        }
    }

    fn publish_value(&mut self, value: GenericLIRValueID, type_: GenericLIRType) {
        assert_eq!(
            value.function(),
            self.function.id(),
            "a function's runtime values belong to that function"
        );
        assert!(
            self.value_types.insert(value, type_).is_none(),
            "a function defines each runtime value exactly once"
        );
    }

    fn require_available_value(&self, value: GenericLIRValueID) -> GenericLIRType {
        assert_eq!(
            value.function(),
            self.function.id(),
            "a runtime operand belongs to its enclosing function"
        );
        self.value_types
            .get(&value)
            .copied()
            .expect("runtime operands are defined before their use")
    }

    fn assert_same_type(&self, actual: GenericLIRType, expected: GenericLIRType, message: &str) {
        assert_eq!(
            self.type_shape(actual),
            self.type_shape(expected),
            "{message}"
        );
    }

    fn type_shape(&self, type_: GenericLIRType) -> RuntimeType {
        self.type_shape_under(type_, &SubstitutionMap::default())
    }

    fn type_shape_under(
        &self,
        type_: GenericLIRType,
        substitutions: &SubstitutionMap,
    ) -> RuntimeType {
        RuntimeType(TermInstantiator::new(self.program, substitutions).instantiate(type_.term()))
    }
}

/// The complete runtime signature of one already-selected callable occurrence.
struct CallableSignature {
    parameter_types: Vec<RuntimeType>,
    result_type: RuntimeType,
}

/// Centralizes executable kernel signatures alongside ordinary call validation.
fn kernel_intrinsic_signature(intrinsic: GenericLIRKernelIntrinsic) -> CallableSignature {
    match intrinsic {
        GenericLIRKernelIntrinsic::WidenInt32ToInt => CallableSignature {
            parameter_types: vec![RuntimeType::builtin(GenericLIRBuiltinType::Int32)],
            result_type: RuntimeType::builtin(GenericLIRBuiltinType::Int),
        },
    }
}

/// A structural runtime type after applying an exact substitution environment.
///
/// Canonical term IDs are an interning optimization, not the definition of
/// type equality at a call occurrence. Structural shapes make `identity<Unit>`
/// compare as `Unit -> Unit` while a generic template still stores `T -> T`.
#[derive(Debug, Eq, PartialEq)]
struct RuntimeType(TermShape);

impl RuntimeType {
    fn builtin(type_: GenericLIRBuiltinType) -> Self {
        Self(TermShape::Concrete(ConcreteShape::BuiltinType(type_)))
    }

    fn is_builtin_integer(&self) -> bool {
        matches!(
            self,
            Self(TermShape::Concrete(ConcreteShape::BuiltinType(
                GenericLIRBuiltinType::Int | GenericLIRBuiltinType::Int32
            )))
        )
    }
}

#[derive(Debug, Eq, PartialEq)]
enum TermShape {
    Concrete(ConcreteShape),
    Binder(GenericLIRBinderID),
    IntrinsicApplication {
        intrinsic: GenericLIRCompileTimeIntrinsic,
        arguments: Vec<TermShape>,
    },
    Specialization {
        declaration: GenericLIRDeclarationID,
        environment: EnvironmentShape,
        arguments: Vec<TermShape>,
    },
}

#[derive(Debug, Eq, PartialEq)]
struct EnvironmentShape(Vec<EnvironmentFrameShape>);

#[derive(Debug, Eq, PartialEq)]
struct EnvironmentFrameShape {
    generic: GenericLIRGenericID,
    arguments: Vec<TermShape>,
}

#[derive(Debug, Eq, PartialEq)]
enum ConcreteShape {
    SignedInteger {
        type_: Box<TermShape>,
        bit_width: u16,
        value: i128,
    },
    BuiltinType(GenericLIRBuiltinType),
    Universe(u32),
    ProtocolConstructor(crate::GenericLIRProtocolConstructorID),
    ProtocolProposition(crate::GenericLIRProtocolPropositionID),
    ConformanceWitness(crate::GenericLIRConformanceWitnessID),
}

/// Binder arguments visible at one callable occurrence.
#[derive(Default)]
struct SubstitutionMap {
    arguments: HashMap<GenericLIRBinderID, GenericLIRCompileTimeTermID>,
    frame_generics: Vec<GenericLIRGenericID>,
}

impl SubstitutionMap {
    fn from_environment(
        program: &GenericLIRProgram,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> Self {
        let mut frames = Vec::new();
        let mut cursor = environment;
        loop {
            let environment = program
                .environment(cursor)
                .expect("called function environments belong to their generic LIR program");
            match environment.kind() {
                GenericLIRSubstitutionEnvironmentKind::Empty => break,
                GenericLIRSubstitutionEnvironmentKind::Frame { parent, .. } => {
                    frames.push(cursor);
                    cursor = *parent;
                }
            }
        }

        let mut substitutions = Self::default();
        for frame in frames.into_iter().rev() {
            let environment = program
                .environment(frame)
                .expect("collected substitution frames belong to their generic LIR program");
            let GenericLIRSubstitutionEnvironmentKind::Frame {
                generic, arguments, ..
            } = environment.kind()
            else {
                unreachable!("collected substitution environments are frames")
            };
            let generic = program
                .generic(generic.generic())
                .expect("substitution frames name program-owned generics");
            substitutions.frame_generics.push(generic.id());
            for (binder, argument) in generic.binders().iter().zip(arguments) {
                substitutions.arguments.insert(*binder, *argument);
            }
        }
        substitutions
    }
}

/// Expands only binder substitutions while preserving every other term form.
struct TermInstantiator<'program, 'substitutions> {
    program: &'program GenericLIRProgram,
    substitutions: &'substitutions SubstitutionMap,
    resolving_binders: HashSet<GenericLIRBinderID>,
}

impl<'program, 'substitutions> TermInstantiator<'program, 'substitutions> {
    fn new(
        program: &'program GenericLIRProgram,
        substitutions: &'substitutions SubstitutionMap,
    ) -> Self {
        Self {
            program,
            substitutions,
            resolving_binders: HashSet::new(),
        }
    }

    fn instantiate(&mut self, id: GenericLIRCompileTimeTermID) -> TermShape {
        let term = self
            .program
            .term(id)
            .expect("runtime types belong to their generic LIR program");
        match term.kind() {
            GenericLIRCompileTimeTermKind::Concrete(value) => {
                TermShape::Concrete(self.instantiate_concrete(value))
            }
            GenericLIRCompileTimeTermKind::Binder(reference) => {
                let binder = reference.binder();
                let Some(argument) = self.substitutions.arguments.get(&binder).copied() else {
                    return TermShape::Binder(binder);
                };
                // A generic template's rigid environment can map `T` to the
                // rigid term `T`. Treat that fixed point as the symbolic leaf;
                // every nontrivial substitution continues structurally.
                if !self.resolving_binders.insert(binder) {
                    return TermShape::Binder(binder);
                }
                let result = self.instantiate(argument);
                self.resolving_binders.remove(&binder);
                result
            }
            GenericLIRCompileTimeTermKind::IntrinsicApplication {
                intrinsic,
                arguments,
            } => TermShape::IntrinsicApplication {
                intrinsic: *intrinsic,
                arguments: arguments
                    .iter()
                    .map(|argument| self.instantiate(*argument))
                    .collect(),
            },
            GenericLIRCompileTimeTermKind::Specialization {
                declaration,
                arguments,
            } => TermShape::Specialization {
                declaration: declaration.declaration(),
                environment: self.instantiate_environment(declaration.environment()),
                arguments: arguments
                    .iter()
                    .map(|argument| self.instantiate(*argument))
                    .collect(),
            },
        }
    }

    /// Rebuilds a declaration occurrence structurally under the same binder map.
    ///
    /// Keeping a raw environment ID here would make two otherwise equal
    /// instantiated types compare unequal merely because their source terms
    /// reached the declaration through different generic frames.
    fn instantiate_environment(
        &mut self,
        environment: GenericLIRSubstitutionEnvironmentID,
    ) -> EnvironmentShape {
        let mut frames = Vec::new();
        let mut cursor = environment;
        loop {
            let environment = self
                .program
                .environment(cursor)
                .expect("specialized type environments belong to their generic LIR program");
            match environment.kind() {
                GenericLIRSubstitutionEnvironmentKind::Empty => break,
                GenericLIRSubstitutionEnvironmentKind::Frame {
                    parent,
                    generic,
                    arguments,
                    ..
                } => {
                    frames.push((generic.generic(), arguments.as_slice()));
                    cursor = *parent;
                }
            }
        }
        frames.reverse();
        EnvironmentShape(
            frames
                .into_iter()
                .map(|(generic, arguments)| EnvironmentFrameShape {
                    generic,
                    arguments: arguments
                        .iter()
                        .map(|argument| self.instantiate(*argument))
                        .collect(),
                })
                .collect(),
        )
    }

    fn instantiate_concrete(&mut self, value: &GenericLIRConcreteValue) -> ConcreteShape {
        match value {
            GenericLIRConcreteValue::SignedInteger {
                type_,
                bit_width,
                value,
            } => ConcreteShape::SignedInteger {
                type_: Box::new(self.instantiate(type_.term())),
                bit_width: *bit_width,
                value: *value,
            },
            GenericLIRConcreteValue::BuiltinType(type_) => ConcreteShape::BuiltinType(*type_),
            GenericLIRConcreteValue::Universe(level) => ConcreteShape::Universe(*level),
            GenericLIRConcreteValue::ProtocolConstructor(constructor) => {
                ConcreteShape::ProtocolConstructor(*constructor)
            }
            GenericLIRConcreteValue::ProtocolProposition(proposition) => {
                ConcreteShape::ProtocolProposition(*proposition)
            }
            GenericLIRConcreteValue::ConformanceWitness(witness) => {
                ConcreteShape::ConformanceWitness(*witness)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use lace_literate::TokenRange;
    use lace_source::{BytePosition, SourceManager};
    use lace_syntax::ModuleSyntax;

    use super::*;

    #[test]
    #[should_panic(expected = "a Unit constant has the canonical Unit type")]
    fn unit_constant_rejects_a_non_unit_result_type() {
        let program =
            lower("func unit() -> Unit { return () }\nfunc integer() -> Int32 { return 0 }\n");
        let mut unit = function_named(&program, "unit").clone();
        unit.blocks[0].instructions[0].result_type =
            function_named(&program, "integer").return_type();

        assert_function_is_well_formed(&program, &unit);
    }

    #[test]
    #[should_panic(expected = "a Boolean constant has the canonical Bool type")]
    fn boolean_constant_rejects_a_non_bool_result_type() {
        let program =
            lower("func truth() -> Bool { return true }\nfunc integer() -> Int32 { return 0 }\n");
        let mut truth = function_named(&program, "truth").clone();
        truth.blocks[0].instructions[0].result_type =
            function_named(&program, "integer").return_type();

        assert_function_is_well_formed(&program, &truth);
    }

    #[test]
    #[should_panic(expected = "runtime operands are defined before their use")]
    fn return_rejects_a_value_before_its_definition() {
        let program = lower("func identity(value: Int32) -> Int32 { return value }\n");
        let mut identity = function_named(&program, "identity").clone();
        identity.blocks[0].terminator.kind = GenericLIRTerminatorKind::Return(
            GenericLIRValueID::new(identity.id(), identity.parameters.len()),
        );

        assert_function_is_well_formed(&program, &identity);
    }

    #[test]
    #[should_panic(
        expected = "a generic LIR call supplies exactly one operand per callable parameter"
    )]
    fn call_rejects_the_wrong_arity() {
        let program = lower(
            "func keep(value: Int32) -> Int32 { return value }\n\
             func caller(value: Int32) -> Int32 { return keep(value) }\n",
        );
        let mut caller = function_named(&program, "caller").clone();
        let GenericLIRInstructionKind::Call { arguments, .. } =
            &mut caller.blocks[0].instructions[0].kind
        else {
            panic!("caller should retain its direct call")
        };
        arguments.clear();

        assert_function_is_well_formed(&program, &caller);
    }

    #[test]
    #[should_panic(expected = "a generic LIR call operand has its instantiated parameter type")]
    fn call_rejects_an_operand_with_the_wrong_type() {
        let program = lower(
            "func keep(value: Int32) -> Int32 { return value }\n\
             func caller(value: Int32) -> Int32 { return keep(value) }\n\
             func unit(value: Unit) -> Unit { return value }\n",
        );
        let mut caller = function_named(&program, "caller").clone();
        caller.parameters[0].type_ = function_named(&program, "unit").return_type();

        assert_function_is_well_formed(&program, &caller);
    }

    #[test]
    #[should_panic(
        expected = "a generic LIR call result has its instantiated callable result type"
    )]
    fn call_rejects_a_result_with_the_wrong_type() {
        let program = lower(
            "func keep(value: Int32) -> Int32 { return value }\n\
             func caller(value: Int32) -> Int32 { return keep(value) }\n\
             func unit(value: Unit) -> Unit { return value }\n",
        );
        let mut caller = function_named(&program, "caller").clone();
        caller.blocks[0].instructions[0].result_type =
            function_named(&program, "unit").return_type();

        assert_function_is_well_formed(&program, &caller);
    }

    #[test]
    #[should_panic(expected = "a returned value has its enclosing function's result type")]
    fn return_rejects_a_value_with_the_wrong_type() {
        let program = lower(
            "func integer() -> Int32 { return 0 }\n\
             func unit(value: Unit) -> Unit { return value }\n",
        );
        let mut integer = function_named(&program, "integer").clone();
        integer.return_type = function_named(&program, "unit").return_type();

        assert_function_is_well_formed(&program, &integer);
    }

    #[test]
    fn generic_identity_unit_uses_its_instantiated_signature() {
        let program = lower(
            "func identity<T>(value: T) -> T { return value }\n\
             func apply(value: Unit) -> Unit { return identity<Unit>(value) }\n",
        );

        assert_function_is_well_formed(&program, function_named(&program, "apply"));
    }

    #[test]
    fn generic_forwarding_accepts_caller_context_before_the_target_telescope() {
        let mut program = lower(
            "func identity<T>(value: T) -> T { return value }\n\
             func relay<U>(value: U) -> U { return identity<U>(value) }\n",
        );
        let identity_generic = enclosing_generic_named(&program, "identity");
        let relay_generic = enclosing_generic_named(&program, "relay");
        let relay = function_named(&program, "relay");
        let relay_argument = relay.parameters()[0].type_().term();
        let original_call = &relay.blocks()[0].instructions()[0];
        let GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::Function(original_reference),
            ..
        } = original_call.kind()
        else {
            panic!("relay should retain its generic call")
        };
        let template = original_reference.template();
        let empty = program.empty_environment();

        let caller_context =
            program.append_test_environment(GenericLIRSubstitutionEnvironmentKind::Frame {
                parent: empty,
                generic: crate::GenericLIRGenericReference::new(relay_generic, empty),
                arguments: vec![relay_argument],
                evidence: Vec::new(),
            });
        let target_context =
            program.append_test_environment(GenericLIRSubstitutionEnvironmentKind::Frame {
                parent: caller_context,
                generic: crate::GenericLIRGenericReference::new(identity_generic, caller_context),
                arguments: vec![relay_argument],
                evidence: Vec::new(),
            });
        let mut relay = function_named(&program, "relay").clone();
        let GenericLIRInstructionKind::Call { callable, .. } =
            &mut relay.blocks[0].instructions[0].kind
        else {
            panic!("relay should retain its generic call")
        };
        *callable = GenericLIRCallableReference::Function(GenericLIRFunctionReference::new(
            template,
            target_context,
        ));

        assert_function_is_well_formed(&program, &relay);
    }

    #[test]
    #[should_panic(
        expected = "a function-call environment applies exactly the target template's generic telescope"
    )]
    fn generic_call_rejects_an_environment_for_the_wrong_occurrence() {
        let program = lower(
            "func identity<T>(value: T) -> T { return value }\n\
             func alternate<U>(value: U) -> U { return value }\n\
             func apply(value: Unit) -> Unit { return identity<Unit>(value) }\n\
             func apply_alternate(value: Unit) -> Unit { return alternate<Unit>(value) }\n",
        );
        let alternate_call = &function_named(&program, "apply_alternate").blocks[0].instructions[0];
        let GenericLIRInstructionKind::Call {
            callable: GenericLIRCallableReference::Function(alternate_reference),
            ..
        } = alternate_call.kind()
        else {
            panic!("apply_alternate should retain its generic call")
        };
        let mut apply = function_named(&program, "apply").clone();
        let GenericLIRInstructionKind::Call { callable, .. } =
            &mut apply.blocks[0].instructions[0].kind
        else {
            panic!("apply should retain its generic call")
        };
        let GenericLIRCallableReference::Function(reference) = *callable else {
            panic!("apply should call the identity function template")
        };
        *callable = GenericLIRCallableReference::Function(GenericLIRFunctionReference::new(
            reference.template(),
            alternate_reference.environment(),
        ));

        assert_function_is_well_formed(&program, &apply);
    }

    fn function_named<'program>(
        program: &'program GenericLIRProgram,
        name: &str,
    ) -> &'program GenericLIRFunction {
        program
            .functions()
            .iter()
            .find(|function| {
                program
                    .declaration(function.declaration())
                    .and_then(|declaration| program.binding(declaration.binding()))
                    .and_then(|binding| binding.name().text())
                    == Some(name)
            })
            .unwrap_or_else(|| panic!("{name} should lower to a function"))
    }

    fn enclosing_generic_named(program: &GenericLIRProgram, name: &str) -> GenericLIRGenericID {
        let function = function_named(program, name);
        let declaration = program
            .declaration(function.declaration())
            .expect("the function declaration should resolve");
        let outer = declaration
            .outer_content()
            .and_then(|outer| program.declaration(outer))
            .expect("the named fixture should retain its generic wrapper");
        let GenericLIRDeclarationKind::Generic(generic) = outer.kind() else {
            panic!("the named fixture should be immediately enclosed by a generic wrapper")
        };
        generic
    }

    fn lower(text: &str) -> GenericLIRProgram {
        let module = parse_module(text);
        let checked = lace_sema::check_module(&module)
            .expect("the generic-validation fixture should pass semantic analysis");
        crate::lower_checked_program(&checked)
            .expect("the checked generic-validation fixture should lower to generic LIR")
    }

    fn parse_module(text: &str) -> ModuleSyntax {
        let mut sources = SourceManager::new();
        let source_id = sources.add_source("generic-validation-unit.lace", text);
        let source = sources.source(source_id).expect("test source should exist");
        let whole_file_span = source
            .span(BytePosition::new(0), source.text().end_position())
            .expect("the whole test source should form a valid span");
        let lexed =
            lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
        let chunks = lace_literate::chunk_code_block(&lexed);
        let module_chunk = chunks
            .module_chunk()
            .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
        lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
    }
}
