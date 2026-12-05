//! Validation of the prelude's standard integer-operator identities.
//!
//! Operator syntax has two independently meaningful layers. Precedence groups
//! and operator declarations determine how tokens associate, while ordinary
//! function declarations participate in overload resolution. This module
//! validates both layers and binds them together by program-owned identities.
//! Later compiler work can consequently recognize a standard wrapper only
//! *after* ordinary overload resolution has selected it.

use lace_source::Span;
use lace_syntax::OperatorFixity;

use crate::{
    DeclContentKind, DeclOrigin, DeclRef, HIRExpression, HIRStatement, KernelIntrinsic,
    OperatorCallable, OperatorCallableRole, OperatorDeclarationID, OperatorMetadataProviderID,
    OperatorMetadataProviderSource, PrecedenceAssociativity, PrecedenceComparison,
    PrecedenceGroupID, ProviderVisibilityContext, SemanticChecker, TypeConvertibilityWitness,
};

/// Validated metadata and ordinary function identity for one standard operator.
///
/// Keeping both identities prevents either symbolic spelling or a matching
/// callable signature from independently impersonating standard-library
/// meaning. `operator` governs source association; `function` is the exact
/// overload candidate whose checked body delegates to the required kernel
/// operation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StandardOperatorRole {
    operator: OperatorDeclarationID,
    function: DeclRef,
}

impl StandardOperatorRole {
    fn new(operator: OperatorDeclarationID, function: DeclRef) -> Self {
        Self { operator, function }
    }

    /// Returns the operator declaration that gives the token its fixity and precedence.
    pub fn operator(self) -> OperatorDeclarationID {
        self.operator
    }

    /// Returns the exact ordinary prelude function implementing the operator.
    pub fn function(self) -> DeclRef {
        self.function
    }
}

/// Complete compiler-known role for the standard `Int32` operator family.
///
/// The three group handles describe the normative precedence chain. Each
/// operation then publishes its exact operator metadata and ordinary wrapper
/// declaration. All handles belong to the checked program that owns this role;
/// none are stable across independent semantic checks.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StandardInt32OperatorRoles {
    multiplication_precedence: PrecedenceGroupID,
    addition_precedence: PrecedenceGroupID,
    comparison_precedence: PrecedenceGroupID,
    addition: StandardOperatorRole,
    subtraction: StandardOperatorRole,
    multiplication: StandardOperatorRole,
    division: StandardOperatorRole,
    remainder: StandardOperatorRole,
    less_than: StandardOperatorRole,
}

impl StandardInt32OperatorRoles {
    /// Returns the group in which standard multiplication associates.
    pub fn multiplication_precedence(self) -> PrecedenceGroupID {
        self.multiplication_precedence
    }

    /// Returns the group in which standard addition and subtraction associate.
    pub fn addition_precedence(self) -> PrecedenceGroupID {
        self.addition_precedence
    }

    /// Returns the non-associative group used by standard comparison.
    pub fn comparison_precedence(self) -> PrecedenceGroupID {
        self.comparison_precedence
    }

    /// Returns the standard checked `Int32 + Int32 -> Int32` role.
    pub fn addition(self) -> StandardOperatorRole {
        self.addition
    }

    /// Returns the standard checked `Int32 - Int32 -> Int32` role.
    pub fn subtraction(self) -> StandardOperatorRole {
        self.subtraction
    }

    /// Returns the standard checked `Int32 * Int32 -> Int32` role.
    pub fn multiplication(self) -> StandardOperatorRole {
        self.multiplication
    }

    /// Returns the standard checked `Int32 / Int32 -> Int32` role.
    pub fn division(self) -> StandardOperatorRole {
        self.division
    }

    /// Returns the standard checked `Int32 % Int32 -> Int32` role.
    pub fn remainder(self) -> StandardOperatorRole {
        self.remainder
    }

    /// Returns the standard checked `Int32 < Int32 -> Bool` role.
    pub fn less_than(self) -> StandardOperatorRole {
        self.less_than
    }
}

/// Complete compiler-known role for the currently executable `Int` operators.
///
/// This family is intentionally separate from [`StandardInt32OperatorRoles`].
/// Sharing an operator declaration determines token association, but an exact
/// wrapper identity determines which logical integer operation was selected.
/// Extending this record therefore requires a source-backed kernel contract;
/// it is not a claim that general `Int` arithmetic is executable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StandardIntOperatorRoles {
    addition: StandardOperatorRole,
    subtraction: StandardOperatorRole,
    multiplication: StandardOperatorRole,
    less_than: StandardOperatorRole,
}

impl StandardIntOperatorRoles {
    /// Returns the standard checked `Int + Int -> Int` role.
    pub fn addition(self) -> StandardOperatorRole {
        self.addition
    }

    /// Returns the standard checked `Int - Int -> Int` role.
    pub fn subtraction(self) -> StandardOperatorRole {
        self.subtraction
    }

    /// Returns the standard checked `Int * Int -> Int` role.
    pub fn multiplication(self) -> StandardOperatorRole {
        self.multiplication
    }

    /// Returns the standard signed `Int < Int -> Bool` role.
    pub fn less_than(self) -> StandardOperatorRole {
        self.less_than
    }
}

/// Declarative contract for one standard operator wrapper.
#[derive(Clone, Copy)]
struct StandardOperatorContract {
    spelling: &'static str,
    role_name: &'static str,
    operand: StandardIntegerType,
    result: StandardOperatorResult,
    intrinsic: KernelIntrinsic,
}

#[derive(Clone, Copy)]
enum StandardIntegerType {
    Int,
    Int32,
}

#[derive(Clone, Copy)]
enum StandardOperatorResult {
    Int,
    Int32,
    Bool,
}

const ADDITION: StandardOperatorContract = StandardOperatorContract {
    spelling: "+",
    role_name: "Int32.+",
    operand: StandardIntegerType::Int32,
    result: StandardOperatorResult::Int32,
    intrinsic: KernelIntrinsic::CheckedAddInt32,
};
const SUBTRACTION: StandardOperatorContract = StandardOperatorContract {
    spelling: "-",
    role_name: "Int32.-",
    operand: StandardIntegerType::Int32,
    result: StandardOperatorResult::Int32,
    intrinsic: KernelIntrinsic::CheckedSubtractInt32,
};
const MULTIPLICATION: StandardOperatorContract = StandardOperatorContract {
    spelling: "*",
    role_name: "Int32.*",
    operand: StandardIntegerType::Int32,
    result: StandardOperatorResult::Int32,
    intrinsic: KernelIntrinsic::CheckedMultiplyInt32,
};
const DIVISION: StandardOperatorContract = StandardOperatorContract {
    spelling: "/",
    role_name: "Int32./",
    operand: StandardIntegerType::Int32,
    result: StandardOperatorResult::Int32,
    intrinsic: KernelIntrinsic::CheckedDivideInt32,
};
const REMAINDER: StandardOperatorContract = StandardOperatorContract {
    spelling: "%",
    role_name: "Int32.%",
    operand: StandardIntegerType::Int32,
    result: StandardOperatorResult::Int32,
    intrinsic: KernelIntrinsic::CheckedRemainderInt32,
};
const LESS_THAN: StandardOperatorContract = StandardOperatorContract {
    spelling: "<",
    role_name: "Int32.<",
    operand: StandardIntegerType::Int32,
    result: StandardOperatorResult::Bool,
    intrinsic: KernelIntrinsic::SignedLessThanInt32,
};
const INT_LESS_THAN: StandardOperatorContract = StandardOperatorContract {
    spelling: "<",
    role_name: "Int.<",
    operand: StandardIntegerType::Int,
    result: StandardOperatorResult::Bool,
    intrinsic: KernelIntrinsic::SignedLessThanInt,
};
const INT_ADDITION: StandardOperatorContract = StandardOperatorContract {
    spelling: "+",
    role_name: "Int.+",
    operand: StandardIntegerType::Int,
    result: StandardOperatorResult::Int,
    intrinsic: KernelIntrinsic::CheckedAddInt,
};
const INT_SUBTRACTION: StandardOperatorContract = StandardOperatorContract {
    spelling: "-",
    role_name: "Int.-",
    operand: StandardIntegerType::Int,
    result: StandardOperatorResult::Int,
    intrinsic: KernelIntrinsic::CheckedSubtractInt,
};
const INT_MULTIPLICATION: StandardOperatorContract = StandardOperatorContract {
    spelling: "*",
    role_name: "Int.*",
    operand: StandardIntegerType::Int,
    result: StandardOperatorResult::Int,
    intrinsic: KernelIntrinsic::CheckedMultiplyInt,
};

impl SemanticChecker<'_> {
    /// Validates the complete standard precedence and `Int32` wrapper family.
    pub(super) fn validate_standard_int32_operator_roles(
        &mut self,
        prelude_span: Span,
    ) -> Option<StandardInt32OperatorRoles> {
        // Metadata sealing owns syntax-level duplicate, missing-reference, and
        // cycle diagnostics. With no sealed store there is no identity-safe
        // role to validate and another diagnostic would only be a cascade.
        self.operator_metadata.as_ref()?;
        let visibility = self.provider_visibility_context(self.declarations.prelude_scope());

        let multiplication_precedence = self.validate_standard_precedence_group(
            visibility,
            prelude_span,
            "MultiplicationPrecedence",
            PrecedenceAssociativity::Left,
        )?;
        let addition_precedence = self.validate_standard_precedence_group(
            visibility,
            prelude_span,
            "AdditionPrecedence",
            PrecedenceAssociativity::Left,
        )?;
        let comparison_precedence = self.validate_standard_precedence_group(
            visibility,
            prelude_span,
            "ComparisonPrecedence",
            PrecedenceAssociativity::None,
        )?;

        if !self.standard_precedence_is(
            visibility,
            multiplication_precedence,
            addition_precedence,
            PrecedenceComparison::Higher,
        ) || !self.standard_precedence_is(
            visibility,
            addition_precedence,
            comparison_precedence,
            PrecedenceComparison::Higher,
        ) {
            self.emit_invalid_named_prelude_role(
                "standard operator precedence",
                prelude_span,
                "precedence must be `MultiplicationPrecedence > AdditionPrecedence > ComparisonPrecedence`",
            );
            return None;
        }

        let multiplication = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            MULTIPLICATION,
            multiplication_precedence,
        )?;
        let division = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            DIVISION,
            multiplication_precedence,
        )?;
        let remainder = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            REMAINDER,
            multiplication_precedence,
        )?;
        let addition = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            ADDITION,
            addition_precedence,
        )?;
        let subtraction = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            SUBTRACTION,
            addition_precedence,
        )?;
        let less_than = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            LESS_THAN,
            comparison_precedence,
        )?;

        Some(StandardInt32OperatorRoles {
            multiplication_precedence,
            addition_precedence,
            comparison_precedence,
            addition,
            subtraction,
            multiplication,
            division,
            remainder,
            less_than,
        })
    }

    /// Validates the currently executable standard `Int` wrapper family.
    ///
    /// The caller supplies the precedence groups already authenticated for the
    /// `Int32` family. Both overloads must consequently share syntax metadata,
    /// while this pass independently authenticates each `Int` callable identity
    /// and its exact delegation to the `Int` kernel operation.
    pub(super) fn validate_standard_int_operator_roles(
        &mut self,
        prelude_span: Span,
        multiplication_precedence: PrecedenceGroupID,
        addition_precedence: PrecedenceGroupID,
        comparison_precedence: PrecedenceGroupID,
    ) -> Option<StandardIntOperatorRoles> {
        self.operator_metadata.as_ref()?;
        let visibility = self.provider_visibility_context(self.declarations.prelude_scope());
        let multiplication = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            INT_MULTIPLICATION,
            multiplication_precedence,
        )?;
        let addition = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            INT_ADDITION,
            addition_precedence,
        )?;
        let subtraction = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            INT_SUBTRACTION,
            addition_precedence,
        )?;
        let less_than = self.validate_standard_operator_wrapper(
            visibility,
            prelude_span,
            INT_LESS_THAN,
            comparison_precedence,
        )?;
        Some(StandardIntOperatorRoles {
            addition,
            subtraction,
            multiplication,
            less_than,
        })
    }

    fn validate_standard_precedence_group(
        &mut self,
        visibility: ProviderVisibilityContext,
        prelude_span: Span,
        name: &'static str,
        expected_associativity: PrecedenceAssociativity,
    ) -> Option<PrecedenceGroupID> {
        let metadata = self
            .operator_metadata
            .as_ref()
            .expect("standard roles require sealed operator metadata");
        let group = metadata
            .precedence_group_named(visibility.module_closure(), name)
            .expect("the prelude closure belongs to its metadata store");
        let Some(group) = group else {
            self.emit_invalid_named_prelude_role(
                name,
                prelude_span,
                "prelude must declare this precedence group exactly once",
            );
            return None;
        };
        let group_data = metadata
            .precedence_group(group)
            .expect("a resolved group identity belongs to its metadata store");
        let declaration_span = group_data.declaration_span();
        let valid_associativity = group_data.associativity() == expected_associativity;
        let providers = metadata
            .precedence_group_providers(group)
            .expect("a resolved group retains provider provenance")
            .to_vec();

        if !self.providers_are_exactly_embedded_prelude(&providers) {
            self.emit_invalid_named_prelude_role(
                name,
                declaration_span,
                "standard precedence group must originate in embedded prelude source",
            );
            return None;
        }
        if !valid_associativity {
            self.emit_invalid_named_prelude_role(
                name,
                declaration_span,
                "standard precedence group has the wrong associativity",
            );
            return None;
        }

        Some(group)
    }

    fn standard_precedence_is(
        &self,
        visibility: ProviderVisibilityContext,
        left: PrecedenceGroupID,
        right: PrecedenceGroupID,
        expected: PrecedenceComparison,
    ) -> bool {
        self.operator_metadata
            .as_ref()
            .expect("standard roles require sealed operator metadata")
            .compare_precedence(visibility.module_closure(), left, right)
            .is_ok_and(|comparison| comparison == expected)
    }

    fn validate_standard_operator_wrapper(
        &mut self,
        visibility: ProviderVisibilityContext,
        prelude_span: Span,
        contract: StandardOperatorContract,
        expected_precedence: PrecedenceGroupID,
    ) -> Option<StandardOperatorRole> {
        let (operator, declaration_span, providers, callables) = {
            let metadata = self
                .operator_metadata
                .as_ref()
                .expect("standard roles require sealed operator metadata");
            let operator = metadata
                .operator_declared(
                    visibility.module_closure(),
                    OperatorFixity::Infix,
                    contract.spelling,
                )
                .expect("the prelude module closure belongs to its metadata store");
            let Some(operator) = operator else {
                self.emit_invalid_named_prelude_role(
                    contract.role_name,
                    prelude_span,
                    "prelude must declare this infix operator exactly once",
                );
                return None;
            };
            let operator_data = metadata
                .operator(operator)
                .expect("a resolved operator identity belongs to its metadata store");
            (
                operator,
                operator_data.declaration_span(),
                metadata
                    .operator_providers(operator)
                    .expect("a resolved operator retains provider provenance")
                    .to_vec(),
                metadata
                    .callables(visibility.module_closure(), operator)
                    .expect("a resolved operator retains its callable inventory")
                    .to_vec(),
            )
        };

        if !self.providers_are_exactly_embedded_prelude(&providers) {
            self.emit_invalid_named_prelude_role(
                contract.role_name,
                declaration_span,
                "standard operator declaration must originate in embedded prelude source",
            );
            return None;
        }
        let actual_precedence = self
            .operator_metadata
            .as_ref()
            .expect("standard roles require sealed operator metadata")
            .operator(operator)
            .expect("a resolved operator identity belongs to its metadata store")
            .precedence_group();
        if actual_precedence != Some(expected_precedence) {
            self.emit_invalid_named_prelude_role(
                contract.role_name,
                declaration_span,
                "standard operator is attached to the wrong precedence group",
            );
            return None;
        }

        let matching = callables
            .iter()
            .filter_map(|callable| self.standard_wrapper_candidate(callable, contract))
            .collect::<Vec<_>>();
        let [function] = matching.as_slice() else {
            self.emit_invalid_named_prelude_role(
                contract.role_name,
                declaration_span,
                "prelude must define exactly one nongeneric wrapper with the standard signature",
            );
            return None;
        };

        let function = *function;
        let hir = self.query_checked_function(None, function.content())?;
        if !self.function_is_exact_kernel_wrapper(&hir, contract.intrinsic) {
            self.emit_invalid_named_prelude_role(
                contract.role_name,
                hir.span(),
                "standard wrapper must return the corresponding kernel call with its parameters in order",
            );
            return None;
        }

        Some(StandardOperatorRole::new(operator, function))
    }

    fn standard_wrapper_candidate(
        &mut self,
        callable: &OperatorCallable,
        contract: StandardOperatorContract,
    ) -> Option<DeclRef> {
        if callable.role() != OperatorCallableRole::Function
            || callable.exposed_declaration() != callable.callable_declaration()
            || !self.providers_are_exactly_embedded_prelude(callable.providers())
        {
            return None;
        }

        let declaration = callable.exposed_declaration();
        let content = self.declarations.content(declaration.content())?;
        if !matches!(content.kind(), DeclContentKind::Function(_)) {
            return None;
        }
        let binding = self.declarations.binding_for_reference(declaration)?;
        if !matches!(binding.origin(), DeclOrigin::Prelude(_)) {
            return None;
        }

        let signature = self.query_callable_signature(None, declaration);
        let expected_operand = match contract.operand {
            StandardIntegerType::Int => self.types.int(),
            StandardIntegerType::Int32 => self.types.int32(),
        };
        let expected_result = match contract.result {
            StandardOperatorResult::Int => self.types.int(),
            StandardOperatorResult::Int32 => self.types.int32(),
            StandardOperatorResult::Bool => self.types.bool_type(),
        };
        (signature.parameters().len() == 2
            && signature
                .parameters()
                .iter()
                .all(|parameter| parameter.checked_type() == expected_operand)
            && signature.return_type() == expected_result)
            .then_some(declaration)
    }

    fn providers_are_exactly_embedded_prelude(
        &self,
        providers: &[OperatorMetadataProviderID],
    ) -> bool {
        let [provider] = providers else {
            return false;
        };
        self.operator_metadata
            .as_ref()
            .expect("standard roles require sealed operator metadata")
            .provider(*provider)
            .is_ok_and(|provider| {
                matches!(
                    provider.source(),
                    OperatorMetadataProviderSource::EmbeddedPrelude { .. }
                )
            })
    }

    fn function_is_exact_kernel_wrapper(
        &self,
        function: &crate::HIRFunction,
        expected_intrinsic: KernelIntrinsic,
    ) -> bool {
        let [left, right] = function.parameters() else {
            return false;
        };
        let [HIRStatement::Return(return_statement)] = function.body().statements() else {
            return false;
        };
        let HIRExpression::Call(call) = strip_identity_coercions(return_statement.expression())
        else {
            return false;
        };
        if !call.evidence_arguments().is_empty() || call.arguments().len() != 2 {
            return false;
        }
        let expected_declaration = self
            .checked_kernel
            .expect("prelude validation runs after complete kernel bootstrap")
            .intrinsic_declarations()
            .declaration(expected_intrinsic);
        if call.callee() != expected_declaration {
            return false;
        }

        [left.declaration(), right.declaration()]
            .into_iter()
            .zip(call.arguments())
            .all(|(expected_parameter, argument)| {
                let Some(argument) = argument.as_value() else {
                    return false;
                };
                matches!(
                    strip_identity_coercions(argument),
                    HIRExpression::ParameterReference(reference)
                        if reference.declaration() == expected_parameter
                )
            })
    }
}

/// Removes only representation-neutral identity adaptations from checked HIR.
///
/// The body validator must see through the coercions inserted at call and
/// return boundaries, but accepting a subtype or user-defined conversion would
/// make the wrapper's runtime meaning broader than the kernel contract.
fn strip_identity_coercions(mut expression: &HIRExpression) -> &HIRExpression {
    while let HIRExpression::Coercion(coercion) = expression {
        if !matches!(coercion.witness(), TypeConvertibilityWitness::Identity(_)) {
            break;
        }
        expression = coercion.operand();
    }
    expression
}
