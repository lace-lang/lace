//! Temporary exact authority for compile-time `Int32` addition.
//!
//! The standard Lace prelude will ultimately declare its arithmetic metadata
//! and ordinary functions, after which compile-time evaluation can recognize
//! the exact selected standard function. During bootstrap, generic arguments
//! still require `N + 1`, but inventing an ordinary hidden operator would leak
//! into provider closure, redeclaration, or runtime overload resolution. This
//! deliberately isolated bridge supplies only the missing identity chain.
//!
//! Lookup, callable selection, and intrinsic authorization are separate
//! operations. A source spelling may locate the provisional metadata record;
//! only two operands satisfying its exact signature select its callable; and
//! only that owner-qualified callable selection authorizes `IntegerAdd`.
//! Opaque selections prevent another semantic program or an ordinary user
//! declaration from being passed across those boundaries.

use lace_syntax::OperatorFixity::Infix;

use crate::{
    CheckedTypeTerm, CompileTimeIntrinsic, CompileTimeNormalForm, CompileTimeTerm, OperatorKey,
    SemanticProgramID,
};

/// Owner-qualified identity of the bridge's non-provider metadata declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ProvisionalOperatorDeclarationID {
    program: SemanticProgramID,
    index: usize,
}

/// Owner-qualified identity of the bridge's non-declaration callable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ProvisionalOperatorCallableID {
    program: SemanticProgramID,
    index: usize,
}

/// Opaque proof that source-key lookup selected provisional metadata.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ProvisionalOperatorSelection {
    declaration: ProvisionalOperatorDeclarationID,
}

/// Opaque proof that exact provisional metadata and operand types selected a callable.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ProvisionalCallableSelection {
    operator: ProvisionalOperatorDeclarationID,
    callable: ProvisionalOperatorCallableID,
}

/// Compile-time signature used to select the bridge's sole callable.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ProvisionalCallableSignature {
    parameter_types: [CompileTimeNormalForm; 2],
    result_type: CompileTimeNormalForm,
}

impl ProvisionalCallableSignature {
    /// Returns the two exact operand types in positional order.
    pub(crate) fn parameter_types(&self) -> &[CompileTimeNormalForm; 2] {
        &self.parameter_types
    }

    /// Returns the exact compile-time result type.
    pub(crate) fn result_type(&self) -> &CompileTimeNormalForm {
        &self.result_type
    }
}

/// Complete private record for one provisional operator implementation.
#[derive(Clone, Debug, Eq, PartialEq)]
struct ProvisionalOperatorRecord {
    key: OperatorKey,
    declaration: ProvisionalOperatorDeclarationID,
    callable: ProvisionalOperatorCallableID,
    signature: ProvisionalCallableSignature,
    intrinsic: CompileTimeIntrinsic,
}

/// Semantic-checker-owned lookup and authorization boundary.
///
/// This value is never published in ordinary operator metadata or the checked
/// program. Keeping the temporary authority in one removable object makes its
/// eventual atomic replacement by the standard-prelude implementation direct
/// to audit: every bootstrap identity and authorization disappears together.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ProvisionalCompileTimeOperatorBridge {
    integer_add: ProvisionalOperatorRecord,
}

impl ProvisionalCompileTimeOperatorBridge {
    /// Creates the one-entry bridge from this program's canonical `Int32` type.
    pub(crate) fn new(program: SemanticProgramID, int32: CheckedTypeTerm) -> Self {
        let CompileTimeTerm::Concrete(int32_type_value) = int32.as_compile_time_term() else {
            unreachable!("the canonical Int32 type has a concrete type value")
        };
        let int32_normal = CompileTimeNormalForm::Concrete(int32_type_value);

        Self {
            integer_add: ProvisionalOperatorRecord {
                key: OperatorKey::new(Infix, "+"),
                declaration: ProvisionalOperatorDeclarationID { program, index: 0 },
                callable: ProvisionalOperatorCallableID { program, index: 0 },
                signature: ProvisionalCallableSignature {
                    parameter_types: [int32_normal.clone(), int32_normal.clone()],
                    result_type: int32_normal,
                },
                intrinsic: CompileTimeIntrinsic::IntegerAdd,
            },
        }
    }

    /// Resolves one source key without conferring callable or intrinsic authority.
    pub(crate) fn resolve_operator(
        &self,
        key: &OperatorKey,
    ) -> Option<ProvisionalOperatorSelection> {
        (key == &self.integer_add.key).then_some(ProvisionalOperatorSelection {
            declaration: self.integer_add.declaration,
        })
    }

    /// Returns the callable contract attached to an exact metadata selection.
    pub(crate) fn callable_signature(
        &self,
        operator: ProvisionalOperatorSelection,
    ) -> Option<&ProvisionalCallableSignature> {
        (operator.declaration == self.integer_add.declaration)
            .then_some(&self.integer_add.signature)
    }

    /// Selects the exact callable only when both operand types satisfy its signature.
    pub(crate) fn select_callable(
        &self,
        operator: ProvisionalOperatorSelection,
        operand_types: &[CompileTimeNormalForm],
    ) -> Option<ProvisionalCallableSelection> {
        let signature = self.callable_signature(operator)?;
        (operand_types == signature.parameter_types()).then_some(ProvisionalCallableSelection {
            operator: operator.declaration,
            callable: self.integer_add.callable,
        })
    }

    /// Maps one exact same-bridge callable selection to its compile-time operation.
    pub(crate) fn intrinsic_for(
        &self,
        selection: ProvisionalCallableSelection,
    ) -> Option<CompileTimeIntrinsic> {
        (selection.operator == self.integer_add.declaration
            && selection.callable == self.integer_add.callable)
            .then_some(self.integer_add.intrinsic)
    }
}

#[cfg(test)]
mod tests {
    use super::ProvisionalCompileTimeOperatorBridge;
    use crate::{CompileTimeIntrinsic, OperatorKey, SemanticProgramID, TypeStore};
    use lace_syntax::OperatorFixity;

    #[test]
    fn exact_key_signature_and_owner_jointly_authorize_integer_addition() {
        let first_program = SemanticProgramID::fresh();
        let first_types = TypeStore::new(first_program);
        let first = ProvisionalCompileTimeOperatorBridge::new(first_program, first_types.int32());
        let second_program = SemanticProgramID::fresh();
        let second_types = TypeStore::new(second_program);
        let second =
            ProvisionalCompileTimeOperatorBridge::new(second_program, second_types.int32());
        let plus = OperatorKey::new(OperatorFixity::Infix, "+");
        let operator = first
            .resolve_operator(&plus)
            .expect("the exact provisional key should resolve");
        let signature = first
            .callable_signature(operator)
            .expect("the same-bridge metadata selection should expose its signature");
        let callable = first
            .select_callable(operator, signature.parameter_types())
            .expect("two exact Int32 operands should select the provisional callable");

        assert_eq!(
            first.intrinsic_for(callable),
            Some(CompileTimeIntrinsic::IntegerAdd)
        );
        assert_eq!(
            second.intrinsic_for(callable),
            None,
            "a foreign callable selection must not acquire local intrinsic authority"
        );
        assert_ne!(
            operator,
            second
                .resolve_operator(&plus)
                .expect("the second program has its own provisional metadata identity")
        );
    }

    #[test]
    fn familiar_spelling_and_wrong_operand_types_select_nothing() {
        let program = SemanticProgramID::fresh();
        let types = TypeStore::new(program);
        let bridge = ProvisionalCompileTimeOperatorBridge::new(program, types.int32());
        let prefix_plus = OperatorKey::new(OperatorFixity::Prefix, "+");
        let infix_minus = OperatorKey::new(OperatorFixity::Infix, "-");
        let infix_plus = OperatorKey::new(OperatorFixity::Infix, "+");
        let operator = bridge
            .resolve_operator(&infix_plus)
            .expect("only the exact infix-plus key should resolve");
        let wrong_types = [
            crate::CompileTimeNormalForm::Concrete(
                match types.type_classifier().as_compile_time_term() {
                    crate::CompileTimeTerm::Concrete(value) => value,
                    _ => unreachable!("the Type classifier is concrete"),
                },
            ),
            bridge
                .callable_signature(operator)
                .expect("the exact operator should expose its signature")
                .parameter_types()[1]
                .clone(),
        ];

        assert!(bridge.resolve_operator(&prefix_plus).is_none());
        assert!(bridge.resolve_operator(&infix_minus).is_none());
        assert!(bridge.select_callable(operator, &wrong_types).is_none());
    }
}
