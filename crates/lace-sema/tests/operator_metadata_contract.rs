//! Public contracts for sealed operator identities and precedence meaning.
//!
//! Metadata is indexed across the complete provider closure before resolution,
//! while operator functions remain ordinary lexical declarations. These tests
//! inspect the immutable checked-program store to ensure the two identity
//! systems meet at explicit callable links rather than spelling conventions.

#[path = "support/operator_metadata.rs"]
mod support;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_sema::KernelSyntaxInput;

use lace_sema::{
    check_module, NameLookup, OperatorCallableRole, OperatorMetadataLookupError,
    PrecedenceAssociativity, PrecedenceComparison, SemanticFact, SemanticQuery,
};
use lace_source::SourceManager;
use lace_syntax::OperatorFixity;

#[test]
fn forward_metadata_seals_a_transitive_partial_order_and_callable_link() {
    let checked = check(
        "infix func +(left: Int32, right: Int32) -> Int32 { return left }\n\
         infix operator + : Addition\n\
         infix func +(left: Bool, right: Bool) -> Bool { return left }\n\
         precedence Addition {\n\
             lower_than: Multiplication;\n\
             higher_than: Comparison;\n\
             lower_than: Multiplication;\n\
             associativity: left\n\
         }\n\
         precedence Multiplication { higher_than: Addition }\n\
         precedence Comparison {}\n\
         precedence Unrelated { associativity: right }\n\
         precedence ExplicitNone { associativity: none }\n\
         func ordinary(value: Int32) -> Int32 { return value }\n",
    );
    let closure = primary_closure(&checked);
    let metadata = checked.operator_metadata();
    assert!(matches!(
        checked
            .declarations()
            .lookup(checked.module_scope(), "Addition"),
        NameLookup::NotFound
    ));
    assert!(matches!(
        checked.declarations().lookup(checked.module_scope(), "+"),
        NameLookup::Overloaded(_)
    ));
    let NameLookup::Unique(ordinary) = checked
        .declarations()
        .lookup(checked.module_scope(), "ordinary")
    else {
        panic!("the ordinary function should resolve uniquely");
    };
    assert_eq!(
        metadata.operator_for_callable(ordinary.declaration()),
        Ok(None),
        "a same-program ordinary callable has no operator role"
    );
    let addition = metadata
        .precedence_group_named(closure, "Addition")
        .unwrap()
        .expect("the forward-referenced group should resolve");
    let multiplication = metadata
        .precedence_group_named(closure, "Multiplication")
        .unwrap()
        .expect("the tighter group should resolve");
    let comparison = metadata
        .precedence_group_named(closure, "Comparison")
        .unwrap()
        .expect("the looser group should resolve");
    let unrelated = metadata
        .precedence_group_named(closure, "Unrelated")
        .unwrap()
        .expect("the incomparable group should resolve");
    let explicit_none = metadata
        .precedence_group_named(closure, "ExplicitNone")
        .unwrap()
        .expect("the explicit-none group should resolve");

    assert_eq!(
        metadata.precedence_group(addition).unwrap().associativity(),
        PrecedenceAssociativity::Left
    );
    assert_eq!(
        metadata
            .precedence_group(multiplication)
            .unwrap()
            .associativity(),
        PrecedenceAssociativity::None,
        "omitted associativity should normalize to `none`"
    );
    assert_eq!(
        metadata
            .precedence_group(explicit_none)
            .unwrap()
            .associativity(),
        metadata
            .precedence_group(multiplication)
            .unwrap()
            .associativity()
    );
    assert_eq!(
        metadata.compare_precedence(closure, multiplication, comparison),
        Ok(PrecedenceComparison::Higher),
        "comparison should use transitive reachability"
    );
    assert_eq!(
        metadata.compare_precedence(closure, comparison, multiplication),
        Ok(PrecedenceComparison::Lower)
    );
    assert_eq!(
        metadata.compare_precedence(closure, addition, addition),
        Ok(PrecedenceComparison::Equal)
    );
    assert_eq!(
        metadata.compare_precedence(closure, addition, unrelated),
        Ok(PrecedenceComparison::Incomparable)
    );

    let operator = metadata
        .operator_declared(closure, OperatorFixity::Infix, "+")
        .unwrap()
        .expect("the exact infix key should resolve");
    assert_eq!(
        metadata.operator_declared(closure, OperatorFixity::Prefix, "+"),
        Ok(None),
        "the same spelling at another fixity is a distinct key"
    );
    assert_eq!(
        metadata.operator_declared(closure, OperatorFixity::Infix, "-"),
        Ok(None),
        "fixity does not compensate for a different spelling"
    );
    assert_eq!(
        metadata.operator(operator).unwrap().precedence_group(),
        Some(addition)
    );
    let callables = metadata.callables(closure, operator).unwrap();
    assert_eq!(callables.len(), 2);
    for callable in callables {
        assert_eq!(callable.role(), OperatorCallableRole::Function);
        assert_eq!(
            callable.exposed_declaration(),
            callable.callable_declaration()
        );
        assert_eq!(
            metadata.operator_for_callable(callable.exposed_declaration()),
            Ok(Some(operator))
        );
    }
}

#[test]
fn generic_functions_requirements_and_members_preserve_distinct_callable_roles() {
    let checked = check(
        "precedence Addition {}\n\
         infix operator + : Addition\n\
         infix func +<T: Addable>(left: T, right: T) -> T { return left }\n\
         interface Addable {\n\
             infix func +(this, right: This) -> This\n\
         }\n\
         interface GenericAddable {\n\
             infix func +<T: Type>(this, right: T) -> This\n\
         }\n\
         implement Addable for Int32 {\n\
             infix func +(this, right: Int32) -> Int32 { return right }\n\
         }\n",
    );
    let closure = primary_closure(&checked);
    let metadata = checked.operator_metadata();
    let operator = metadata
        .operator_declared(closure, OperatorFixity::Infix, "+")
        .unwrap()
        .expect("the shared exact operator should resolve");
    let callables = metadata.callables(closure, operator).unwrap();

    assert_eq!(callables.len(), 4);
    for role in [
        OperatorCallableRole::Function,
        OperatorCallableRole::InterfaceRequirement,
        OperatorCallableRole::ImplementationMember,
    ] {
        assert!(
            callables.iter().any(|callable| callable.role() == role),
            "the inventory should retain the {role:?} role"
        );
    }
    let generic = callables
        .iter()
        .find(|callable| callable.role() == OperatorCallableRole::Function)
        .expect("the module function should be inventoried");
    assert_ne!(
        generic.exposed_declaration(),
        generic.callable_declaration(),
        "a locally generic operator must retain both wrapper and callable identities"
    );
    let generic_requirement = callables
        .iter()
        .find(|callable| {
            callable.role() == OperatorCallableRole::InterfaceRequirement
                && callable.exposed_declaration() != callable.callable_declaration()
        })
        .expect("a locally generic requirement should retain its wrapper boundary");
    assert_eq!(generic_requirement.operator(), operator);

    let NameLookup::Unique(interface) = checked
        .declarations()
        .lookup(checked.module_scope(), "Addable")
    else {
        panic!("Addable should denote one interface declaration");
    };
    let interface = interface.declaration();
    let constructor = checked
        .protocols()
        .constructor_for_declaration(interface)
        .expect("the interface should own a protocol constructor");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::ProtocolSignature(constructor))
        .expect("the interface signature should be checked eagerly");
    let SemanticFact::ProtocolSignature(signature) = record.fact() else {
        panic!("the query should retain a protocol-signature fact");
    };
    let [requirement] = signature.requirements() else {
        panic!("Addable should retain one operator requirement");
    };
    assert_eq!(
        requirement.contract().operator_declaration(),
        Some(operator)
    );

    let [implementation_binding] = checked.declarations().implementation_bindings() else {
        panic!("the fixture should contain one implementation");
    };
    let implementation = checked
        .declarations()
        .binding(*implementation_binding)
        .expect("the implementation binding should resolve");
    let implementation = checked
        .declarations()
        .select_content_under_substitutions(
            implementation.outermost_content(),
            interface.substitutions(),
        )
        .expect("the unspecialized implementation should use the source environment");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::ImplementationSignature(implementation))
        .expect("the conformance header should be checked eagerly");
    let SemanticFact::ImplementationSignature(header) = record.fact() else {
        panic!("the query should retain an implementation-signature fact");
    };
    let proposition = header
        .proposition()
        .expect("the conformance implementation should form one proposition");
    let record = checked
        .semantic_database()
        .record(SemanticQuery::SpecializedProtocolSignature(proposition))
        .expect("conformance checking should specialize the interface contract");
    let SemanticFact::SpecializedProtocolSignature(specialized) = record.fact() else {
        panic!("the query should retain a specialized-protocol fact");
    };
    let [specialized_requirement] = specialized.requirements() else {
        panic!("the specialized Addable contract should retain one requirement");
    };
    assert_eq!(
        specialized_requirement.contract().operator_declaration(),
        Some(operator),
        "protocol specialization must preserve exact operator identity"
    );
}

#[test]
fn metadata_handles_are_rejected_by_a_different_program_owner() {
    let source = "precedence Addition {}\n\
                  infix operator + : Addition\n\
                  infix func +(left: Int32, right: Int32) -> Int32 { return left }\n";
    let first = check(source);
    let second = check(source);
    let first_closure = primary_closure(&first);
    let first_metadata = first.operator_metadata();
    let first_provider = first_metadata
        .provider_projection(first_closure)
        .unwrap()
        .providers()[0];
    let first_group = first_metadata
        .precedence_group_named(first_closure, "Addition")
        .unwrap()
        .unwrap();
    let first_operator = first_metadata
        .operator_declared(first_closure, OperatorFixity::Infix, "+")
        .unwrap()
        .unwrap();
    let first_callable = first_metadata
        .callables(first_closure, first_operator)
        .unwrap()[0]
        .exposed_declaration();
    let second_metadata = second.operator_metadata();

    assert_eq!(
        second_metadata.provider(first_provider),
        Err(OperatorMetadataLookupError::ForeignProvider(first_provider))
    );
    assert_eq!(
        second_metadata.provider_projection(first_closure),
        Err(OperatorMetadataLookupError::ForeignModuleClosure(
            first_closure
        ))
    );
    assert_eq!(
        second_metadata.precedence_group(first_group),
        Err(OperatorMetadataLookupError::ForeignPrecedenceGroup(
            first_group
        ))
    );
    assert_eq!(
        second_metadata.operator(first_operator),
        Err(OperatorMetadataLookupError::ForeignOperator(first_operator))
    );
    assert_eq!(
        second_metadata.operator_for_callable(first_callable),
        Err(OperatorMetadataLookupError::ForeignCallable(first_callable))
    );
}

fn primary_closure(checked: &lace_sema::CheckedProgram) -> lace_sema::ModuleProviderClosureID {
    checked
        .provider_visibility_context(checked.module_scope())
        .expect("the primary module scope owns one provider closure")
        .module_closure()
}

fn check(text: &str) -> lace_sema::CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let module = support::parse_module(&mut sources, "operator-metadata-contract.lace", text);
    check_module(KernelSyntaxInput::new(kernel.module()), &module).unwrap_or_else(|error| {
        panic!(
            "operator metadata fixture should check: {:?}",
            error
                .diagnostics()
                .iter()
                .map(|diagnostic| diagnostic.message())
                .collect::<Vec<_>>()
        )
    })
}
