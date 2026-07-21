//! Public contracts for preserving checked generics in program-owned LIR.
//!
//! Generic lowering is deliberately not monomorphization. It translates the
//! checked program once, retaining symbolic binders, substitution environments,
//! and selected conformance evidence so that a later phase can plan concrete
//! instances without consulting semantic state or repeating name lookup.

use lace_ir::{
    dump_lir_program, GenericLIRBinder, GenericLIRBinderPresentation, GenericLIRBuiltinType,
    GenericLIRCompileTimeIntrinsic, GenericLIRCompileTimeTerm, GenericLIRCompileTimeTermID,
    GenericLIRCompileTimeTermKind, GenericLIRConcreteValue, GenericLIRDeclaration,
    GenericLIRDeclarationKind, GenericLIREvidence, GenericLIRFunction, GenericLIRFunctionReference,
    GenericLIRGeneric, GenericLIRImplementationKind, GenericLIRInstruction,
    GenericLIRInstructionKind, GenericLIRProgram, GenericLIRSubstitutionEnvironmentID,
    GenericLIRSubstitutionEnvironmentKind, GenericLIRTerminatorKind, GenericLIRType,
    GenericLIRValueID,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::{parse_standard_kernel, StandardKernelModule};

const CONSTRAINED_PROGRAM: &str = "\
interface Unary {
    func apply(this, value: Int32) -> Int32
    func reapply(this, value: Int32) -> Int32
}

implement Unary for Int32 {
    func apply(this, value: Int32) -> Int32 { return value }
    func reapply(this, value: Int32) -> Int32 { return value }
}

func inner<T: Unary>(value: T) -> T { return value }
func outer<T: Unary>(value: T) -> T { return inner(value) }
func caller(value: Int32) -> Int32 { return outer(value) }
func second_caller(value: Int32) -> Int32 { return outer(value) }
";

#[test]
fn type_template_retains_its_wrapper_binder_and_symbolic_signature() {
    let lir = lower("func identity<T>(value: T) -> T { return value }\n");
    let identity = generic_named(&lir, "identity");
    let [binder_id] = identity.binders() else {
        panic!("identity should retain its type-valued binder");
    };
    let binder = resolve_binder(&lir, *binder_id);

    assert_eq!(identity.written_parameter_count(), 1);
    assert!(identity.requirements().is_empty());
    assert_eq!(binder.generic(), identity.id());
    assert_eq!(binder_name(&lir, binder), Some("T"));
    assert_builtin_type(&lir, binder.parameter_type(), GenericLIRBuiltinType::Type);

    let function = inner_function(&lir, identity);
    let [parameter] = function.parameters() else {
        panic!("identity should retain its sole runtime parameter");
    };
    let function_declaration = lir
        .declaration(function.declaration())
        .expect("identity's inner declaration should resolve");
    assert_eq!(
        function_declaration.outer_content(),
        Some(identity.declaration())
    );
    assert_eq!(
        declaration_name(&lir, parameter.declaration()),
        Some("value")
    );
    assert_eq!(parameter.type_(), function.return_type());
    assert_binder_term(
        &lir,
        parameter.type_().term(),
        binder,
        lir.empty_environment(),
    );

    let block = only_block(function);
    assert!(block.instructions().is_empty());
    assert_return(block.terminator().kind(), parameter.value());
    assert_eq!(
        lir.functions()
            .iter()
            .filter(|candidate| {
                declaration_name(&lir, candidate.declaration()) == Some("identity")
            })
            .count(),
        1,
        "generic lowering must retain one template, not synthesize an instance"
    );
}

#[test]
fn protocol_written_parameter_count_does_not_claim_a_telescope_prefix() {
    let lir = lower(
        "interface Pair<Other: Type> {}\n\
         func preserve<T: Pair<Int32>>(value: T) -> T { return value }\n",
    );
    let pair = generic_named(&lir, "Pair");
    let [this_id, other_id] = pair.binders() else {
        panic!("Pair should retain synthesized This before its written parameter")
    };

    assert_eq!(pair.written_parameter_count(), 1);
    assert_eq!(
        *resolve_binder(&lir, *this_id).presentation(),
        GenericLIRBinderPresentation::InterfaceThis
    );
    assert_eq!(
        *resolve_binder(&lir, *other_id).presentation(),
        GenericLIRBinderPresentation::Written
    );
}

#[test]
fn nested_template_metadata_stays_symbolic_across_enclosing_specializations() {
    let lir = lower(
        "interface Projector {\n\
             func project<N: This>(this) -> This\n\
         }\n\
         implement<T: Type> Projector for T {\n\
             func project<N: T>(this) -> T { return this }\n\
         }\n\
         func retain<T: Projector>(value: T) -> T { return value }\n\
         func retain_i32(value: Int32) -> Int32 { return retain(value) }\n\
         func retain_int(value: Int) -> Int { return retain(value) }\n",
    );
    let mut generics = lir.declarations().iter().filter_map(|declaration| {
        let GenericLIRDeclarationKind::Generic(generic) = declaration.kind() else {
            return None;
        };
        lir.generic(generic)
    });
    let implementation_outer = generics
        .clone()
        .find(|generic| {
            let [binder] = generic.binders() else {
                return false;
            };
            binder_name(&lir, resolve_binder(&lir, *binder)) == Some("T")
                && matches!(
                    lir.declaration(generic.inner_declaration())
                        .map(GenericLIRDeclaration::kind),
                    Some(GenericLIRDeclarationKind::Implementation(_))
                )
        })
        .expect("the generic conformance should retain its T template");
    let nested_project = generics
        .find(|generic| {
            generic
                .binders()
                .iter()
                .any(|binder| binder_name(&lir, resolve_binder(&lir, *binder)) == Some("N"))
                && matches!(
                    lir.declaration(generic.inner_declaration())
                        .map(GenericLIRDeclaration::kind),
                    Some(GenericLIRDeclarationKind::Function(_))
                )
        })
        .expect("the selected generic requirement implementation should retain N");
    let [outer_t] = implementation_outer.binders() else {
        unreachable!("the matching generic has one T binder")
    };
    let [nested_n] = nested_project.binders() else {
        panic!("project should retain one nested N binder")
    };

    assert_binder_term(
        &lir,
        resolve_binder(&lir, *nested_n).parameter_type().term(),
        resolve_binder(&lir, *outer_t),
        lir.empty_environment(),
    );
    let (_, int32_call, _) = only_returned_call(function_named(&lir, "retain_i32"));
    let (_, int_call, _) = only_returned_call(function_named(&lir, "retain_int"));
    let int32_implementation = lir
        .conformance_witness(concrete_evidence(&lir, int32_call.environment()))
        .expect("Int32 evidence should resolve");
    let int_implementation = lir
        .conformance_witness(concrete_evidence(&lir, int_call.environment()))
        .expect("Int evidence should resolve");
    let [mapping] = int32_implementation.requirements() else {
        panic!("Projector evidence should retain its generic project mapping")
    };
    let lace_ir::GenericLIRRequirementImplementationReference::Generic(selected_project) =
        mapping.implementation()
    else {
        panic!("a generic requirement must map to its selected generic wrapper")
    };
    assert_eq!(selected_project.generic(), nested_project.id());
    assert_eq!(
        selected_project.environment(),
        int32_implementation.implementation().environment(),
        "a direct generic member inherits the selected implementation frame"
    );
    assert_eq!(
        int32_implementation.implementation().implementation(),
        int_implementation.implementation().implementation(),
        "both evidence records should select the same implementation template"
    );
    assert_ne!(
        int32_implementation.implementation().environment(),
        int_implementation.implementation().environment(),
        "the two subjects should retain distinct enclosing specialization frames"
    );
}

#[test]
fn dependent_telescope_retains_t_n_v_order_and_declared_types() {
    let lir = lower("func dependent<T: Type, N: Int32, V: T>(value: T) -> T { return value }\n");
    let dependent = generic_named(&lir, "dependent");
    let [t_id, n_id, v_id] = dependent.binders() else {
        panic!("dependent should retain its complete three-binder telescope");
    };
    let t = resolve_binder(&lir, *t_id);
    let n = resolve_binder(&lir, *n_id);
    let v = resolve_binder(&lir, *v_id);

    assert_eq!(dependent.written_parameter_count(), 3);
    assert_eq!(
        [
            binder_name(&lir, t),
            binder_name(&lir, n),
            binder_name(&lir, v)
        ],
        [Some("T"), Some("N"), Some("V")]
    );
    assert_builtin_type(&lir, t.parameter_type(), GenericLIRBuiltinType::Type);
    assert_builtin_type(&lir, n.parameter_type(), GenericLIRBuiltinType::Int32);
    assert_eq!(
        v.parameter_type().term(),
        inner_function(&lir, dependent).return_type().term(),
        "the later value binder's type must refer to the exact earlier T binder"
    );
    assert_binder_term(&lir, v.parameter_type().term(), t, lir.empty_environment());

    let function = inner_function(&lir, dependent);
    let [parameter] = function.parameters() else {
        panic!("dependent should retain one runtime parameter");
    };
    assert_eq!(parameter.type_(), function.return_type());
    assert_binder_term(&lir, parameter.type_().term(), t, lir.empty_environment());
    assert!(only_block(function).instructions().is_empty());
}

#[test]
fn a_compile_time_binder_used_at_runtime_is_materialized_explicitly() {
    let lir = lower("func value<N: Int32>() -> Int32 { return N }\n");
    let value = generic_named(&lir, "value");
    let [binder_id] = value.binders() else {
        panic!("value should retain N");
    };
    let binder = resolve_binder(&lir, *binder_id);
    let function = inner_function(&lir, value);

    assert!(
        function.parameters().is_empty(),
        "a compile-time binder is not a runtime function parameter"
    );
    assert_builtin_type(&lir, binder.parameter_type(), GenericLIRBuiltinType::Int32);

    let block = only_block(function);
    let [instruction] = block.instructions() else {
        panic!("runtime use of N should introduce one materialization instruction");
    };
    let GenericLIRInstructionKind::MaterializeCompileTimeTerm { term } = instruction.kind() else {
        panic!("runtime use of N must not become an ordinary integer constant");
    };
    assert_binder_term(&lir, *term, binder, lir.empty_environment());
    assert_eq!(instruction.result_type(), binder.parameter_type());
    assert_return(block.terminator().kind(), instruction.result());
}

#[test]
fn definitionally_equal_concrete_calls_share_one_environment_and_template() {
    let lir = lower_with_prelude(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func from_sum() -> Int32 { return value<3 + 1>() }\n\
         func from_literal() -> Int32 { return value<4>() }\n",
    );
    let value = generic_named(&lir, "value");
    let value_template = inner_function(&lir, value);
    let (_, from_sum_reference, from_sum_arguments) =
        only_returned_call(function_named(&lir, "from_sum"));
    let (_, from_literal_reference, from_literal_arguments) =
        only_returned_call(function_named(&lir, "from_literal"));

    assert!(from_sum_arguments.is_empty());
    assert!(from_literal_arguments.is_empty());
    assert_eq!(from_sum_reference.template(), value_template.id());
    assert_eq!(from_literal_reference.template(), value_template.id());
    assert_eq!(
        from_sum_reference.environment(),
        from_literal_reference.environment(),
        "canonical 3 + 1 and 4 must select the same substitution environment"
    );

    let environment = lir
        .environment(from_sum_reference.environment())
        .expect("the call environment should belong to this LIR program");
    let GenericLIRSubstitutionEnvironmentKind::Frame {
        parent,
        generic,
        arguments,
        evidence,
    } = environment.kind()
    else {
        panic!("the concrete application should add one substitution frame");
    };
    assert_eq!(*parent, lir.empty_environment());
    assert_eq!(generic.generic(), value.id());
    assert_eq!(generic.environment(), lir.empty_environment());
    assert!(evidence.is_empty());
    let [argument] = arguments.as_slice() else {
        panic!("value should receive one canonical compile-time argument");
    };
    assert_signed_integer(&lir, *argument, 32, 4);
    assert_eq!(
        lir.functions()
            .iter()
            .filter(|candidate| declaration_name(&lir, candidate.declaration()) == Some("value"))
            .count(),
        1,
        "the generic LIR must not contain a value<4> function instance"
    );
}

#[test]
fn generic_forwarding_uses_the_callers_rigid_term_without_duplicating_a_template() {
    let lir = lower(
        "func identity<T>(value: T) -> T { return value }\n\
         func relay<U>(value: U) -> U { return identity<U>(value) }\n",
    );
    let identity = generic_named(&lir, "identity");
    let relay = generic_named(&lir, "relay");
    let [u_id] = relay.binders() else {
        panic!("relay should retain U");
    };
    let u = resolve_binder(&lir, *u_id);
    let identity_template = inner_function(&lir, identity);
    let relay_template = inner_function(&lir, relay);
    let (instruction, call, runtime_arguments) = only_returned_call(relay_template);

    assert_eq!(call.template(), identity_template.id());
    assert_eq!(runtime_arguments, &[relay_template.parameters()[0].value()]);
    assert_binder_term(
        &lir,
        instruction.result_type().term(),
        u,
        lir.empty_environment(),
    );

    let environment = lir
        .environment(call.environment())
        .expect("the forwarding environment should be program-owned");
    let GenericLIRSubstitutionEnvironmentKind::Frame {
        parent,
        generic,
        arguments,
        evidence,
    } = environment.kind()
    else {
        panic!("identity<U> should retain one substitution frame");
    };
    assert_eq!(*parent, lir.empty_environment());
    assert_eq!(generic.generic(), identity.id());
    assert_eq!(generic.environment(), lir.empty_environment());
    let [forwarded_type] = arguments.as_slice() else {
        panic!("identity should receive one forwarded type argument");
    };
    assert_binder_term(&lir, *forwarded_type, u, lir.empty_environment());
    assert!(evidence.is_empty());
    assert_eq!(
        lir.functions()
            .iter()
            .filter(|candidate| {
                declaration_name(&lir, candidate.declaration()) == Some("identity")
            })
            .count(),
        1,
        "forwarding must reference identity's template rather than clone it"
    );
    assert!(
        dump_lir_program(&lir).contains("call identity(%0) [substitutions: frame identity<U>] : U"),
        "the dump must retain the forwarding frame and its exact generic identity"
    );
}

#[test]
fn symbolic_value_application_retains_an_owned_intrinsic_term() {
    let lir = lower_with_prelude(
        "func value<N: Int32>() -> Int32 { return N }\n\
         func offset<M: Int32>() -> Int32 { return value<M + 1>() }\n",
    );
    let value = generic_named(&lir, "value");
    let offset = generic_named(&lir, "offset");
    let [m_id] = offset.binders() else {
        panic!("offset should retain M");
    };
    let m = resolve_binder(&lir, *m_id);
    let (_, call, _) = only_returned_call(inner_function(&lir, offset));

    assert_eq!(call.template(), inner_function(&lir, value).id());
    let environment = lir
        .environment(call.environment())
        .expect("the symbolic call environment should be program-owned");
    let GenericLIRSubstitutionEnvironmentKind::Frame {
        arguments,
        evidence,
        ..
    } = environment.kind()
    else {
        panic!("value<M + 1> should retain one substitution frame");
    };
    assert!(evidence.is_empty());
    let [argument] = arguments.as_slice() else {
        panic!("value should receive one symbolic argument");
    };
    let GenericLIRCompileTimeTermKind::IntrinsicApplication {
        intrinsic,
        arguments,
    } = resolve_term(&lir, *argument).kind()
    else {
        panic!("M + 1 should remain a structural compile-time operation");
    };
    assert_eq!(*intrinsic, GenericLIRCompileTimeIntrinsic::AddInteger);
    let [left, right] = arguments.as_slice() else {
        panic!("integer addition should retain its two operands");
    };
    assert_binder_term(&lir, *left, m, lir.empty_environment());
    assert_signed_integer(&lir, *right, 32, 1);
}

#[test]
fn constrained_calls_retain_abstract_and_complete_concrete_evidence() {
    let lir = lower(CONSTRAINED_PROGRAM);
    let unary_generic = generic_named(&lir, "Unary");
    let unary_declaration = lir
        .declaration(unary_generic.inner_declaration())
        .expect("Unary's protocol content should resolve inside its generic wrapper");
    let GenericLIRDeclarationKind::Protocol(unary_id) = unary_declaration.kind() else {
        panic!("Unary should lower as a protocol constructor");
    };
    let unary = lir
        .protocol_constructor(unary_id)
        .expect("Unary's constructor should be program-owned");
    let [apply_requirement_id, reapply_requirement_id] = unary.requirements() else {
        panic!("Unary should retain both callable requirements in declaration order");
    };

    let inner = generic_named(&lir, "inner");
    let outer = generic_named(&lir, "outer");
    let [inner_requirement_id] = inner.requirements() else {
        panic!("inner should retain one abstract requirement");
    };
    let [outer_requirement_id] = outer.requirements() else {
        panic!("outer should retain one abstract requirement");
    };
    assert_ne!(
        inner_requirement_id, outer_requirement_id,
        "equal requirement ordinals in different generics need distinct identities"
    );
    assert_requirement_subject(&lir, *inner_requirement_id, inner.binders()[0], unary.id());
    assert_requirement_subject(&lir, *outer_requirement_id, outer.binders()[0], unary.id());

    let (_, forwarded_call, _) = only_returned_call(inner_function(&lir, outer));
    let forwarded_environment = lir
        .environment(forwarded_call.environment())
        .expect("the forwarded call environment should resolve");
    let GenericLIRSubstitutionEnvironmentKind::Frame {
        arguments,
        evidence,
        ..
    } = forwarded_environment.kind()
    else {
        panic!("the call from outer to inner should retain a frame");
    };
    let [forwarded_subject] = arguments.as_slice() else {
        panic!("inner should receive outer's one type argument");
    };
    assert_binder_term(
        &lir,
        *forwarded_subject,
        resolve_binder(&lir, outer.binders()[0]),
        lir.empty_environment(),
    );
    let [GenericLIREvidence::Abstract(forwarded_requirement)] = evidence.as_slice() else {
        panic!("the parametric body must forward its own evidence slot");
    };
    assert_eq!(forwarded_requirement.requirement(), *outer_requirement_id);
    assert_eq!(forwarded_requirement.environment(), lir.empty_environment());

    let (_, concrete_call, _) = only_returned_call(function_named(&lir, "caller"));
    let concrete_environment = lir
        .environment(concrete_call.environment())
        .expect("the concrete call environment should resolve");
    let GenericLIRSubstitutionEnvironmentKind::Frame {
        arguments,
        evidence,
        ..
    } = concrete_environment.kind()
    else {
        panic!("the call from caller to outer should retain a frame");
    };
    let [subject] = arguments.as_slice() else {
        panic!("outer should receive one concrete subject type");
    };
    assert_builtin_term(&lir, *subject, GenericLIRBuiltinType::Int32);
    let [GenericLIREvidence::Concrete(witness_id)] = evidence.as_slice() else {
        panic!("the concrete call should retain the selected Unary witness");
    };
    let witness = lir
        .conformance_witness(*witness_id)
        .expect("the concrete evidence ID should resolve in this program");
    let proposition = lir
        .protocol_proposition(witness.proposition())
        .expect("the witness proposition should be self-contained");
    assert_eq!(proposition.constructor(), unary.id());
    let [witness_subject] = proposition.arguments() else {
        panic!("Unary's proposition should contain its subject");
    };
    assert_builtin_term(&lir, *witness_subject, GenericLIRBuiltinType::Int32);

    let implementation_reference = witness.implementation();
    assert!(lir
        .environment(implementation_reference.environment())
        .is_some());
    let implementation = lir
        .implementation(implementation_reference.implementation())
        .expect("the selected conformance implementation should resolve");
    assert_eq!(
        implementation.kind(),
        GenericLIRImplementationKind::Conformance
    );
    let implementation_declaration_reference = implementation_reference;
    let implementation_declaration = lir
        .declaration(implementation.declaration())
        .expect("the conformance implementation declaration should resolve");
    assert_eq!(
        implementation_declaration_reference.environment(),
        lir.empty_environment(),
        "this concrete implementation occurrence has no enclosing generic frame"
    );
    assert_eq!(
        implementation_declaration.kind(),
        GenericLIRDeclarationKind::Implementation(implementation.id())
    );

    let [apply_mapping, reapply_mapping] = witness.requirements() else {
        panic!("the complete Unary witness should map both requirements exactly once");
    };
    for (mapping, requirement_id, expected_name) in [
        (apply_mapping, *apply_requirement_id, "apply"),
        (reapply_mapping, *reapply_requirement_id, "reapply"),
    ] {
        let requirement_reference = mapping.requirement();
        assert!(lir
            .environment(requirement_reference.environment())
            .is_some());
        let requirement_declaration = lir
            .declaration(requirement_reference.declaration())
            .expect("the specialized requirement declaration should resolve");
        assert_eq!(
            requirement_declaration.kind(),
            GenericLIRDeclarationKind::FunctionRequirement(requirement_id),
            "witness mappings must follow protocol requirement declaration order"
        );
        let requirement = lir
            .protocol_requirement(requirement_id)
            .expect("the mapped protocol requirement should resolve");
        assert_eq!(requirement.protocol(), unary.id());
        assert_eq!(
            requirement.declaration(),
            requirement_reference.declaration()
        );

        let lace_ir::GenericLIRRequirementImplementationReference::Function(
            selected_implementation,
        ) = mapping.implementation()
        else {
            panic!("Unary.{expected_name} should map to the selected Lace function");
        };
        assert!(lir
            .environment(selected_implementation.environment())
            .is_some());
        let selected_function = lir
            .function(selected_implementation.template())
            .expect("the exact selected requirement implementation should resolve");
        assert!(
            implementation
                .direct_members()
                .contains(&selected_function.declaration()),
            "the selected requirement body must be an exact member of the chosen conformance"
        );
        assert_eq!(
            declaration_name(&lir, selected_function.declaration()),
            Some(expected_name)
        );
    }

    let (_, second_concrete_call, _) = only_returned_call(function_named(&lir, "second_caller"));
    assert_eq!(
        second_concrete_call.environment(),
        concrete_call.environment(),
        "equal complete argument and evidence vectors must reuse one environment"
    );
    assert_eq!(
        concrete_evidence(&lir, second_concrete_call.environment()),
        witness.id(),
        "equal proposition/implementation/mapping tuples must reuse one witness"
    );
}

#[test]
fn generic_lir_is_self_contained_owner_checked_and_deterministically_dumped() {
    // `lower` destroys all parsing and semantic state before returning. Every
    // observation below therefore goes through GenericLIRProgram alone.
    let first = lower(CONSTRAINED_PROGRAM);
    let second = lower(CONSTRAINED_PROGRAM);

    let second_module = &second.modules()[0];
    let second_outer_declaration = declaration_named(&second, "outer");
    let second_outer_binding = second_outer_declaration.binding();
    let second_outer = generic_named(&second, "outer");
    let second_binder = resolve_binder(&second, second_outer.binders()[0]);
    let second_function = inner_function(&second, second_outer);
    let second_requirement = second_outer.requirements()[0];
    let (_, second_call, _) = only_returned_call(function_named(&second, "caller"));
    let second_environment = second_call.environment();
    let second_witness = concrete_evidence(&second, second_environment);
    let second_implementation = second
        .conformance_witness(second_witness)
        .expect("the second witness should resolve")
        .implementation()
        .implementation();
    let second_proposition = second
        .conformance_witness(second_witness)
        .expect("the second witness should resolve")
        .proposition();
    let second_constructor = second
        .protocol_proposition(second_proposition)
        .expect("the second proposition should resolve")
        .constructor();
    let second_protocol_requirement = second
        .protocol_constructor(second_constructor)
        .expect("the second constructor should resolve")
        .requirements()[0];

    assert!(first.module(second_module.id()).is_none());
    assert!(first.binding(second_outer_binding).is_none());
    assert!(first.declaration(second_outer_declaration.id()).is_none());
    assert!(first.generic(second_outer.id()).is_none());
    assert!(first.binder(second_binder.id()).is_none());
    assert!(first.term(second_function.return_type().term()).is_none());
    assert!(first.function(second_function.id()).is_none());
    assert!(first.conformance_requirement(second_requirement).is_none());
    assert!(first.environment(second.empty_environment()).is_none());
    assert!(first.environment(second_environment).is_none());
    assert!(first.conformance_witness(second_witness).is_none());
    assert!(first.implementation(second_implementation).is_none());
    assert!(first.protocol_proposition(second_proposition).is_none());
    assert!(first.protocol_constructor(second_constructor).is_none());
    assert!(first
        .protocol_requirement(second_protocol_requirement)
        .is_none());

    let first_dump = dump_lir_program(&first);
    assert_eq!(
        first_dump,
        dump_lir_program(&second),
        "diagnostic dumps must depend on structure, not process-global owner IDs"
    );
    assert!(
        first_dump.contains("frame inner<T> {evidence: abstract outer.requirement#0}"),
        "the dump must retain the applied generic frame and exact abstract evidence"
    );
    assert!(
        first_dump.contains(
            "concrete witness#0 {proposition: Unary for Int32; implementation: conformance#0; requirements: [apply@{frame Unary<Int32>} -> apply, reapply@{frame Unary<Int32>} -> reapply]}"
        ),
        "the dump must expose the concrete proposition, implementation, and ordered mappings"
    );
}

fn assert_requirement_subject(
    program: &GenericLIRProgram,
    requirement_id: lace_ir::GenericLIRConformanceRequirementID,
    binder_id: lace_ir::GenericLIRBinderID,
    expected_constructor: lace_ir::GenericLIRProtocolConstructorID,
) {
    let requirement = program
        .conformance_requirement(requirement_id)
        .expect("the generic requirement should resolve");
    let proposition = program
        .protocol_proposition(requirement.proposition())
        .expect("the generic requirement proposition should resolve");
    assert_eq!(proposition.constructor(), expected_constructor);
    let [subject] = proposition.arguments() else {
        panic!("the proposition should contain its generic subject");
    };
    assert_binder_term(
        program,
        *subject,
        resolve_binder(program, binder_id),
        program.empty_environment(),
    );
}

fn concrete_evidence(
    program: &GenericLIRProgram,
    environment: GenericLIRSubstitutionEnvironmentID,
) -> lace_ir::GenericLIRConformanceWitnessID {
    let environment = program
        .environment(environment)
        .expect("the concrete call environment should resolve");
    let GenericLIRSubstitutionEnvironmentKind::Frame { evidence, .. } = environment.kind() else {
        panic!("the concrete call should retain a substitution frame");
    };
    let [GenericLIREvidence::Concrete(witness)] = evidence.as_slice() else {
        panic!("the concrete call should retain exactly one witness");
    };
    *witness
}

fn assert_binder_term(
    program: &GenericLIRProgram,
    term_id: GenericLIRCompileTimeTermID,
    binder: &GenericLIRBinder,
    expected_environment: GenericLIRSubstitutionEnvironmentID,
) {
    let GenericLIRCompileTimeTermKind::Binder(actual) = resolve_term(program, term_id).kind()
    else {
        panic!("a rigid generic parameter should lower as a binder term");
    };
    assert_eq!(actual.binder(), binder.id());
    assert_eq!(actual.environment(), expected_environment);
}

fn assert_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    assert_builtin_term(program, type_.term(), expected);
}

fn assert_builtin_term(
    program: &GenericLIRProgram,
    term_id: GenericLIRCompileTimeTermID,
    expected: GenericLIRBuiltinType,
) {
    let GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual)) =
        resolve_term(program, term_id).kind()
    else {
        panic!("expected a concrete built-in type term");
    };
    assert_eq!(*actual, expected);
}

fn assert_signed_integer(
    program: &GenericLIRProgram,
    term_id: GenericLIRCompileTimeTermID,
    expected_bit_width: u16,
    expected_value: i128,
) {
    let GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::SignedInteger {
        type_,
        bit_width,
        value,
    }) = resolve_term(program, term_id).kind()
    else {
        panic!("expected a concrete signed integer term");
    };
    assert_builtin_type(program, *type_, GenericLIRBuiltinType::Int32);
    assert_eq!(*bit_width, expected_bit_width);
    assert_eq!(*value, expected_value);
}

fn resolve_binder(
    program: &GenericLIRProgram,
    id: lace_ir::GenericLIRBinderID,
) -> &GenericLIRBinder {
    program
        .binder(id)
        .expect("the binder should belong to this generic LIR program")
}

fn resolve_term(
    program: &GenericLIRProgram,
    id: GenericLIRCompileTimeTermID,
) -> &GenericLIRCompileTimeTerm {
    program
        .term(id)
        .expect("the term should belong to this generic LIR program")
}

fn generic_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRGeneric {
    let declaration = declaration_named(program, name);
    let GenericLIRDeclarationKind::Generic(id) = declaration.kind() else {
        panic!("`{name}` should be a generic wrapper");
    };
    program
        .generic(id)
        .expect("the generic wrapper should resolve through its owning program")
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRFunction {
    let declaration = declaration_named(program, name);
    let GenericLIRDeclarationKind::Function(id) = declaration.kind() else {
        panic!("`{name}` should be an ordinary function");
    };
    program
        .function(id)
        .expect("the function should resolve through its owning program")
}

fn declaration_named<'program>(
    program: &'program GenericLIRProgram,
    name: &str,
) -> &'program GenericLIRDeclaration {
    program
        .bindings()
        .iter()
        .find(|binding| binding.name().text() == Some(name))
        .and_then(|binding| program.declaration(binding.outermost_content()))
        .unwrap_or_else(|| panic!("expected a top-level declaration named `{name}`"))
}

fn binder_name<'program>(
    program: &'program GenericLIRProgram,
    binder: &GenericLIRBinder,
) -> Option<&'program str> {
    declaration_name(program, binder.declaration())
}

fn declaration_name(
    program: &GenericLIRProgram,
    declaration: lace_ir::GenericLIRDeclarationID,
) -> Option<&str> {
    let declaration = program.declaration(declaration)?;
    program.binding(declaration.binding())?.name().text()
}

fn inner_function<'program>(
    program: &'program GenericLIRProgram,
    generic: &GenericLIRGeneric,
) -> &'program GenericLIRFunction {
    let declaration = program
        .declaration(generic.inner_declaration())
        .expect("the generic's inner declaration should resolve");
    let GenericLIRDeclarationKind::Function(id) = declaration.kind() else {
        panic!("the generic wrapper should contain a function template");
    };
    program
        .function(id)
        .expect("the generic function template should resolve")
}

fn only_block(function: &GenericLIRFunction) -> &lace_ir::GenericLIRBlock {
    let [block] = function.blocks() else {
        panic!("the source function should lower to one entry block");
    };
    block
}

fn only_returned_call(
    function: &GenericLIRFunction,
) -> (
    &GenericLIRInstruction,
    GenericLIRFunctionReference,
    &[GenericLIRValueID],
) {
    let block = only_block(function);
    let [instruction] = block.instructions() else {
        panic!("the function should contain exactly one call instruction");
    };
    let GenericLIRInstructionKind::Call {
        callable,
        arguments,
        ..
    } = instruction.kind()
    else {
        panic!("the function's only instruction should be a call");
    };
    let lace_ir::GenericLIRCallableReference::Function(function) = callable else {
        panic!("the source call should target a Lace function template");
    };
    assert_return(block.terminator().kind(), instruction.result());
    (instruction, *function, arguments)
}

fn assert_return(terminator: &GenericLIRTerminatorKind, expected: GenericLIRValueID) {
    let GenericLIRTerminatorKind::Return(actual) = terminator else {
        panic!("the straight-line generic fixture should end by returning")
    };
    assert_eq!(*actual, expected);
}

fn lower(text: &str) -> GenericLIRProgram {
    let module = parse_module(text);
    let checked = lace_sema::check_module(module.kernel_input(), module.module())
        .expect("the generic contract source should pass semantic analysis");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free lowering fixture should lower to generic LIR")
}

fn parse_module(text: &str) -> StandardKernelModule {
    StandardKernelModule::parse("generic-lir-lowering-contract.lace", text)
}

/// Checks source-level operator use through the same embedded prelude as the compiler driver.
///
/// Most contracts in this file deliberately remain kernel-only. Compile-time
/// `+`, however, is ordinary declaration-backed syntax, so only fixtures that
/// use it cross the production prelude boundary before generic lowering.
fn lower_with_prelude(text: &str) -> GenericLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude_id = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_id = sources.add_source("generic-lir-lowering-contract.lace", text);
    let prelude = parse_source(&sources, prelude_id);
    let user = parse_source(&sources, user_id);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the embedded prelude and generic LIR contract source should check");
    lace_ir::lower_checked_program(&checked)
        .expect("the struct-free prelude fixture should lower to generic LIR")
}

fn parse_source(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));

    lace_syntax::parse_module_chunk(&lexed, module_chunk)
        .expect("test source should parse as a module")
}
