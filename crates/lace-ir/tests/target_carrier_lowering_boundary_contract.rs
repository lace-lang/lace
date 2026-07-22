//! Generic-LIR contracts for authenticated target-owned types and values.
//!
//! Semantic checking owns authentication and target-dependent literal bounds.
//! Generic LIR must preserve those checked facts without copying semantic arena
//! identities or prematurely choosing a native representation. These contracts
//! therefore observe three independent promises: every program retains its
//! selected target and admitted facility inventory; target carrier and pointer
//! types are structural generic terms; and target integer literals become
//! ordinary typed SSA constants. Runtime use still stops at the narrower
//! monomorphic capability boundary until the following target-lowering
//! increments provide sealed representations.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use std::collections::HashSet;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::parse_plain_module;
use lace_ir::{
    dump_lir_program, lower_checked_program, monomorphize_lir, plan_monomorphic_specializations,
    GenericLIRBuiltinType, GenericLIRCallableReference, GenericLIRCompileTimeTermKind,
    GenericLIRConcreteValue, GenericLIRFunction, GenericLIRInstructionKind, GenericLIRProgram,
    GenericLIRTargetCarrier, GenericLIRTargetOperationKind, GenericLIRTargetPointerConstructorKind,
    GenericLIRType, LIRCallAuthorization, LIRCallableEffects,
};
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSyntaxInput,
    KernelSyntaxInput, KnownEnvironmentModule, LogicalModuleSyntaxInput, ModuleSyntaxInput,
    ParsedScrapSyntaxInput, SemanticProgramInput,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, Target};

const C_SOURCE: &str = "target(c_int) type Int;\n\
                        target(c_size) type Size;\n\
                        target(c_raw_pointer) type RawPtr;\n\
                        target(c_pointer) type Ptr<T>;\n\
                        target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_SOURCE: &str = "target(posix_ssize) type SSize;\n";

// The selected target is an input to semantic checking, not a fact for generic
// lowering to resolve again. Equality with the checked program's complete
// description protects that single-authority boundary more directly than
// comparing one target name or one ABI field.
//
#[test]
fn generic_lir_retains_the_exact_selected_target_description() {
    let checked = check("func main() -> Int32 { return 0 }\n", TargetModules::None);
    let expected_target = checked.target_description();

    let lowered = lower_checked_program(&checked).expect("ordinary source should lower");

    assert_eq!(lowered.target_description(), expected_target);
    assert_eq!(expected_target, resolve_target(Target::Host));
}

// Target declarations enter phase-owned, kind-local inventories. They remain
// metadata: no carrier, constructor, or operation may impersonate a Lace
// function root merely because its environment component was admitted.
//
#[test]
fn admitted_target_metadata_is_phase_owned_and_never_an_executable_root() {
    let checked = check(
        "import C\nimport POSIX\nfunc main() -> Int32 { return 0 }\n",
        TargetModules::CAndPOSIX,
    );
    let lowered = lower_checked_program(&checked)
        .expect("unused authenticated metadata should lower without executable work");

    let carriers = lowered.target_carrier_declarations();
    assert_eq!(carriers.len(), 4);
    for (declaration, (expected_carrier, expected_role)) in carriers.iter().zip([
        (GenericLIRTargetCarrier::CInt, EnvironmentModuleRole::C),
        (GenericLIRTargetCarrier::CSize, EnvironmentModuleRole::C),
        (
            GenericLIRTargetCarrier::CRawPointer,
            EnvironmentModuleRole::C,
        ),
        (
            GenericLIRTargetCarrier::POSIXSSize,
            EnvironmentModuleRole::POSIX,
        ),
    ]) {
        assert_eq!(declaration.carrier(), expected_carrier);
        assert_eq!(declaration.environment_module_role(), expected_role);
        assert_target_carrier_type(&lowered, declaration.declared_type(), expected_carrier);
    }
    assert_eq!(
        carriers
            .iter()
            .map(|declaration| declaration.id())
            .collect::<HashSet<_>>()
            .len(),
        carriers.len(),
    );

    let [pointer_constructor] = lowered.target_pointer_constructor_declarations() else {
        panic!("the authenticated C component should contribute exactly C.Ptr");
    };
    assert_eq!(
        pointer_constructor.kind(),
        GenericLIRTargetPointerConstructorKind::CPtr,
    );
    assert_eq!(
        pointer_constructor.environment_module_role(),
        EnvironmentModuleRole::C,
    );
    assert_builtin_type(
        &lowered,
        pointer_constructor.parameter_type(),
        GenericLIRBuiltinType::Type,
    );

    let [operation] = lowered.target_operation_declarations() else {
        panic!("the authenticated C component should contribute exactly C.equal");
    };
    assert_eq!(operation.kind(), GenericLIRTargetOperationKind::CEqual);
    assert_eq!(
        operation.environment_module_role(),
        EnvironmentModuleRole::C,
    );
    assert_eq!(operation.effects(), LIRCallableEffects::SAFE);
    let [left, right] = operation.parameters() else {
        panic!("C.equal should retain its two ordered logical parameters");
    };
    assert_eq!(left.external_label(), Some("left"));
    assert_eq!(right.external_label(), Some("right"));
    assert_target_carrier_type(&lowered, left.type_(), GenericLIRTargetCarrier::CInt);
    assert_target_carrier_type(&lowered, right.type_(), GenericLIRTargetCarrier::CInt);
    assert_builtin_type(
        &lowered,
        operation.result_type(),
        GenericLIRBuiltinType::Bool,
    );

    let repeated = lower_checked_program(&checked).expect("independent lowering should succeed");
    assert_ne!(
        carriers[0].id(),
        repeated.target_carrier_declarations()[0].id()
    );
    assert!(lowered
        .target_carrier_declaration(carriers[0].id())
        .is_some());
    assert!(repeated
        .target_carrier_declaration(carriers[0].id())
        .is_none());
    assert_ne!(
        pointer_constructor.id(),
        repeated.target_pointer_constructor_declarations()[0].id(),
    );
    assert!(lowered
        .target_pointer_constructor_declaration(pointer_constructor.id())
        .is_some());
    assert!(repeated
        .target_pointer_constructor_declaration(pointer_constructor.id())
        .is_none());
    assert_ne!(
        operation.id(),
        repeated.target_operation_declarations()[0].id()
    );
    assert!(lowered
        .target_operation_declaration(operation.id())
        .is_some());
    assert!(repeated
        .target_operation_declaration(operation.id())
        .is_none());

    let plan = plan_monomorphic_specializations(&lowered)
        .expect("inactive target metadata must not affect reachability planning");
    assert_eq!(plan.roots().len(), 1);
    let monomorphic = monomorphize_lir(&lowered)
        .expect("inactive target metadata must not require a runtime representation");
    assert_eq!(monomorphic.functions().len(), 1);
    assert_eq!(monomorphic.functions()[0].display_name(), "main");
}

#[test]
fn target_metadata_and_recursive_pointer_terms_dump_in_stable_logical_order() {
    let source = "import C\n\
                  import POSIX\n\
                  func token<T: Type>() -> Int32 { return 0 }\n\
                  func nested() -> Int32 { return token<C.Ptr<C.Ptr<C.Int>>>() }\n";
    let first = lower_checked_program(&check(source, TargetModules::CAndPOSIX))
        .expect("the dump fixture should lower to generic LIR");
    let first_dump = dump_lir_program(&first);

    let ordered_fragments = [
        "target carriers",
        "C.Int",
        "C.Size",
        "C.RawPtr",
        "POSIX.SSize",
        "target pointer constructors",
        "C.Ptr<T: Type>",
        "target operations",
        "C.equal(left: C.Int, right: C.Int) -> Bool",
        "module",
    ];
    let mut previous_end = 0;
    for fragment in ordered_fragments {
        let relative_start = first_dump[previous_end..]
            .find(fragment)
            .unwrap_or_else(|| {
                panic!("generic-LIR dump should contain `{fragment}`:\n{first_dump}")
            });
        previous_end += relative_start + fragment.len();
    }
    assert!(first_dump.contains("C.Ptr<C.Ptr<C.Int>>"));

    let second = lower_checked_program(&check(source, TargetModules::CAndPOSIX))
        .expect("an independent dump fixture should lower to generic LIR");
    assert_eq!(
        first_dump,
        dump_lir_program(&second),
        "target dumps must not reveal program-owner or semantic-arena identity",
    );
}

// Contextual target literals already carry their authenticated logical type in
// HIR. Generic lowering preserves both the mathematical value and that exact
// type on the SSA definition; it does not convert through `Int` or `Int32`.
// `C.RawPtr` has no literal form, but its runtime type follows the same
// structural carrier path in an ordinary parameter and result.
//
#[test]
fn target_carrier_runtime_types_and_integer_values_lower_structurally() {
    let checked = check(
        "import C\n\
         import POSIX\n\
         func c_int() -> C.Int { return 2_147_483_647 }\n\
         func c_size() -> C.Size { return 18_446_744_073_709_551_615 }\n\
         func posix_ssize() -> POSIX.SSize { return 9_223_372_036_854_775_807 }\n\
         func raw_identity(value: C.RawPtr) -> C.RawPtr { return value }\n",
        TargetModules::CAndPOSIX,
    );
    let lowered = lower_checked_program(&checked)
        .expect("generic LIR should preserve target values without choosing their layout");

    for (name, expected_carrier, expected_value) in [
        ("c_int", GenericLIRTargetCarrier::CInt, 2_147_483_647_i128),
        (
            "c_size",
            GenericLIRTargetCarrier::CSize,
            18_446_744_073_709_551_615_i128,
        ),
        (
            "posix_ssize",
            GenericLIRTargetCarrier::POSIXSSize,
            9_223_372_036_854_775_807_i128,
        ),
    ] {
        let function = function_named(&lowered, name);
        assert_target_carrier_type(&lowered, function.return_type(), expected_carrier);
        let [block] = function.blocks() else {
            panic!("`{name}` should lower to one entry block");
        };
        let [constant] = block.instructions() else {
            panic!("`{name}` should lower to one target integer constant");
        };
        assert!(matches!(
            constant.kind(),
            GenericLIRInstructionKind::IntegerConstant(value) if *value == expected_value
        ));
        assert_target_carrier_type(&lowered, constant.result_type(), expected_carrier);
    }

    let raw_identity = function_named(&lowered, "raw_identity");
    let [raw_parameter] = raw_identity.parameters() else {
        panic!("raw_identity should retain one runtime parameter");
    };
    assert_target_carrier_type(
        &lowered,
        raw_parameter.type_(),
        GenericLIRTargetCarrier::CRawPointer,
    );
    assert_target_carrier_type(
        &lowered,
        raw_identity.return_type(),
        GenericLIRTargetCarrier::CRawPointer,
    );
}

// A typed pointer is a recursive type term, not another spelling for the raw
// pointer carrier. Specialization must retain that recursive structure in its
// key and encode it deterministically into native linkage. Nested typed
// pointers make accidental one-level or string-based encodings visible.
//
#[test]
fn recursive_typed_pointers_are_distinct_and_mangle_deterministically() {
    let source = "import C\n\
                  func token<T: Type>() -> Int32 { return 0 }\n\
                  func raw() -> Int32 { return token<C.RawPtr>() }\n\
                  func typed() -> Int32 { return token<C.Ptr<C.Int>>() }\n\
                  func nested() -> Int32 { return token<C.Ptr<C.Ptr<C.Int>>>() }\n";
    let first = lower_checked_program(&check(source, TargetModules::C))
        .expect("recursive pointer arguments should be representable in generic LIR");

    let raw_argument = only_call_type_argument(&first, "raw");
    assert_target_carrier_term(&first, raw_argument, GenericLIRTargetCarrier::CRawPointer);
    let typed_argument = only_call_type_argument(&first, "typed");
    let typed_pointee = assert_target_pointer_term(&first, typed_argument);
    assert_target_carrier_type(&first, typed_pointee, GenericLIRTargetCarrier::CInt);
    let nested_argument = only_call_type_argument(&first, "nested");
    let nested_pointee = assert_target_pointer_term(&first, nested_argument);
    let nested_inner_pointee = assert_target_pointer_term(&first, nested_pointee.term());
    assert_target_carrier_type(&first, nested_inner_pointee, GenericLIRTargetCarrier::CInt);

    let first_linkages = specialized_token_linkages(&first);
    assert_eq!(first_linkages.len(), 3);
    assert_eq!(
        first_linkages.iter().collect::<HashSet<_>>().len(),
        first_linkages.len(),
        "raw, typed, and nested pointer keys must not collide",
    );

    let second = lower_checked_program(&check(source, TargetModules::C))
        .expect("independent recursive-pointer lowering should succeed");
    assert_eq!(
        first_linkages,
        specialized_token_linkages(&second),
        "mangling must not contain program-owner or semantic-arena identity",
    );
}

#[test]
fn unused_target_pointer_storage_is_metadata_not_a_runtime_root() {
    let checked = check(
        "import C\n\
         struct Box { let value: C.Ptr<C.Int> }\n\
         func main() -> Int32 { return 0 }\n",
        TargetModules::C,
    );
    let lowered = lower_checked_program(&checked)
        .expect("a dormant pointer-shaped field should be representable generically");

    assert_eq!(lowered.struct_definitions().len(), 1);
    let plan = plan_monomorphic_specializations(&lowered)
        .expect("an unused pointer-shaped struct should not enter runtime reachability");
    assert!(plan.struct_instances().is_empty());
    let monomorphic = monomorphize_lir(&lowered)
        .expect("an unused pointer-shaped struct needs no physical representation");
    assert!(monomorphic.struct_definitions().is_empty());
}

// later implementation moves target types across generic LIR but intentionally does not seal a
// physical monomorphic representation. These tests ensure that reachable
// runtime uses cross the new generic boundary and then receive a focused
// capability diagnostic instead of tripping a lowering panic or retaining the
// old generic-preflight message.
//
#[test]
fn reachable_scalar_runtime_use_stops_at_the_monomorphic_boundary() {
    let checked = check(
        "import C\nfunc consume(value: C.Int) -> Int32 { return 0 }\n",
        TargetModules::C,
    );
    let lowered = lower_checked_program(&checked)
        .expect("generic LIR should preserve a scalar target parameter");
    let error = monomorphize_lir(&lowered)
        .expect_err("monomorphic target-carrier representation belongs to later implementation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable scalar parameter should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "monomorphic LIR cannot represent target-carrier runtime values yet",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "specialized runtime type `C.Int` requires target-carrier lowering",
    );
}

#[test]
fn reachable_typed_pointer_runtime_use_stops_at_the_monomorphic_boundary() {
    let checked = check(
        "import C\nfunc consume(value: C.Ptr<C.Int>) -> Int32 { return 0 }\n",
        TargetModules::C,
    );
    let lowered = lower_checked_program(&checked)
        .expect("generic LIR should preserve a recursive pointer parameter");
    let error = monomorphize_lir(&lowered)
        .expect_err("reachable pointer transport remains the focused later implementation boundary");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable pointer parameter should produce one diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "monomorphic LIR cannot represent target-pointer runtime values yet",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "specialized runtime type `C.Ptr<C.Int>` requires target-pointer lowering",
    );
}

// A target operation is neither a Lace function nor a kernel intrinsic. Its
// call identity resolves the authenticated target inventory directly, while
// the ordinary call instruction retains its evaluated logical operands. Native
// specialization remains the deliberate boundary until later implementation can seal that
// external operation.
//
#[test]
fn a_reachable_target_operation_retains_its_distinct_call_and_planning_boundary() {
    let source = "import C\n\
         func main() -> Int32 {\n\
             let _ = C.equal(left: 0, right: 0)\n\
             return 0\n\
         }\n";
    let lowered = lower_checked_program(&check(source, TargetModules::C))
        .expect("generic LIR should retain an authenticated target-operation call");
    let [operation] = lowered.target_operation_declarations() else {
        panic!("the C environment should contribute exactly C.equal");
    };
    let main = function_named(&lowered, "main");
    let [left, right, call, _zero] = main.blocks()[0].instructions() else {
        panic!("main should evaluate two operands before the target-operation call");
    };
    let GenericLIRInstructionKind::Call {
        callable: GenericLIRCallableReference::TargetOperation(callable),
        arguments,
        authorization,
    } = call.kind()
    else {
        panic!("C.equal should retain the distinct target-operation identity");
    };

    assert_eq!(*callable, operation.id());
    assert_eq!(
        lowered
            .target_operation_declaration(*callable)
            .expect("the call identity should resolve in its owning target inventory"),
        operation,
    );
    assert_eq!(arguments, &[left.result(), right.result()]);
    assert_eq!(*authorization, LIRCallAuthorization::Unmarked);
    assert_builtin_type(&lowered, call.result_type(), GenericLIRBuiltinType::Bool);
    assert!(dump_lir_program(&lowered).contains("call target C.equal(%0, %1) : Bool"));

    let error = plan_monomorphic_specializations(&lowered)
        .expect_err("native specialization cannot seal target-operation calls until later implementation");
    let [diagnostic] = error.diagnostics() else {
        panic!("one reachable target operation should produce one focused diagnostic");
    };

    assert_eq!(
        diagnostic.message(),
        "native specialization cannot seal target-operation calls yet",
    );
    assert_eq!(
        diagnostic.primary().message(),
        "this reachable call to `C.equal` requires monomorphic target-operation lowering",
    );
    let call_source = "C.equal(left: 0, right: 0)";
    assert_eq!(
        diagnostic.primary().span().start().offset(),
        source
            .find(call_source)
            .expect("fixture should contain its call"),
    );
    assert_eq!(diagnostic.primary().span().len(), call_source.len());
    assert!(diagnostic
        .notes()
        .iter()
        .any(|note| note.message().contains("later implementation")));
}

fn assert_target_carrier_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRTargetCarrier,
) {
    assert_target_carrier_term(program, type_.term(), expected);
}

fn assert_target_carrier_term(
    program: &GenericLIRProgram,
    term: lace_ir::GenericLIRCompileTimeTermID,
    expected: GenericLIRTargetCarrier,
) {
    let term = program
        .term(term)
        .expect("a structural target-carrier term should belong to its program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(
            GenericLIRConcreteValue::TargetCarrierType(actual)
        ) if *actual == expected
    ));
}

fn assert_target_pointer_term(
    program: &GenericLIRProgram,
    term: lace_ir::GenericLIRCompileTimeTermID,
) -> GenericLIRType {
    let term = program
        .term(term)
        .expect("a structural target-pointer term should belong to its program");
    let GenericLIRCompileTimeTermKind::TargetPointerType {
        constructor,
        pointee,
    } = term.kind()
    else {
        panic!("expected a structural C.Ptr term, found {:?}", term.kind());
    };
    let declaration = program
        .target_pointer_constructor_declaration(*constructor)
        .expect("a pointer term's constructor should resolve in the same program");
    assert_eq!(
        declaration.kind(),
        GenericLIRTargetPointerConstructorKind::CPtr,
    );
    *pointee
}

fn assert_builtin_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRBuiltinType,
) {
    let term = program
        .term(type_.term())
        .expect("a built-in type term should belong to its program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
            if *actual == expected
    ));
}

fn only_call_type_argument(
    program: &GenericLIRProgram,
    caller_name: &str,
) -> lace_ir::GenericLIRCompileTimeTermID {
    let caller = function_named(program, caller_name);
    let [instruction] = caller.blocks()[0].instructions() else {
        panic!("`{caller_name}` should retain exactly one generic call");
    };
    let GenericLIRInstructionKind::Call { callable, .. } = instruction.kind() else {
        panic!("`{caller_name}` should lower its return expression as a call");
    };
    let lace_ir::GenericLIRCallableReference::Function(target) = callable else {
        panic!("`{caller_name}` should call the ordinary token function");
    };
    let environment = program
        .environment(target.environment())
        .expect("the token call's substitution environment should resolve");
    let lace_ir::GenericLIRSubstitutionEnvironmentKind::Frame { arguments, .. } =
        environment.kind()
    else {
        panic!("the token call should carry one explicit generic frame");
    };
    let [argument] = arguments.as_slice() else {
        panic!("the token call should carry exactly one type argument");
    };
    *argument
}

fn specialized_token_linkages(program: &GenericLIRProgram) -> Vec<String> {
    let monomorphic = monomorphize_lir(program)
        .expect("compile-time-only pointer arguments need no runtime pointer representation");
    let mut linkages = monomorphic
        .functions()
        .iter()
        .filter(|function| function.display_name() == "token")
        .map(|function| function.linkage_name().to_owned())
        .collect::<Vec<_>>();
    linkages.sort();
    linkages
}

fn function_named<'program>(
    program: &'program GenericLIRProgram,
    expected_name: &str,
) -> &'program GenericLIRFunction {
    program
        .functions()
        .iter()
        .find(|function| {
            program
                .declaration(function.declaration())
                .and_then(|declaration| program.binding(declaration.binding()))
                .and_then(|binding| binding.name().text())
                == Some(expected_name)
        })
        .unwrap_or_else(|| panic!("expected a generic-LIR function named `{expected_name}`"))
}

#[derive(Clone, Copy)]
enum TargetModules {
    None,
    C,
    CAndPOSIX,
}

fn check(source: &str, target_modules: TargetModules) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let c = matches!(target_modules, TargetModules::C | TargetModules::CAndPOSIX).then(|| {
        parse_plain_module(&mut sources, "compiler-c-source.lace", C_SOURCE)
            .expect("the complete C target component should parse")
    });
    let posix = matches!(target_modules, TargetModules::CAndPOSIX).then(|| {
        parse_plain_module(&mut sources, "compiler-posix-source.lace", POSIX_SOURCE)
            .expect("the complete POSIX target component should parse")
    });
    let primary = parse_plain_module(&mut sources, "primary.lace", source)
        .expect("the target-lowering fixture should parse");
    let c_chunks = c
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(11, module.module())]);
    let posix_chunks = posix
        .as_ref()
        .map(|module| [ModuleSyntaxInput::new(17, module.module())]);
    let primary_chunks = [ModuleSyntaxInput::new(0, primary.module())];
    let mut environment_modules = Vec::new();
    if let Some(chunks) = c_chunks.as_ref() {
        environment_modules.push(EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", chunks),
        ));
    }
    if let Some(chunks) = posix_chunks.as_ref() {
        environment_modules.push(EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", chunks),
        ));
    }
    let known_modules = [
        KnownEnvironmentModule::new(EnvironmentModuleRole::C, "C"),
        KnownEnvironmentModule::new(EnvironmentModuleRole::POSIX, "POSIX"),
    ];
    let available_modules = match target_modules {
        TargetModules::None => Vec::new(),
        TargetModules::C => vec![EnvironmentModuleRole::C],
        TargetModules::CAndPOSIX => {
            vec![EnvironmentModuleRole::C, EnvironmentModuleRole::POSIX]
        }
    };

    check_semantic_program(
        KernelSyntaxInput::new(kernel.module()),
        SemanticProgramInput::new(
            None,
            &environment_modules,
            LogicalModuleSyntaxInput::new("application", &primary_chunks),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the target-lowering source should pass semantic checking")
}
