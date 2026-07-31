//! Generic-LIR contracts for checked foreign declaration metadata.
//!
//! Semantic checking has already authenticated a foreign declaration's Lace
//! callable identity, target linkage, and two ABI-normalized views. Generic
//! lowering must copy that evidence into its own owner without re-resolving any
//! type, target, convention, or symbol spelling. The resulting declarations
//! form a complete deterministic inventory, but remain inert until a later
//! increment lowers an actual call. These tests therefore keep declaration
//! preservation separate from the executable-call staging contracts in
//! `foreign_function_lowering_boundary_contract.rs`.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use kernel_environment::parse_standard_kernel;
use lace_frontend_test_support::{parse_plain_module, ParsedPlainModule};
use lace_ir::{
    dump_lir_program, lower_checked_program, GenericLIRBindingOrigin, GenericLIRBuiltinType,
    GenericLIRCompileTimeTermKind, GenericLIRConcreteValue, GenericLIRDeclarationKind,
    GenericLIRForeignABIResult, GenericLIRForeignABIValueType,
    GenericLIRForeignFunctionDeclaration, GenericLIRProgram, GenericLIRTargetCarrier,
    GenericLIRTargetPointerConstructorKind, GenericLIRType, LIRCallableEffects,
};
use lace_sema::{
    check_semantic_program, CheckedProgram, EnvironmentModuleRole, EnvironmentModuleSourcePartRole,
    EnvironmentModuleSyntaxInput, KernelSyntaxInput, KnownEnvironmentModule,
    LogicalModuleSyntaxInput, ModuleSyntaxInput, ParsedScrapSyntaxInput, SemanticProgramInput,
};
use lace_source::SourceManager;
use lace_target::{resolve_target, ForeignCallingConvention, Target};

const C_TARGET_SOURCE: &str = "target(c_int) type Int;\n\
                               target(c_size) type Size;\n\
                               target(c_raw_pointer) type RawPtr;\n\
                               target(c_pointer) type Ptr<T>;\n\
                               target(c_equal) func equal(left lhs: Int, right rhs: Int) -> Bool;\n";
const POSIX_TARGET_SOURCE: &str = "target(posix_ssize) type SSize;\n";

// Foreign declarations are an artifact inventory rather than a reachability
// result. The checked module inventory supplies the outer order, and each HIR
// module supplies its own kind-local declaration order. Deliberately unordered
// code-block indexes ensure that neither source coordinates nor the semantic
// store's arena position become a competing ordering rule.
//
#[test]
fn foreign_inventory_follows_checked_modules_then_hir_declaration_order() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let checked = check_program(
        &[
            SourceChunk::new(
                71,
                "import C\nforeign(\"C\", symbol: \"primary_first_symbol\") unsafe func primary_first();\n",
            ),
            SourceChunk::new(
                3,
                "foreign(\"C\", symbol: \"primary_second_symbol\") unsafe func primary_second();\n",
            ),
        ],
        TargetModules::C,
        &[
            SourceChunk::new(
                89,
                "foreign(\"C\", symbol: \"environment_first_symbol\") unsafe func environment_first();\n",
            ),
            SourceChunk::new(
                5,
                "foreign(\"C\", symbol: \"environment_second_symbol\") unsafe func environment_second();\n",
            ),
        ],
    );
    let lowered = lower_checked_program(&checked)
        .expect("unused foreign declarations should cross generic lowering as metadata");
    let declarations = lowered.foreign_function_declarations();

    assert_eq!(declarations.len(), 4);
    let expected = [
        ("environment_first", 89, Some(EnvironmentModuleRole::C)),
        ("environment_second", 5, Some(EnvironmentModuleRole::C)),
        ("primary_first", 71, None),
        ("primary_second", 3, None),
    ];
    for (foreign, (expected_name, expected_code_block, expected_environment)) in
        declarations.iter().zip(expected)
    {
        assert_eq!(foreign.code_block_index(), expected_code_block);
        assert_foreign_declaration_identity(&lowered, foreign, expected_name, expected_environment);
        assert_eq!(
            lowered.foreign_function_declaration(foreign.id()),
            Some(foreign),
        );
    }
}

// The logical signature and its two ABI views answer different questions.
// Logical parameters retain labels, internal names, and Unit positions. The
// lowering view maps materialized ABI slots back to logical ordinals. The
// compatibility view deliberately drops those ordinals. This broad signature
// exercises every initial scalar and pointer-shaped carrier so a lowerer cannot
// accidentally reconstruct either ABI view from a smaller type-name table.
//
#[test]
fn foreign_metadata_copies_exact_callable_linkage_abi_and_source_evidence() {
    if !host_supports_c_and_posix_foreign_calls() {
        return;
    }
    let source = "import C\n\
                  import POSIX\n\
                  alias CInt = C.Int\n\
                  alias CSize = C.Size\n\
                  foreign(\"\\u{43}\", symbol: \"exchange_\\u{e9}\") unsafe func exchange(\
                      first leading: Unit,\
                      in descriptor: CInt,\
                      middle separator: Unit,\
                      count: CSize,\
                      raw: C.RawPtr,\
                      typed: C.Ptr<C.Int>,\
                      nested: C.Ptr<C.Ptr<C.Size>>,\
                      status: POSIX.SSize\
                  ) -> C.Int;\n";
    let checked = check_program(
        &[SourceChunk::new(37, source)],
        TargetModules::CAndPOSIX,
        &[],
    );
    let [hir] = checked.primary_hir_module().foreign_functions() else {
        panic!("the fixture should publish one checked HIR foreign declaration");
    };
    let checked_foreign = checked
        .foreign_function(hir.foreign_function())
        .expect("the checked HIR identity should resolve");
    let lowered = lower_checked_program(&checked)
        .expect("all checked foreign declaration evidence should be representable generically");
    let [foreign] = lowered.foreign_function_declarations() else {
        panic!("the generic program should retain one foreign declaration");
    };

    assert_foreign_declaration_identity(&lowered, foreign, "exchange", None);
    assert_eq!(
        foreign.code_block_index(),
        checked_foreign.code_block_index()
    );
    assert_eq!(foreign.declaration_span(), hir.declaration_span());
    assert_eq!(foreign.name_span(), hir.name_span());
    assert_eq!(foreign.signature_span(), hir.signature_span());
    assert_eq!(foreign.terminator_span(), hir.terminator_span());
    let signature = foreign.signature();
    assert_eq!(signature.effects(), LIRCallableEffects::UNSAFE);
    assert_target_carrier_type(
        &lowered,
        signature.result_type(),
        GenericLIRTargetCarrier::CInt,
    );

    let logical = signature.parameters();
    assert_eq!(logical.len(), 8);
    assert_eq!(
        logical
            .iter()
            .map(|parameter| parameter.external_label())
            .collect::<Vec<_>>(),
        [
            Some("first"),
            Some("in"),
            Some("middle"),
            None,
            None,
            None,
            None,
            None,
        ],
    );

    let source_parameters = foreign.parameters();
    assert_eq!(source_parameters.len(), logical.len());
    assert_eq!(
        source_parameters
            .iter()
            .map(|parameter| parameter.logical_ordinal())
            .collect::<Vec<_>>(),
        (0..8).collect::<Vec<_>>(),
    );
    assert_eq!(
        source_parameters
            .iter()
            .map(|parameter| parameter.internal_name())
            .collect::<Vec<_>>(),
        [
            "leading",
            "descriptor",
            "separator",
            "count",
            "raw",
            "typed",
            "nested",
            "status",
        ],
    );
    for ((source_parameter, logical_parameter), checked_parameter) in source_parameters
        .iter()
        .zip(logical)
        .zip(checked_foreign.parameters())
    {
        assert_eq!(
            source_parameter.external_label(),
            logical_parameter.external_label(),
        );
        assert_eq!(source_parameter.type_(), logical_parameter.type_());
        assert_eq!(source_parameter.span(), checked_parameter.span());
        assert_eq!(
            source_parameter.external_label_span(),
            checked_parameter.external_label_span(),
        );
        assert_eq!(
            source_parameter.internal_name_span(),
            checked_parameter.internal_name_span(),
        );
        assert_eq!(source_parameter.type_span(), checked_parameter.type_span());
    }
    let value_type = |ordinal: usize| {
        logical[ordinal]
            .type_()
            .value_type()
            .expect("the legacy foreign fixture contains only ordinary values")
    };
    assert_builtin_type(&lowered, value_type(0), GenericLIRBuiltinType::Unit);
    assert_target_carrier_type(&lowered, value_type(1), GenericLIRTargetCarrier::CInt);
    assert_builtin_type(&lowered, value_type(2), GenericLIRBuiltinType::Unit);
    assert_target_carrier_type(&lowered, value_type(3), GenericLIRTargetCarrier::CSize);
    assert_target_carrier_type(
        &lowered,
        value_type(4),
        GenericLIRTargetCarrier::CRawPointer,
    );
    let typed_pointee = assert_target_pointer_type(&lowered, value_type(5));
    assert_target_carrier_type(&lowered, typed_pointee, GenericLIRTargetCarrier::CInt);
    let nested_pointee = assert_target_pointer_type(&lowered, value_type(6));
    let nested_inner_pointee = assert_target_pointer_type(&lowered, nested_pointee);
    assert_target_carrier_type(
        &lowered,
        nested_inner_pointee,
        GenericLIRTargetCarrier::CSize,
    );
    assert_target_carrier_type(&lowered, value_type(7), GenericLIRTargetCarrier::POSIXSSize);

    let linkage = foreign.linkage();
    let symbol_contract = linkage.symbol_contract();
    assert_eq!(
        symbol_contract.target_description(),
        checked.target_description(),
    );
    assert_eq!(
        symbol_contract.target_description(),
        lowered.target_description(),
    );
    assert_eq!(
        symbol_contract.calling_convention(),
        ForeignCallingConvention::C,
    );
    assert_eq!(symbol_contract.symbol().as_bytes(), b"exchange_\xc3\xa9");
    assert_eq!(
        linkage.clause_span(),
        checked_foreign.linkage().clause_span()
    );
    assert_eq!(
        linkage.calling_convention_span(),
        checked_foreign.linkage().calling_convention_span(),
    );
    assert_eq!(
        linkage.symbol_span(),
        checked_foreign.linkage().symbol_span()
    );

    let target = checked.target_description();
    let c_abi = target
        .c_abi()
        .expect("the guarded host should expose C ABI facts");
    let posix_abi = target
        .posix_abi()
        .expect("the guarded host should expose POSIX ABI facts");
    let lowering = foreign.abi_lowering_signature();
    let slots = lowering.parameters();
    assert_eq!(
        slots
            .iter()
            .map(|slot| slot.logical_parameter_ordinal())
            .collect::<Vec<_>>(),
        [1, 3, 4, 5, 6, 7],
    );
    assert_eq!(
        slots[0].abi_type(),
        GenericLIRForeignABIValueType::Integer(c_abi.int()),
    );
    assert_eq!(
        slots[1].abi_type(),
        GenericLIRForeignABIValueType::Integer(c_abi.size()),
    );
    for slot in &slots[2..5] {
        assert_eq!(
            slot.abi_type(),
            GenericLIRForeignABIValueType::Pointer(c_abi.pointer()),
        );
    }
    assert_eq!(
        slots[5].abi_type(),
        GenericLIRForeignABIValueType::Integer(posix_abi.ssize()),
    );
    assert_eq!(
        lowering.result(),
        GenericLIRForeignABIResult::Direct(GenericLIRForeignABIValueType::Integer(c_abi.int())),
    );

    let compatibility = foreign.abi_compatibility_signature();
    assert_eq!(
        compatibility.parameter_types(),
        slots.iter().map(|slot| slot.abi_type()).collect::<Vec<_>>(),
    );
    assert_eq!(compatibility.result(), lowering.result());
}

// Exact external bytes identify one native entity, but do not collapse the
// Lace declarations that name it. Logical labels, names, aliases, pointer
// identities, and erased Unit positions remain declaration-local; only target,
// convention, and the ordinal-free ABI shape participate in compatibility.
//
#[test]
fn compatible_same_symbol_declarations_keep_distinct_lace_identities() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = "import C\n\
                  alias Address = C.RawPtr\n\
                  foreign(\"C\", symbol: \"shared_é\") unsafe func first(\
                      before ignored_before: Unit,\
                      in address: Address,\
                      after ignored_after: Unit\
                  );\n\
                  foreign(\"\\u{43}\", symbol: \"shared_\\u{e9}\") unsafe func second(\
                      pointer typed: C.Ptr<C.Int>\
                  ) -> Unit;\n";
    let lowered = lower_checked_program(&check_program(
        &[SourceChunk::new(0, source)],
        TargetModules::C,
        &[],
    ))
    .expect("compatible symbol contracts should preserve both declarations");
    let [first, second] = lowered.foreign_function_declarations() else {
        panic!("the generic program should retain both compatible declarations");
    };

    assert_foreign_declaration_identity(&lowered, first, "first", None);
    assert_foreign_declaration_identity(&lowered, second, "second", None);
    assert_ne!(first.id(), second.id());
    assert_ne!(first.declaration(), second.declaration());
    assert_ne!(
        lowered
            .declaration(first.declaration())
            .expect("the first declaration should resolve")
            .binding(),
        lowered
            .declaration(second.declaration())
            .expect("the second declaration should resolve")
            .binding(),
    );
    assert_eq!(
        first.linkage().symbol_contract().symbol().as_bytes(),
        b"shared_\xc3\xa9",
    );
    assert_eq!(
        first.linkage().symbol_contract(),
        second.linkage().symbol_contract(),
        "compatible declarations should retain one equal checked symbol contract",
    );
    assert_ne!(first.signature(), second.signature());
}

#[test]
fn foreign_declaration_ids_are_rejected_by_an_independent_generic_program() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let first = lower_checked_program(&check_program(
        &[SourceChunk::new(
            0,
            "foreign(\"C\", symbol: \"first_symbol\") unsafe func first();\n",
        )],
        TargetModules::None,
        &[],
    ))
    .expect("the first declaration should lower");
    let second = lower_checked_program(&check_program(
        &[SourceChunk::new(
            0,
            "foreign(\"C\", symbol: \"second_symbol\") unsafe func second();\n",
        )],
        TargetModules::None,
        &[],
    ))
    .expect("the second declaration should lower");
    let [first_foreign] = first.foreign_function_declarations() else {
        panic!("the first program should retain one declaration");
    };

    assert!(first
        .foreign_function_declaration(first_foreign.id())
        .is_some());
    assert!(second
        .foreign_function_declaration(first_foreign.id())
        .is_none());
    assert!(second.declaration(first_foreign.declaration()).is_none());
}

// Dumps are an observation surface rather than serialized IR, but they must
// expose this otherwise-inert inventory to compiler developers. The display is
// source-facing, byte-lossless, safe on one line, and independent of process-
// global owner identities.
//
#[test]
fn foreign_metadata_dumps_in_inventory_order_with_reader_safe_symbols() {
    if !host_supports_c_foreign_calls() {
        return;
    }
    let source = r#"foreign("C", symbol: "line\nquote\"backtick`separator\u{2028}é") unsafe func first();
foreign("C", symbol: "second_symbol") unsafe func second(in ignored: Unit);
func main() -> Int32 { return 0 }
"#;
    let first = lower_checked_program(&check_program(
        &[SourceChunk::new(0, source)],
        TargetModules::None,
        &[],
    ))
    .expect("foreign declarations should dump without being called");
    let dump = dump_lir_program(&first);

    assert_ordered_fragments(
        &dump,
        &[
            "foreign declarations",
            "primary",
            "first",
            r#"line\nquote\"backtick\u{60}separator\u{2028}é"#,
            "ABI lowering",
            "ABI compatibility",
            "primary",
            "second",
            "ABI lowering",
            "ABI compatibility",
            "module",
        ],
    );
    assert!(
        !dump.contains("line\nquote"),
        "a decoded line feed must not split one metadata record",
    );
    assert!(!dump.contains('\u{2028}'));

    let second = lower_checked_program(&check_program(
        &[SourceChunk::new(0, source)],
        TargetModules::None,
        &[],
    ))
    .expect("an independent dump fixture should lower");
    assert_eq!(
        dump,
        dump_lir_program(&second),
        "foreign dumps must not reveal semantic or generic program owners",
    );
}

#[test]
fn pure_lace_has_no_foreign_inventory_or_dump_section() {
    let lowered = lower_checked_program(&check_program(
        &[SourceChunk::new(0, "func main() -> Int32 { return 0 }\n")],
        TargetModules::None,
        &[],
    ))
    .expect("pure Lace should lower normally");

    assert!(lowered.foreign_function_declarations().is_empty());
    assert!(!dump_lir_program(&lowered).contains("foreign declarations"));
}

fn assert_foreign_declaration_identity(
    program: &GenericLIRProgram,
    foreign: &GenericLIRForeignFunctionDeclaration,
    expected_name: &str,
    expected_environment: Option<EnvironmentModuleRole>,
) {
    let declaration = program
        .declaration(foreign.declaration())
        .expect("a foreign record's declaration should belong to the same program");
    assert_eq!(
        declaration.kind(),
        GenericLIRDeclarationKind::ForeignFunction(foreign.id()),
    );
    let binding = program
        .binding(declaration.binding())
        .expect("a foreign declaration should retain its ordinary Lace binding");
    assert_eq!(binding.name().text(), Some(expected_name));
    assert_eq!(binding.name().written_span(), Some(foreign.name_span()));
    match (binding.origin(), expected_environment) {
        (
            GenericLIRBindingOrigin::Environment {
                role,
                source_part_role,
                declaration_span,
            },
            Some(expected_role),
        ) => {
            assert_eq!(role, expected_role);
            assert_eq!(
                source_part_role,
                EnvironmentModuleSourcePartRole::PublicInterface,
            );
            assert_eq!(declaration_span, foreign.declaration_span());
        }
        (GenericLIRBindingOrigin::PrimarySource { declaration_span }, None) => {
            assert_eq!(declaration_span, foreign.declaration_span())
        }
        (actual, expected) => panic!(
            "foreign binding origin {actual:?} does not match expected environment {expected:?}",
        ),
    }
}

fn assert_target_carrier_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
    expected: GenericLIRTargetCarrier,
) {
    let term = program
        .term(type_.term())
        .expect("a target-carrier type should resolve in its generic program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(
            GenericLIRConcreteValue::TargetCarrierType(actual)
        ) if *actual == expected
    ));
}

fn assert_target_pointer_type(
    program: &GenericLIRProgram,
    type_: GenericLIRType,
) -> GenericLIRType {
    let term = program
        .term(type_.term())
        .expect("a target-pointer type should resolve in its generic program");
    let GenericLIRCompileTimeTermKind::TargetPointerType {
        constructor,
        pointee,
    } = term.kind()
    else {
        panic!("expected a structural C.Ptr type, found {:?}", term.kind());
    };
    let declaration = program
        .target_pointer_constructor_declaration(*constructor)
        .expect("a pointer type's constructor should resolve in the same program");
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
        .expect("a built-in type should resolve in its generic program");
    assert!(matches!(
        term.kind(),
        GenericLIRCompileTimeTermKind::Concrete(GenericLIRConcreteValue::BuiltinType(actual))
            if *actual == expected
    ));
}

fn assert_ordered_fragments(text: &str, fragments: &[&str]) {
    let mut previous_end = 0;
    for fragment in fragments {
        let relative_start = text[previous_end..]
            .find(fragment)
            .unwrap_or_else(|| panic!("expected `{fragment}` after byte {previous_end}:\n{text}"));
        previous_end += relative_start + fragment.len();
    }
}

fn host_supports_c_foreign_calls() -> bool {
    let target = resolve_target(Target::Host);
    target.c_abi().is_some()
        && target
            .supported_foreign_calling_conventions()
            .contains(&ForeignCallingConvention::C)
}

fn host_supports_c_and_posix_foreign_calls() -> bool {
    host_supports_c_foreign_calls() && resolve_target(Target::Host).posix_abi().is_some()
}

#[derive(Clone, Copy)]
enum TargetModules {
    None,
    C,
    CAndPOSIX,
}

#[derive(Clone, Copy)]
struct SourceChunk<'text> {
    code_block_index: usize,
    text: &'text str,
}

impl<'text> SourceChunk<'text> {
    const fn new(code_block_index: usize, text: &'text str) -> Self {
        Self {
            code_block_index,
            text,
        }
    }
}

fn check_program(
    primary_chunks: &[SourceChunk<'_>],
    target_modules: TargetModules,
    c_foreign_chunks: &[SourceChunk<'_>],
) -> CheckedProgram {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);

    let mut c_chunks = Vec::new();
    if matches!(target_modules, TargetModules::C | TargetModules::CAndPOSIX) {
        c_chunks.push(SourceChunk::new(101, C_TARGET_SOURCE));
        c_chunks.extend_from_slice(c_foreign_chunks);
    } else {
        assert!(
            c_foreign_chunks.is_empty(),
            "C environment declarations require an activated C component",
        );
    }
    let posix_chunks = if matches!(target_modules, TargetModules::CAndPOSIX) {
        vec![SourceChunk::new(202, POSIX_TARGET_SOURCE)]
    } else {
        Vec::new()
    };

    let parsed_c = parse_chunks(&mut sources, "foreign-generic-c", &c_chunks);
    let parsed_posix = parse_chunks(&mut sources, "foreign-generic-posix", &posix_chunks);
    let parsed_primary = parse_chunks(&mut sources, "foreign-generic-primary", primary_chunks);
    let c_inputs = module_inputs(&parsed_c, &c_chunks);
    let posix_inputs = module_inputs(&parsed_posix, &posix_chunks);
    let primary_inputs = module_inputs(&parsed_primary, primary_chunks);

    let mut environment_modules = Vec::new();
    if !c_inputs.is_empty() {
        environment_modules.push(EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::C,
            LogicalModuleSyntaxInput::new("C", &c_inputs),
        ));
    }
    if !posix_inputs.is_empty() {
        environment_modules.push(EnvironmentModuleSyntaxInput::new(
            EnvironmentModuleRole::POSIX,
            LogicalModuleSyntaxInput::new("POSIX", &posix_inputs),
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
            LogicalModuleSyntaxInput::new("application", &primary_inputs),
            ParsedScrapSyntaxInput::empty(),
        )
        .with_known_environment_modules(&known_modules)
        .with_available_environment_modules(&available_modules),
    )
    .expect("the foreign generic-LIR contract fixture should pass semantic checking")
}

fn parse_chunks<'text>(
    sources: &mut SourceManager,
    name_prefix: &str,
    chunks: &[SourceChunk<'text>],
) -> Vec<ParsedPlainModule> {
    chunks
        .iter()
        .enumerate()
        .map(|(ordinal, chunk)| {
            parse_plain_module(sources, format!("{name_prefix}-{ordinal}.lace"), chunk.text)
                .expect("the foreign generic-LIR source chunk should parse")
        })
        .collect()
}

fn module_inputs<'syntax>(
    parsed: &'syntax [ParsedPlainModule],
    chunks: &[SourceChunk<'_>],
) -> Vec<ModuleSyntaxInput<'syntax>> {
    parsed
        .iter()
        .zip(chunks)
        .map(|(module, chunk)| ModuleSyntaxInput::new(chunk.code_block_index, module.module()))
        .collect()
}
