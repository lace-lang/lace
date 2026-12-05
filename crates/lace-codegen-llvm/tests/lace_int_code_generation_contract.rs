//! End-to-end native contracts for target-resolved Lace `Int`.
//!
//! Lace `Int` is one logical language type whose physical width comes from the
//! selected target's ordinary Lace data layout. It is neither an alias for
//! `Int32` nor a foreign-ABI carrier. These tests carry that distinction through
//! contextual generic-value materialization, ordinary SSA traffic, aggregate
//! storage, the standard `Int32`-to-`Int` conversion, exact signed comparison,
//! verified LLVM IR, and object emission.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;

use lace_codegen_llvm::{generate_target_artifact_with_llvm, TargetArtifact, TargetArtifactFormat};
use lace_ir::{
    lower_checked_program, monomorphize_lir, MonomorphicLIRCallable, MonomorphicLIRFunction,
    MonomorphicLIRInstructionKind, MonomorphicLIRKernelIntrinsic, MonomorphicLIRProgram,
    MonomorphicLIRType,
};
use lace_literate::TokenRange;
use lace_sema::{
    check_modules_with_prelude_and_scraps, KernelSyntaxInput, ModuleSyntaxInput,
    PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE, EMBEDDED_PRELUDE_SOURCE_NAME,
};
use lace_source::{BytePosition, SourceID, SourceManager};
use lace_syntax::ModuleSyntax;

const SOURCE: &str = "struct IntBox { var value: Int }\n\
                      func materialize<N: Int>() -> Int { return N }\n\
                      func negative() -> Int { return materialize<-37>() }\n\
                      func zero() -> Int { return materialize<0>() }\n\
                      func positive() -> Int { return materialize<42>() }\n\
                      func relay(value: Int) -> Int {\n\
                          let local = value\n\
                          return local\n\
                      }\n\
                      func replace_local(old: Int, replacement: Int) -> Int {\n\
                          var local = old\n\
                          local = replacement\n\
                          return local\n\
                      }\n\
                      func make_box(value: Int) -> IntBox {\n\
                          return IntBox(value: value)\n\
                      }\n\
                      func read_box(box: IntBox) -> Int { return box.value }\n\
                      func replace_box(box: IntBox, replacement: Int) -> IntBox {\n\
                          var copy = box\n\
                          copy.value = replacement\n\
                          return copy\n\
                      }\n\
                      func widen(value: Int32) -> Int { return value }\n\
                      func widen_negative() -> Int { return widen(-7) }\n\
                      func less_than(left: Int, right: Int) -> Bool {\n\
                          return left < right\n\
                      }\n\
                      func add(left: Int, right: Int) -> Int {\n\
                          return left + right\n\
                      }\n\
                      func subtract(left: Int, right: Int) -> Int {\n\
                          return left - right\n\
                      }\n\
                      func multiply(left: Int, right: Int) -> Int {\n\
                          return left * right\n\
                      }\n\
                      func shift<N: Int>(value: Int) -> Int {\n\
                          return value + N\n\
                      }\n\
                      func shift_by_three(value: Int) -> Int {\n\
                          return shift<3>(value)\n\
                      }\n";

#[test]
fn target_resolved_int_values_cross_the_complete_native_pipeline() {
    let program = monomorphic_program(SOURCE);
    let int_layout = program
        .target_description()
        .lace_data_layout()
        .expect("the audited host publishes ordinary Lace data layout")
        .int();
    assert_eq!(int_layout.bit_width(), 64);
    assert_eq!(int_layout.alignment_in_bytes(), 8);

    // Each concrete generic value remains typed as Int through specialization.
    // Sorting by the mathematical value avoids coupling the proof to work-list
    // order or linkage encoding.
    //
    let mut materializations = functions_named(&program, "materialize")
        .into_iter()
        .map(|function| {
            assert_eq!(function.return_type(), MonomorphicLIRType::Int);
            let [block] = function.blocks() else {
                panic!("each materialization has one straight-line block")
            };
            let [instruction] = block.instructions() else {
                panic!("each materialization contains one concrete integer")
            };
            let MonomorphicLIRInstructionKind::IntegerConstant(value) = instruction.kind() else {
                panic!("a concrete generic Int lowers to an integer constant")
            };
            assert_eq!(instruction.result_type(), MonomorphicLIRType::Int);
            (*value, function)
        })
        .collect::<Vec<_>>();
    materializations.sort_by_key(|(value, _)| *value);
    assert_eq!(
        materializations
            .iter()
            .map(|(value, _)| *value)
            .collect::<Vec<_>>(),
        [-37, 0, 42],
    );

    let relay = only_function_named(&program, "relay");
    assert_eq!(relay.parameters()[0].type_(), MonomorphicLIRType::Int);
    assert_eq!(relay.return_type(), MonomorphicLIRType::Int);
    let replace_local = only_function_named(&program, "replace_local");
    assert!(replace_local
        .parameters()
        .iter()
        .all(|parameter| parameter.type_() == MonomorphicLIRType::Int));
    assert_eq!(replace_local.return_type(), MonomorphicLIRType::Int);
    assert!(
        program.foreign_functions().is_empty(),
        "ordinary Lace Int execution must not acquire a foreign dependency",
    );
    assert!(
        program.compiler_operations().is_empty(),
        "ordinary Lace Int execution must not leak through an environment operation",
    );

    let [box_definition] = program.struct_definitions() else {
        panic!("the program should retain exactly one nominal product")
    };
    assert!(box_definition.requires_runtime_layout());
    assert_eq!(box_definition.fields()[0].type_(), MonomorphicLIRType::Int);

    // The standard conversion remains an explicit compiler-kernel call. Its
    // native operation is signed widening, not identity or C-ABI adaptation.
    //
    let conversion = only_function_named(&program, "convert_implicitly");
    let widening = conversion
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::Call {
                    callable: MonomorphicLIRCallable::KernelIntrinsic(
                        MonomorphicLIRKernelIntrinsic::WidenInt32ToInt
                    ),
                    ..
                }
            )
        })
        .expect("the selected conversion retains its exact widening intrinsic");
    assert_eq!(widening.result_type(), MonomorphicLIRType::Int);

    // Ordinary overload resolution first selects the source-backed prelude
    // wrapper. That wrapper then retains the exact Int kernel identity and
    // exact monomorphic operand/result contract.
    //
    let less_than = only_function_named(&program, "less_than");
    let comparison_wrapper = only_called_function(&program, less_than);
    assert_eq!(comparison_wrapper.display_name(), "<");
    assert!(less_than
        .parameters()
        .iter()
        .chain(comparison_wrapper.parameters())
        .all(|parameter| parameter.type_() == MonomorphicLIRType::Int));
    assert_eq!(comparison_wrapper.return_type(), MonomorphicLIRType::Bool);
    let comparison = comparison_wrapper
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .find(|instruction| {
            matches!(
                instruction.kind(),
                MonomorphicLIRInstructionKind::Call {
                    callable: MonomorphicLIRCallable::KernelIntrinsic(
                        MonomorphicLIRKernelIntrinsic::SignedLessThanInt
                    ),
                    ..
                }
            )
        })
        .expect("the selected Int wrapper retains its exact comparison intrinsic");
    assert_eq!(comparison.result_type(), MonomorphicLIRType::Bool);

    // Addition, subtraction, and multiplication use the same target-selected
    // Int carrier as comparison, but preserve independent checked kernel
    // identities. A generic caller closes to an ordinary Int wrapper call
    // rather than acquiring compile-time or Int32 arithmetic semantics.
    //
    for (caller_name, wrapper_name, expected_kernel) in [
        ("add", "+", MonomorphicLIRKernelIntrinsic::CheckedAddInt),
        (
            "subtract",
            "-",
            MonomorphicLIRKernelIntrinsic::CheckedSubtractInt,
        ),
        (
            "multiply",
            "*",
            MonomorphicLIRKernelIntrinsic::CheckedMultiplyInt,
        ),
    ] {
        let caller = only_function_named(&program, caller_name);
        let wrapper = only_called_function(&program, caller);
        assert_eq!(wrapper.display_name(), wrapper_name);
        assert!(caller
            .parameters()
            .iter()
            .chain(wrapper.parameters())
            .all(|parameter| parameter.type_() == MonomorphicLIRType::Int));
        assert_eq!(wrapper.return_type(), MonomorphicLIRType::Int);
        let [kernel_call] = wrapper.blocks()[0].instructions() else {
            panic!("the standard `{wrapper_name}` wrapper should retain one kernel call")
        };
        assert!(matches!(
            kernel_call.kind(),
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::KernelIntrinsic(actual),
                ..
            } if *actual == expected_kernel
        ));
        assert_eq!(kernel_call.result_type(), MonomorphicLIRType::Int);
    }
    let shift = only_function_named(&program, "shift");
    assert_eq!(shift.return_type(), MonomorphicLIRType::Int);
    assert!(shift
        .blocks()
        .iter()
        .flat_map(|block| block.instructions())
        .any(|instruction| matches!(
            instruction.kind(),
            MonomorphicLIRInstructionKind::Call {
                callable: MonomorphicLIRCallable::Function(_),
                ..
            }
        )));

    let llvm = textual_llvm(&program);
    for (value, function) in &materializations {
        let definition = llvm_function_definition(&llvm, function.linkage_name());
        assert!(
            definition.contains(&format!("ret i64 {value}")),
            "generic Int value {value} should retain its sign and width:\n{definition}",
        );
    }
    let relay_header = llvm_function_header(&llvm, relay.linkage_name());
    assert!(relay_header.starts_with("define i64 "));
    assert!(relay_header.contains("(i64 %value)"));
    assert!(llvm.contains(&format!(
        "%lace.struct.{} = type {{ i64 }}",
        box_definition.id().index(),
    )));

    let conversion_definition = llvm_function_definition(&llvm, conversion.linkage_name());
    assert!(
        conversion_definition.contains("sext i32 %") && conversion_definition.contains(" to i64"),
        "negative Int32 values require sign extension into target Int:\n{conversion_definition}",
    );
    let widen_negative = llvm_function_definition(
        &llvm,
        only_function_named(&program, "widen_negative").linkage_name(),
    );
    assert!(
        widen_negative.contains("i32 -7"),
        "the source-negative operand should reach the widening call as Int32:\n{widen_negative}",
    );
    let comparison_definition = llvm_function_definition(&llvm, comparison_wrapper.linkage_name());
    let int_llvm_type = format!("i{}", int_layout.bit_width());
    assert!(
        comparison_definition.contains(&format!("icmp slt {int_llvm_type} %left, %right")),
        "Int comparison must use signed ordering at the selected Lace Int width:\n\
         {comparison_definition}",
    );
    assert!(
        !comparison_definition.contains("icmp ult"),
        "ordinary Lace Int comparison must never use unsigned ordering:\n\
         {comparison_definition}",
    );
    for (wrapper_name, intrinsic) in [
        ("+", "llvm.sadd.with.overflow.i64"),
        ("-", "llvm.ssub.with.overflow.i64"),
        ("*", "llvm.smul.with.overflow.i64"),
    ] {
        let wrapper = only_function_named(&program, wrapper_name);
        let definition = llvm_function_definition(&llvm, wrapper.linkage_name());
        assert!(
            definition.contains(&format!(
                "call {{ i64, i1 }} @{intrinsic}(i64 %left, i64 %right)"
            )),
            "checked target-Int `{wrapper_name}` should use `{intrinsic}`:\n{definition}",
        );
        assert!(definition.contains("call void @llvm.trap()"));
        assert!(definition.lines().any(|line| line.trim() == "unreachable"));
        for forbidden in [
            " add i64 ",
            " sub i64 ",
            " mul i64 ",
            " add nsw ",
            " sub nsw ",
            " mul nsw ",
            "poison",
        ] {
            assert!(
                !definition.contains(forbidden),
                "checked target-Int `{wrapper_name}` must not use `{forbidden}`:\n{definition}",
            );
        }
    }

    let object = generate_target_artifact_with_llvm(&program, TargetArtifactFormat::ObjectCode)
        .expect("the same sealed Int program should produce host object code");
    let TargetArtifact::ObjectCode(object) = object else {
        panic!("an object request should not return textual LLVM IR")
    };
    assert!(!object.is_empty());
}

fn textual_llvm(program: &MonomorphicLIRProgram) -> String {
    let artifact = generate_target_artifact_with_llvm(program, TargetArtifactFormat::TextualLLVMIR)
        .expect("the Int program should produce verified LLVM IR");
    let TargetArtifact::TextualLLVMIR(llvm) = artifact else {
        panic!("a textual request should not return object bytes")
    };
    llvm
}

fn only_function_named<'program>(
    program: &'program MonomorphicLIRProgram,
    display_name: &str,
) -> &'program MonomorphicLIRFunction {
    let matches = functions_named(program, display_name);
    let [function] = matches.as_slice() else {
        panic!(
            "expected one monomorphic `{display_name}` function, found {}",
            matches.len(),
        )
    };
    function
}

fn functions_named<'program>(
    program: &'program MonomorphicLIRProgram,
    display_name: &str,
) -> Vec<&'program MonomorphicLIRFunction> {
    program
        .functions()
        .iter()
        .filter(|function| function.display_name() == display_name)
        .collect()
}

fn only_called_function<'program>(
    program: &'program MonomorphicLIRProgram,
    caller: &MonomorphicLIRFunction,
) -> &'program MonomorphicLIRFunction {
    let [block] = caller.blocks() else {
        panic!("the straight-line caller should retain one block")
    };
    let [instruction] = block.instructions() else {
        panic!("the straight-line caller should retain one call")
    };
    let MonomorphicLIRInstructionKind::Call {
        callable: MonomorphicLIRCallable::Function(callee),
        ..
    } = instruction.kind()
    else {
        panic!("ordinary operator source should call its selected prelude wrapper")
    };
    program
        .function(*callee)
        .expect("a sealed direct-call target belongs to the same program")
}

fn llvm_function_header<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let linkage = format!("@{linkage_name}(");
    module
        .lines()
        .find(|line| line.starts_with("define ") && line.contains(&linkage))
        .unwrap_or_else(|| panic!("LLVM module should define `{linkage_name}`:\n{module}"))
}

fn llvm_function_definition<'ir>(module: &'ir str, linkage_name: &str) -> &'ir str {
    let header = llvm_function_header(module, linkage_name);
    let start = module
        .find(header)
        .expect("a selected LLVM header remains in its source module");
    let definition = &module[start..];
    let end = definition
        .find("\n}\n")
        .map(|end| end + "\n}\n".len())
        .unwrap_or_else(|| panic!("LLVM definition `{linkage_name}` should close:\n{definition}"));
    &definition[..end]
}

fn monomorphic_program(text: &str) -> MonomorphicLIRProgram {
    let mut sources = SourceManager::new();
    let kernel = kernel_environment::parse_standard_kernel(&mut sources);
    let prelude_source = sources.add_source(EMBEDDED_PRELUDE_SOURCE_NAME, EMBEDDED_PRELUDE_SOURCE);
    let user_source = sources.add_source("lace-int-code-generation-contract.lace", text);
    let prelude = parse_module(&sources, prelude_source);
    let user = parse_module(&sources, user_source);
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("the standard prelude and Int contract source should check");
    let generic =
        lower_checked_program(&checked).expect("runtime-ready Int source should lower generically");
    monomorphize_lir(&generic).unwrap_or_else(|error| {
        panic!(
            "runtime-ready Int should seal as monomorphic LIR: {:?}",
            error.diagnostics(),
        )
    })
}

fn parse_module(sources: &SourceManager, source_id: SourceID) -> ModuleSyntax {
    let source = sources.source(source_id).expect("test source should exist");
    let whole_file_span = source
        .span(BytePosition::new(0), source.text().end_position())
        .expect("the whole test source should form a valid span");
    let lexed = lace_lex::lex_code_block(source, whole_file_span).expect("test source should lex");
    let chunks = lace_literate::chunk_code_block(&lexed);
    let module_chunk = chunks
        .module_chunk()
        .unwrap_or(TokenRange::new(0, lexed.tokens().len()));
    lace_syntax::parse_module_chunk(&lexed, module_chunk).expect("test source should parse")
}
