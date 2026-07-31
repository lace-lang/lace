//! Provider-closure contracts for multi-chunk and embedded-prelude metadata.
//!
//! Each logical module forms a base closure from its own physical providers plus
//! optional prelude providers. Chunk order may affect presentation IDs, but it
//! must neither hide duplicates nor choose metadata meaning; sibling modules do
//! not inherit each other's providers.

#[path = "support/kernel_environment.rs"]
mod kernel_environment;
#[path = "support/operator_metadata.rs"]
mod support;

use kernel_environment::parse_standard_kernel;
use lace_sema::{
    check_modules_with_prelude_and_scraps, check_modules_with_scraps, KernelSyntaxInput,
    ModuleSyntaxInput, PreludeSyntaxInput, EMBEDDED_PRELUDE_SOURCE,
};
use lace_source::{SourceManager, Span};
use lace_syntax::OperatorFixity;

const STANDARD_PRELUDE: &str = "interface ImplicitlyConvertibleTo<Destination: Type> {\n\
                                   func convert_implicitly(this) -> Destination\n\
                               }\n";

#[test]
fn every_module_chunk_contributes_to_one_order_independent_closure() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let function = support::parse_module(
        &mut sources,
        "function.lace",
        "infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
    );
    let declaration = support::parse_module(
        &mut sources,
        "metadata.lace",
        "infix operator + : Addition\n\
         precedence Addition {}\n",
    );

    for modules in [
        [
            ModuleSyntaxInput::new(0, &function),
            ModuleSyntaxInput::new(1, &declaration),
        ],
        [
            ModuleSyntaxInput::new(1, &declaration),
            ModuleSyntaxInput::new(0, &function),
        ],
    ] {
        let checked =
            check_modules_with_scraps(KernelSyntaxInput::new(kernel.module()), &modules, &[], &[])
                .expect("forward metadata should resolve across module chunks in either order");
        let closure = primary_closure(&checked);
        let metadata = checked.operator_metadata();
        assert_eq!(
            metadata
                .provider_projection(closure)
                .unwrap()
                .providers()
                .len(),
            2,
        );
        let operator = metadata
            .operator_declared(closure, OperatorFixity::Infix, "+")
            .unwrap()
            .expect("the closure should expose the operator");
        assert_eq!(metadata.callables(closure, operator).unwrap().len(), 1);
    }
}

#[test]
fn repeated_presentation_of_one_declaration_unions_provider_paths_without_duplication() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let shared = support::parse_module(
        &mut sources,
        "shared.lace",
        "precedence Addition {}\n\
         infix operator + : Addition\n\
         infix func +(left: Int32, right: Int32) -> Int32 { return left }\n",
    );
    let checked = check_modules_with_scraps(
        KernelSyntaxInput::new(kernel.module()),
        &[
            ModuleSyntaxInput::new(0, &shared),
            ModuleSyntaxInput::new(1, &shared),
        ],
        &[],
        &[],
    )
    .expect("two provider paths to the same syntax should retain one declaration identity");
    let closure = primary_closure(&checked);
    let metadata = checked.operator_metadata();
    let group = metadata
        .precedence_group_named(closure, "Addition")
        .unwrap()
        .unwrap();
    let operator = metadata
        .operator_declared(closure, OperatorFixity::Infix, "+")
        .unwrap()
        .unwrap();
    let [callable] = metadata.callables(closure, operator).unwrap() else {
        panic!("provider re-exposure must not duplicate callable meaning");
    };

    assert_eq!(metadata.precedence_group_providers(group).unwrap().len(), 2);
    assert_eq!(metadata.operator_providers(operator).unwrap().len(), 2);
    assert_eq!(callable.providers().len(), 2);
}

#[test]
fn repeated_presentation_of_a_rejected_interface_does_not_reexpose_missing_requirements() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let rejected = support::parse_module(
        &mut sources,
        "rejected-interface.lace",
        "interface Broken<This: Type> {\n\
             infix func +(this, right: This) -> This\n\
         }\n",
    );
    let error = check_modules_with_scraps(
        KernelSyntaxInput::new(kernel.module()),
        &[
            ModuleSyntaxInput::new(0, &rejected),
            ModuleSyntaxInput::new(1, &rejected),
        ],
        &[],
        &[],
    )
    .expect_err("repeating invalid syntax should preserve its source diagnostic without panicking");

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["interface cannot shadow synthesized `This`"]
    );
}

#[test]
fn duplicate_groups_remain_errors_when_module_presentation_order_changes() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let first = support::parse_module(&mut sources, "first.lace", "precedence Addition {}\n");
    let second = support::parse_module(&mut sources, "second.lace", "precedence Addition {}\n");
    let first_order = duplicate_snapshot(
        KernelSyntaxInput::new(kernel.module()),
        &[
            ModuleSyntaxInput::new(0, &first),
            ModuleSyntaxInput::new(1, &second),
        ],
    );
    let reverse_order = duplicate_snapshot(
        KernelSyntaxInput::new(kernel.module()),
        &[
            ModuleSyntaxInput::new(1, &second),
            ModuleSyntaxInput::new(0, &first),
        ],
    );

    assert_eq!(first_order, reverse_order);
    assert_eq!(first_order.len(), 1);
    assert_eq!(first_order[0].0, "duplicate precedence group `Addition`");
    assert_eq!(first_order[0].2.len(), 1);
}

#[test]
fn duplicate_operator_keys_remain_errors_across_provider_boundaries() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let group = support::parse_module(&mut sources, "group.lace", "precedence Addition {}\n");
    let first = support::parse_module(
        &mut sources,
        "first-operator.lace",
        "infix operator + : Addition\n",
    );
    let second = support::parse_module(
        &mut sources,
        "second-operator.lace",
        "infix operator + : Addition\n",
    );
    let snapshot = duplicate_snapshot(
        KernelSyntaxInput::new(kernel.module()),
        &[
            ModuleSyntaxInput::new(0, &second),
            ModuleSyntaxInput::new(1, &group),
            ModuleSyntaxInput::new(2, &first),
        ],
    );

    assert_eq!(snapshot.len(), 1);
    assert_eq!(snapshot[0].0, "duplicate infix operator metadata `+`");
    assert_eq!(snapshot[0].2.len(), 1);
}

#[test]
fn prelude_and_user_metadata_share_the_same_duplicate_authority() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = support::parse_module(
        &mut sources,
        "<lace-prelude>",
        &format!("{STANDARD_PRELUDE}precedence Addition {{}}\n"),
    );
    let user = support::parse_module(&mut sources, "user.lace", "precedence Addition {}\n");
    let error = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect_err("the user provider cannot shadow prelude operator metadata");

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["duplicate precedence group `Addition`"]
    );
}

#[test]
fn user_operator_metadata_cannot_redeclare_a_prelude_exact_key() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = support::parse_module(
        &mut sources,
        "<lace-prelude>",
        &format!(
            "{STANDARD_PRELUDE}precedence Addition {{}}\n\
             infix operator + : Addition\n"
        ),
    );
    let user = support::parse_module(&mut sources, "user.lace", "infix operator + : Addition\n");
    let error = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect_err("the user provider cannot redeclare a prelude exact operator key");

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        ["duplicate infix operator metadata `+`"]
    );
}

#[test]
fn multiple_prelude_collisions_have_stable_semantic_order() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = support::parse_module(
        &mut sources,
        "<lace-prelude>",
        &format!(
            "{STANDARD_PRELUDE}precedence Zeta {{}}\n\
             precedence Alpha {{}}\n\
             infix operator + : Zeta\n\
             infix operator * : Alpha\n"
        ),
    );
    let primary = support::parse_module(
        &mut sources,
        "primary.lace",
        "infix operator + : Zeta\n\
         precedence Zeta {}\n\
         infix operator * : Alpha\n\
         precedence Alpha {}\n",
    );
    let error = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &primary)],
        &[],
        &[],
    )
    .expect_err("every inherited collision should diagnose deterministically");

    assert_eq!(
        error
            .diagnostics()
            .iter()
            .map(|diagnostic| diagnostic.message())
            .collect::<Vec<_>>(),
        [
            "duplicate precedence group `Alpha`",
            "duplicate precedence group `Zeta`",
            "duplicate infix operator metadata `*`",
            "duplicate infix operator metadata `+`",
        ],
    );
}

#[test]
fn user_functions_link_to_operator_metadata_supplied_by_the_prelude_provider() {
    let mut sources = SourceManager::new();
    let kernel = parse_standard_kernel(&mut sources);
    let prelude = support::parse_module(&mut sources, "<lace-prelude>", EMBEDDED_PRELUDE_SOURCE);
    let user = support::parse_module(
        &mut sources,
        "user.lace",
        "infix func +(left: Bool, right: Bool) -> Bool { return left }\n",
    );
    let checked = check_modules_with_prelude_and_scraps(
        KernelSyntaxInput::new(kernel.module()),
        PreludeSyntaxInput::new(&prelude),
        &[ModuleSyntaxInput::new(0, &user)],
        &[],
        &[],
    )
    .expect("ordinary user overloads may implement prelude-owned operator metadata");
    let closure = primary_closure(&checked);
    let metadata = checked.operator_metadata();
    let operator = metadata
        .operator_declared(closure, OperatorFixity::Infix, "+")
        .unwrap()
        .unwrap();
    let callables = metadata.callables(closure, operator).unwrap();
    let prelude_roles = checked
        .prelude()
        .expect("the standard prelude publishes compiler-known roles")
        .roles();
    let int32_addition = prelude_roles
        .standard_int32_operators()
        .addition()
        .function();
    let int_addition = prelude_roles.standard_int_operators().addition().function();

    assert_eq!(metadata.operator_providers(operator).unwrap().len(), 1);
    assert_eq!(
        callables.len(),
        3,
        "the prelude Int32 and Int implementations plus user Bool implementation share one operator"
    );
    assert!(callables
        .iter()
        .any(|callable| callable.exposed_declaration() == int32_addition));
    assert!(callables
        .iter()
        .any(|callable| callable.exposed_declaration() == int_addition));
}

fn primary_closure(checked: &lace_sema::CheckedProgram) -> lace_sema::ModuleProviderClosureID {
    checked
        .provider_visibility_context(checked.module_scope())
        .expect("the primary module scope owns one provider closure")
        .module_closure()
}

fn duplicate_snapshot(
    kernel: KernelSyntaxInput<'_>,
    modules: &[ModuleSyntaxInput<'_>],
) -> Vec<(String, Span, Vec<Span>)> {
    check_modules_with_scraps(kernel, modules, &[], &[])
        .expect_err("distinct same-name provider declarations must conflict")
        .diagnostics()
        .iter()
        .map(|diagnostic| {
            (
                diagnostic.message().to_owned(),
                diagnostic.primary().span(),
                diagnostic
                    .secondary_labels()
                    .iter()
                    .map(|label| label.span())
                    .collect(),
            )
        })
        .collect()
}
