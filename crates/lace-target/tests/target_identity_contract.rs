//! Public contracts for target identity and description resolution.
//!
//! A request identity remains stable independently of resolution. The resolved
//! description independently publishes ordinary Lace data-layout evidence and
//! foreign ABI inventories. The audited host makes both available without
//! conflating their authority; an unaudited host explicitly supplies neither.
//! No test derives either inventory from Rust type layouts, pointer width, or
//! equality between Lace and foreign scalar facts.

use lace_target::{
    resolve_target, ForeignCallingConvention, IntegerSignedness, Target, TargetConfiguration,
};

#[test]
fn host_identity_has_a_stable_compiler_neutral_name() {
    assert_eq!(Target::Host.name(), "host");
}

#[test]
fn resolved_host_publishes_independent_language_and_foreign_inventories() {
    let description = resolve_target(Target::Host);

    assert_eq!(description.target(), Target::Host);
    match description.configuration() {
        TargetConfiguration::X86_64LinuxGNU => {
            let lace = description
                .lace_data_layout()
                .expect("the audited host should publish ordinary Lace layout facts");
            assert_eq!(lace.int().bit_width(), 64);
            assert_eq!(lace.int().alignment_in_bytes(), 8);
            assert!(lace.int().contains_i128(i128::from(i64::MIN)));
            assert!(lace.int().contains_i128(i128::from(i64::MAX)));
            assert!(!lace.int().contains_i128(i128::from(i64::MIN) - 1));
            assert!(!lace.int().contains_i128(i128::from(i64::MAX) + 1));
        }
        TargetConfiguration::OtherHost { .. } => {
            assert_eq!(description.lace_data_layout(), None);
        }
    }

    let Some(c) = description.c_abi() else {
        assert!(matches!(
            description.configuration(),
            TargetConfiguration::OtherHost { .. }
        ));
        assert!(description
            .supported_foreign_calling_conventions()
            .is_empty());
        assert_eq!(description.posix_abi(), None);
        return;
    };

    assert_eq!(
        description.configuration(),
        TargetConfiguration::X86_64LinuxGNU
    );
    assert_eq!(description.configuration().to_string(), "x86_64-linux-gnu");
    assert_eq!(
        description.supported_foreign_calling_conventions(),
        &[ForeignCallingConvention::C]
    );
    assert_eq!(c.calling_convention(), ForeignCallingConvention::C);
    assert_eq!(c.int().signedness(), IntegerSignedness::Signed);
    assert_eq!(c.int().bit_width(), 32);
    assert_eq!(c.int().alignment_in_bytes(), 4);
    assert_eq!(c.size().signedness(), IntegerSignedness::Unsigned);
    assert_eq!(c.size().bit_width(), 64);
    assert_eq!(c.size().alignment_in_bytes(), 8);
    assert_eq!(c.pointer().bit_width(), 64);
    assert_eq!(c.pointer().alignment_in_bytes(), 8);

    let posix = description
        .posix_abi()
        .expect("the audited host should publish POSIX ABI facts");
    assert_eq!(posix.ssize().signedness(), IntegerSignedness::Signed);
    assert_eq!(posix.ssize().bit_width(), 64);
    assert_eq!(posix.ssize().alignment_in_bytes(), 8);
}
