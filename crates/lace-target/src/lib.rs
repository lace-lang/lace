//! Resolves compiler-neutral target identity and foreign-ABI facts for Lace.
//!
//! # Target identity and target description
//!
//! A compile request first selects a [`Target`]. That identity is intentionally
//! small: it says which target contract the client requested, but it does not
//! itself contain facts needed to check target-dependent source. The driver
//! calls [`resolve_target`] once to obtain an immutable [`TargetDescription`]
//! before environment or semantic resolution begins.
//!
//! A **target description** is compiler-neutral evidence about that selected
//! target. It records the concrete target configuration, Lace's target-selected
//! data layout, and only the foreign-ABI facts early compiler stages have a
//! present need to inspect. The initial description covers Lace `Int`, C and
//! POSIX scalar carriers, opaque pointers, call-scoped C byte regions, and the
//! C calling convention on the audited x86-64 GNU/Linux LP64 host
//! configuration. Absence of one of those descriptions is an explicit
//! capability result, not permission for a client to substitute Rust layouts
//! or LLVM types.
//!
//! # Backend boundary
//!
//! This crate has no LLVM dependency and deliberately does not provide target
//! triples, CPU features, LLVM data layouts, or LLVM type construction. A
//! backend adapts the selected [`Target`] to its private machine model and must
//! agree with the description already used for semantic checking. Rust host
//! types are likewise not ABI evidence: the audited facts below are explicit
//! constants selected only after identifying the compiler's host
//! configuration.
#![allow(
    clippy::upper_case_acronyms,
    reason = "ABI, C, GNU, and POSIX are conventionally uppercase terms."
)]

use std::fmt;

/// Compiler-neutral identity selected for one Lace compilation request.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Target {
    /// The machine and ABI environment running this compiler process.
    ///
    Host,
}

impl Target {
    /// Returns the stable Lace-level name of this target identity.
    ///
    /// The name identifies the selected contract. It does not encode a target
    /// triple, CPU, feature set, data layout, or calling convention.
    ///
    pub const fn name(self) -> &'static str {
        match self {
            Self::Host => "host",
        }
    }
}

/// Normalized class of a Rust `target_env` configuration value.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TargetABIEnvironmentClass {
    /// GNU C ABI environment.
    GNU,
    /// musl C ABI environment.
    Musl,
    /// Microsoft Visual C++ ABI environment.
    MSVC,
    /// uClibc ABI environment.
    UClibc,
    /// Newlib ABI environment.
    Newlib,
    /// An environment outside the compiler's currently distinguished classes.
    Other,
}

impl TargetABIEnvironmentClass {
    /// Returns the stable diagnostic spelling of this normalized class.
    ///
    pub const fn name(self) -> &'static str {
        match self {
            Self::GNU => "gnu",
            Self::Musl => "musl",
            Self::MSVC => "msvc",
            Self::UClibc => "uclibc",
            Self::Newlib => "newlib",
            Self::Other => "other",
        }
    }
}

/// Normalized class of a Rust target-ABI qualifier.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TargetABIClass {
    /// Rust's empty target-ABI qualifier.
    Default,
    /// The explicitly distinguished x86-64 ILP32 ABI.
    X32,
    /// A nonempty qualifier outside the compiler's distinguished classes.
    OtherNonDefault,
}

impl TargetABIClass {
    /// Returns the stable diagnostic spelling of this normalized class.
    ///
    pub const fn name(self) -> &'static str {
        match self {
            Self::Default => "default",
            Self::X32 => "x32",
            Self::OtherNonDefault => "other-non-default",
        }
    }
}

/// Compiler-neutral platform classification discovered while resolving a target.
///
/// The audited case is named explicitly. An unrecognized host retains the
/// exact architecture, operating system, and pointer width alongside normalized
/// ABI-environment and target-ABI classes. Those deliberately honest categories
/// let diagnostics explain capability absence without claiming to preserve an
/// open-ended Rust configuration vocabulary.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TargetConfiguration {
    /// The x86-64 Linux target using GNU's default LP64 ABI environment.
    ///
    X86_64LinuxGNU,
    /// A host configuration without audited prototype ABI facts.
    ///
    OtherHost {
        /// Rust target-architecture name used only to identify this host.
        architecture: &'static str,
        /// Rust target operating-system name used only to identify this host.
        operating_system: &'static str,
        /// Normalized Rust target ABI-environment class.
        abi_environment_class: TargetABIEnvironmentClass,
        /// Normalized Rust target-ABI qualifier class.
        abi_class: TargetABIClass,
        /// Pointer width used only to distinguish otherwise similar hosts.
        pointer_bit_width: u16,
    },
}

impl TargetConfiguration {
    /// Returns the target architecture name used in diagnostics.
    ///
    pub const fn architecture(self) -> &'static str {
        match self {
            Self::X86_64LinuxGNU => "x86_64",
            Self::OtherHost { architecture, .. } => architecture,
        }
    }

    /// Returns the target operating-system name used in diagnostics.
    ///
    pub const fn operating_system(self) -> &'static str {
        match self {
            Self::X86_64LinuxGNU => "linux",
            Self::OtherHost {
                operating_system, ..
            } => operating_system,
        }
    }

    /// Returns the normalized target ABI-environment class.
    ///
    pub const fn abi_environment_class(self) -> TargetABIEnvironmentClass {
        match self {
            Self::X86_64LinuxGNU => TargetABIEnvironmentClass::GNU,
            Self::OtherHost {
                abi_environment_class,
                ..
            } => abi_environment_class,
        }
    }

    /// Returns the normalized target-ABI qualifier class.
    ///
    pub const fn abi_class(self) -> TargetABIClass {
        match self {
            Self::X86_64LinuxGNU => TargetABIClass::Default,
            Self::OtherHost { abi_class, .. } => abi_class,
        }
    }

    /// Returns the target pointer width used to identify this configuration.
    ///
    /// This identity fact is not a substitute for an audited pointer layout:
    /// clients must still obtain usable ABI facts from [`TargetDescription`].
    ///
    pub const fn pointer_bit_width(self) -> u16 {
        match self {
            Self::X86_64LinuxGNU => 64,
            Self::OtherHost {
                pointer_bit_width, ..
            } => pointer_bit_width,
        }
    }
}

impl fmt::Display for TargetConfiguration {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::X86_64LinuxGNU => formatter.write_str("x86_64-linux-gnu"),
            Self::OtherHost { .. } => write!(
                formatter,
                "{}-{}-{} (ABI {}, {}-bit pointers)",
                self.architecture(),
                self.operating_system(),
                self.abi_environment_class().name(),
                self.abi_class().name(),
                self.pointer_bit_width(),
            ),
        }
    }
}

/// Foreign calling convention understood by target-aware semantic checking.
///
/// Understanding a convention describes how a symbol may be called. It does
/// not select a native library or any other link input.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ForeignCallingConvention {
    /// The target's ordinary non-variadic C calling convention.
    ///
    C,
}

impl ForeignCallingConvention {
    /// Returns the stable lowercase name used by diagnostics and IR dumps.
    ///
    pub const fn name(self) -> &'static str {
        match self {
            Self::C => "c",
        }
    }
}

/// Signedness of a target-owned ABI integer carrier.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum IntegerSignedness {
    /// Values use a signed integer interpretation.
    ///
    Signed,
    /// Values use an unsigned integer interpretation.
    ///
    Unsigned,
}

/// Physical facts for Lace's target-selected signed integer type.
///
/// Width is measured in bits and alignment in bytes. This language layout is
/// intentionally a different type from [`ABIIntegerLayout`]: equal numeric
/// facts do not grant Lace `Int` a C or POSIX ABI identity. Construction
/// remains private so clients cannot manufacture target authority.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LaceIntegerLayout {
    bit_width: u16,
    alignment_in_bytes: u16,
}

impl LaceIntegerLayout {
    const fn new(bit_width: u16, alignment_in_bytes: u16) -> Self {
        Self {
            bit_width,
            alignment_in_bytes,
        }
    }

    /// Returns the storage width in bits.
    ///
    pub const fn bit_width(self) -> u16 {
        self.bit_width
    }

    /// Returns the required target alignment in bytes.
    ///
    pub const fn alignment_in_bytes(self) -> u16 {
        self.alignment_in_bytes
    }

    /// Returns whether one mathematical compiler integer fits this layout.
    ///
    pub const fn contains_i128(self, value: i128) -> bool {
        if self.bit_width == 0 {
            return false;
        }
        if self.bit_width >= 128 {
            return true;
        }
        let limit = 1_i128 << (self.bit_width - 1);
        value >= -limit && value < limit
    }
}

/// Target-selected physical facts for ordinary Lace data.
///
/// This first inventory contains only `Int`. The enclosing type keeps language
/// data layout separate from foreign ABIs as more ordinary Lace carriers
/// become target-resolved.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct LaceDataLayout {
    int: LaceIntegerLayout,
}

impl LaceDataLayout {
    /// Returns the target layout of Lace's platform-default signed `Int`.
    ///
    pub const fn int(self) -> LaceIntegerLayout {
        self.int
    }
}

/// Physical facts for one target-owned ABI integer carrier.
///
/// Width is measured in bits and alignment in bytes. Construction remains
/// private so clients cannot manufacture unaudited target evidence.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ABIIntegerLayout {
    signedness: IntegerSignedness,
    bit_width: u16,
    alignment_in_bytes: u16,
}

impl ABIIntegerLayout {
    const fn new(signedness: IntegerSignedness, bit_width: u16, alignment_in_bytes: u16) -> Self {
        Self {
            signedness,
            bit_width,
            alignment_in_bytes,
        }
    }

    /// Returns whether this integer carrier is signed or unsigned.
    ///
    pub const fn signedness(self) -> IntegerSignedness {
        self.signedness
    }

    /// Returns the storage width in bits.
    ///
    pub const fn bit_width(self) -> u16 {
        self.bit_width
    }

    /// Returns the required ABI alignment in bytes.
    ///
    pub const fn alignment_in_bytes(self) -> u16 {
        self.alignment_in_bytes
    }

    /// Returns whether one mathematical compiler integer fits this ABI carrier.
    ///
    /// The predicate interprets the value according to this layout's declared
    /// signedness. It deliberately answers only for values representable by
    /// the compiler's current `i128` mathematical-integer carrier. A wide
    /// unsigned layout can contain every non-negative `i128` without implying
    /// that `i128` denotes every value of the target type.
    pub const fn contains_i128(self, value: i128) -> bool {
        if self.bit_width == 0 {
            return false;
        }
        match self.signedness {
            IntegerSignedness::Signed if self.bit_width >= 128 => true,
            IntegerSignedness::Signed => {
                let limit = 1_i128 << (self.bit_width - 1);
                value >= -limit && value < limit
            }
            IntegerSignedness::Unsigned if value < 0 => false,
            IntegerSignedness::Unsigned if self.bit_width >= 127 => true,
            IntegerSignedness::Unsigned => value < (1_i128 << self.bit_width),
        }
    }
}

/// Physical facts for the target's opaque C-compatible pointer carrier.
///
/// Pointee type remains semantic information; all initial C object pointers
/// share these transport facts. Construction remains private so clients cannot
/// manufacture unaudited target evidence.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct ABIPointerLayout {
    bit_width: u16,
    alignment_in_bytes: u16,
}

impl ABIPointerLayout {
    const fn new(bit_width: u16, alignment_in_bytes: u16) -> Self {
        Self {
            bit_width,
            alignment_in_bytes,
        }
    }

    /// Returns the pointer representation width in bits.
    ///
    pub const fn bit_width(self) -> u16 {
        self.bit_width
    }

    /// Returns the required pointer alignment in bytes.
    ///
    pub const fn alignment_in_bytes(self) -> u16 {
        self.alignment_in_bytes
    }
}

/// Target evidence required to expose call-scoped C byte regions.
///
/// A C implementation's addressable byte need not be eight bits merely
/// because LLVM and Rust commonly use that representation. Lace's `Byte`
/// contract, however, contains exactly 256 values. The region adapter can
/// therefore expose an `Array<N, Byte>` as C storage only when the selected
/// target explicitly records an eight-bit C addressable byte.
///
/// This capability is deliberately separate from [`CABI`]'s scalar and
/// pointer facts. A target may support ordinary C calls without having been
/// audited for representation-preserving Lace byte-region transport.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CByteRegionABI {
    addressable_byte_bit_width: u16,
}

impl CByteRegionABI {
    const fn new(addressable_byte_bit_width: u16) -> Self {
        Self {
            addressable_byte_bit_width,
        }
    }

    /// Returns the width of one C addressable byte in bits.
    pub const fn addressable_byte_bit_width(self) -> u16 {
        self.addressable_byte_bit_width
    }
}

/// Target-owned facts required by the initial C interoperability surface.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct CABI {
    calling_convention: ForeignCallingConvention,
    int: ABIIntegerLayout,
    size: ABIIntegerLayout,
    pointer: ABIPointerLayout,
    byte_regions: Option<CByteRegionABI>,
}

impl CABI {
    /// Returns the calling convention used by non-variadic C functions.
    ///
    pub const fn calling_convention(self) -> ForeignCallingConvention {
        self.calling_convention
    }

    /// Returns the representation of the `C.Int` carrier.
    ///
    pub const fn int(self) -> ABIIntegerLayout {
        self.int
    }

    /// Returns the representation of the `C.Size` carrier.
    ///
    pub const fn size(self) -> ABIIntegerLayout {
        self.size
    }

    /// Returns the representation shared by `C.RawPtr` and `C.Ptr<T>`.
    ///
    pub const fn pointer(self) -> ABIPointerLayout {
        self.pointer
    }

    /// Returns audited call-scoped byte-region evidence, when available.
    ///
    /// `None` leaves ordinary scalar and opaque-pointer C facilities intact
    /// while withholding all `C.ReadOnlyByteRegion` and
    /// `C.MutableByteRegion` source authority.
    pub const fn byte_regions(self) -> Option<CByteRegionABI> {
        self.byte_regions
    }
}

/// Target-owned facts required by the initial POSIX interoperability surface.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct POSIXABI {
    ssize: ABIIntegerLayout,
}

impl POSIXABI {
    /// Returns the representation of the `POSIX.SSize` carrier.
    ///
    pub const fn ssize(self) -> ABIIntegerLayout {
        self.ssize
    }
}

/// Immutable compiler-neutral evidence resolved for one selected target.
///
/// A missing C or POSIX description means the current compiler has no audited
/// facts for that facility on this configuration. Environment policy and
/// semantic analysis consume this same value rather than independently
/// deciding that an ABI is available.
///
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TargetDescription {
    target: Target,
    configuration: TargetConfiguration,
    lace_data_layout: Option<LaceDataLayout>,
    supported_foreign_calling_conventions: &'static [ForeignCallingConvention],
    c_abi: Option<CABI>,
    posix_abi: Option<POSIXABI>,
}

impl TargetDescription {
    /// Returns the request identity from which this description was resolved.
    ///
    pub const fn target(self) -> Target {
        self.target
    }

    /// Returns the compiler-neutral platform classification used by resolution.
    ///
    pub const fn configuration(self) -> TargetConfiguration {
        self.configuration
    }

    /// Returns ordinary Lace data-layout evidence when this target provides it.
    ///
    pub const fn lace_data_layout(self) -> Option<LaceDataLayout> {
        self.lace_data_layout
    }

    /// Returns every foreign calling convention with audited target facts.
    ///
    pub const fn supported_foreign_calling_conventions(
        self,
    ) -> &'static [ForeignCallingConvention] {
        self.supported_foreign_calling_conventions
    }

    /// Returns the initial C ABI description when this target provides it.
    ///
    pub const fn c_abi(self) -> Option<CABI> {
        self.c_abi
    }

    /// Returns the initial POSIX ABI description when this target provides it.
    ///
    pub const fn posix_abi(self) -> Option<POSIXABI> {
        self.posix_abi
    }
}

/// Resolves one selected target into immutable compiler-neutral evidence.
///
/// Resolution identifies the host through compile-time target configuration,
/// never through Rust type sizes or alignments. The prototype publishes C and
/// POSIX facts only for its audited x86-64 GNU/Linux default LP64
/// configuration. Other hosts remain valid target identities with explicit
/// absence of those facilities.
///
pub fn resolve_target(target: Target) -> TargetDescription {
    match target {
        Target::Host => resolve_host_target(),
    }
}

const C_CALLING_CONVENTIONS: &[ForeignCallingConvention] = &[ForeignCallingConvention::C];
const NO_FOREIGN_CALLING_CONVENTIONS: &[ForeignCallingConvention] = &[];

const X86_64_LINUX_GNU_LACE_DATA_LAYOUT: LaceDataLayout = LaceDataLayout {
    int: LaceIntegerLayout::new(64, 8),
};

const X86_64_LINUX_GNU_C_ABI: CABI = CABI {
    calling_convention: ForeignCallingConvention::C,
    int: ABIIntegerLayout::new(IntegerSignedness::Signed, 32, 4),
    size: ABIIntegerLayout::new(IntegerSignedness::Unsigned, 64, 8),
    pointer: ABIPointerLayout::new(64, 8),
    byte_regions: Some(CByteRegionABI::new(8)),
};

const X86_64_LINUX_GNU_POSIX_ABI: POSIXABI = POSIXABI {
    ssize: ABIIntegerLayout::new(IntegerSignedness::Signed, 64, 8),
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct HostTargetConfiguration {
    architecture: &'static str,
    operating_system: &'static str,
    abi_environment_class: TargetABIEnvironmentClass,
    abi_class: TargetABIClass,
    pointer_bit_width: u16,
}

fn resolve_host_target() -> TargetDescription {
    resolve_target_description_for_host_configuration(HostTargetConfiguration {
        architecture: std::env::consts::ARCH,
        operating_system: std::env::consts::OS,
        abi_environment_class: get_host_abi_environment_class(),
        abi_class: get_host_target_abi_class(),
        pointer_bit_width: get_host_pointer_bit_width(),
    })
}

/// Resolves one discovered host configuration into trusted target evidence.
///
/// Keeping this decision in one target-layer function lets tests exercise both
/// the audited LP64 contract and look-alike configurations such as Linux x32.
/// Downstream crates inspect the resulting capabilities and never repeat these
/// platform predicates.
fn resolve_target_description_for_host_configuration(
    configuration: HostTargetConfiguration,
) -> TargetDescription {
    if configuration
        == (HostTargetConfiguration {
            architecture: "x86_64",
            operating_system: "linux",
            abi_environment_class: TargetABIEnvironmentClass::GNU,
            abi_class: TargetABIClass::Default,
            pointer_bit_width: 64,
        })
    {
        TargetDescription {
            target: Target::Host,
            configuration: TargetConfiguration::X86_64LinuxGNU,
            lace_data_layout: Some(X86_64_LINUX_GNU_LACE_DATA_LAYOUT),
            supported_foreign_calling_conventions: C_CALLING_CONVENTIONS,
            c_abi: Some(X86_64_LINUX_GNU_C_ABI),
            posix_abi: Some(X86_64_LINUX_GNU_POSIX_ABI),
        }
    } else {
        TargetDescription {
            target: Target::Host,
            configuration: TargetConfiguration::OtherHost {
                architecture: configuration.architecture,
                operating_system: configuration.operating_system,
                abi_environment_class: configuration.abi_environment_class,
                abi_class: configuration.abi_class,
                pointer_bit_width: configuration.pointer_bit_width,
            },
            lace_data_layout: None,
            supported_foreign_calling_conventions: NO_FOREIGN_CALLING_CONVENTIONS,
            c_abi: None,
            posix_abi: None,
        }
    }
}

fn get_host_abi_environment_class() -> TargetABIEnvironmentClass {
    if cfg!(target_env = "gnu") {
        TargetABIEnvironmentClass::GNU
    } else if cfg!(target_env = "musl") {
        TargetABIEnvironmentClass::Musl
    } else if cfg!(target_env = "msvc") {
        TargetABIEnvironmentClass::MSVC
    } else if cfg!(target_env = "uclibc") {
        TargetABIEnvironmentClass::UClibc
    } else if cfg!(target_env = "newlib") {
        TargetABIEnvironmentClass::Newlib
    } else {
        TargetABIEnvironmentClass::Other
    }
}

fn get_host_target_abi_class() -> TargetABIClass {
    if cfg!(target_abi = "") {
        TargetABIClass::Default
    } else if cfg!(target_abi = "x32") {
        TargetABIClass::X32
    } else {
        TargetABIClass::OtherNonDefault
    }
}

fn get_host_pointer_bit_width() -> u16 {
    if cfg!(target_pointer_width = "64") {
        64
    } else if cfg!(target_pointer_width = "32") {
        32
    } else if cfg!(target_pointer_width = "16") {
        16
    } else {
        0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const AUDITED_LP64: HostTargetConfiguration = HostTargetConfiguration {
        architecture: "x86_64",
        operating_system: "linux",
        abi_environment_class: TargetABIEnvironmentClass::GNU,
        abi_class: TargetABIClass::Default,
        pointer_bit_width: 64,
    };

    #[test]
    fn exact_x86_64_linux_gnu_lp64_configuration_receives_audited_facts() {
        let description = resolve_target_description_for_host_configuration(AUDITED_LP64);

        assert_eq!(
            description.configuration(),
            TargetConfiguration::X86_64LinuxGNU
        );
        assert_eq!(
            description
                .lace_data_layout()
                .expect("the audited target publishes Lace layout")
                .int(),
            X86_64_LINUX_GNU_LACE_DATA_LAYOUT.int(),
        );
        assert!(description.c_abi().is_some());
        assert_eq!(
            description
                .c_abi()
                .and_then(CABI::byte_regions)
                .map(CByteRegionABI::addressable_byte_bit_width),
            Some(8),
        );
        assert!(description.posix_abi().is_some());
    }

    #[test]
    fn scalar_c_evidence_does_not_imply_byte_region_support() {
        let scalar_only = CABI {
            byte_regions: None,
            ..X86_64_LINUX_GNU_C_ABI
        };

        assert_eq!(scalar_only.int(), X86_64_LINUX_GNU_C_ABI.int());
        assert_eq!(scalar_only.size(), X86_64_LINUX_GNU_C_ABI.size());
        assert_eq!(scalar_only.pointer(), X86_64_LINUX_GNU_C_ABI.pointer());
        assert_eq!(scalar_only.byte_regions(), None);
    }

    #[test]
    fn linux_x32_look_alike_does_not_receive_lp64_facts() {
        let description =
            resolve_target_description_for_host_configuration(HostTargetConfiguration {
                abi_class: TargetABIClass::X32,
                pointer_bit_width: 32,
                ..AUDITED_LP64
            });

        assert_eq!(
            description.configuration(),
            TargetConfiguration::OtherHost {
                architecture: "x86_64",
                operating_system: "linux",
                abi_environment_class: TargetABIEnvironmentClass::GNU,
                abi_class: TargetABIClass::X32,
                pointer_bit_width: 32,
            }
        );
        assert_eq!(
            description.configuration().to_string(),
            "x86_64-linux-gnu (ABI x32, 32-bit pointers)"
        );
        assert!(description
            .supported_foreign_calling_conventions()
            .is_empty());
        assert_eq!(description.lace_data_layout(), None);
        assert_eq!(description.c_abi(), None);
        assert_eq!(description.posix_abi(), None);
    }

    #[test]
    fn signed_layout_membership_includes_both_bounds_and_rejects_their_neighbors() {
        let signed_32 = ABIIntegerLayout::new(IntegerSignedness::Signed, 32, 4);

        assert!(signed_32.contains_i128(i128::from(i32::MIN)));
        assert!(signed_32.contains_i128(i128::from(i32::MAX)));
        assert!(!signed_32.contains_i128(i128::from(i32::MIN) - 1));
        assert!(!signed_32.contains_i128(i128::from(i32::MAX) + 1));

        // A 128-bit signed carrier covers the complete compiler value carrier;
        // its endpoints must not require an overflowing shift to recognize.
        let signed_128 = ABIIntegerLayout::new(IntegerSignedness::Signed, 128, 16);
        assert!(signed_128.contains_i128(i128::MIN));
        assert!(signed_128.contains_i128(i128::MAX));
    }

    #[test]
    fn unsigned_layout_membership_rejects_negative_values_and_honors_its_width() {
        let unsigned_64 = ABIIntegerLayout::new(IntegerSignedness::Unsigned, 64, 8);
        let maximum = i128::from(u64::MAX);

        assert!(!unsigned_64.contains_i128(-1));
        assert!(unsigned_64.contains_i128(0));
        assert!(unsigned_64.contains_i128(maximum));
        assert!(!unsigned_64.contains_i128(maximum + 1));

        // Every non-negative i128 fits an unsigned carrier of at least 127
        // bits. This says only that the supplied compiler value fits; it does
        // not claim that i128 can denote every value of a wider ABI carrier.
        let unsigned_127 = ABIIntegerLayout::new(IntegerSignedness::Unsigned, 127, 16);
        let unsigned_128 = ABIIntegerLayout::new(IntegerSignedness::Unsigned, 128, 16);
        assert!(unsigned_127.contains_i128(i128::MAX));
        assert!(unsigned_128.contains_i128(i128::MAX));
        assert!(!unsigned_128.contains_i128(i128::MIN));
    }

    #[test]
    fn zero_width_layouts_contain_no_integer_values() {
        for signedness in [IntegerSignedness::Signed, IntegerSignedness::Unsigned] {
            let layout = ABIIntegerLayout::new(signedness, 0, 1);
            assert!(!layout.contains_i128(0));
        }
    }
}
