//! One LLVM target adapter for checked value layout and artifact emission.
//!
//! The compiler-neutral [`TargetDescription`] retained by monomorphic LIR is
//! the only target authority after semantic checking. This adapter consumes it
//! once, creates the corresponding LLVM target machine, and owns every
//! backend-specific consequence: module triple and data layout, target integer
//! and pointer types, integer constants, and the machine used to emit object
//! code. Keeping these choices together prevents LLVM lowering and artifact
//! materialization from silently selecting different targets.

use std::num::NonZeroU32;

use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::targets::TargetMachine;
use inkwell::types::{BasicTypeEnum, IntType, PointerType};
use inkwell::values::{CallSiteValue, FunctionValue, IntValue};
use inkwell::AddressSpace;
use lace_ir::{
    LIRForeignABIValueType, MonomorphicLIRTargetIntegerType, MonomorphicLIRTargetPointerType,
};
use lace_target::{
    ABIIntegerLayout, ABIPointerLayout, ForeignCallingConvention, LaceIntegerLayout,
    TargetDescription,
};

use crate::LLVMCodeGenerationError;

mod target_machine;

use target_machine::create_llvm_target_machine;

/// LLVM target state derived from one sealed program's retained description.
pub(super) struct LLVMBackendTarget<'ctx> {
    context: &'ctx Context,
    description: TargetDescription,
    machine: TargetMachine,
}

/// One LLVM calling-convention identity admitted by the selected target.
///
/// Inkwell exposes conventions as raw integers and uses different setter names
/// for declarations and call sites. Keeping the value and both applications in
/// one adapter centralizes the mapping and both required applications instead
/// of scattering raw convention identities through foreign lowering.
#[derive(Clone, Copy)]
pub(super) struct LLVMForeignCallingConvention(u32);

impl LLVMForeignCallingConvention {
    /// Applies and reads back this convention on a foreign declaration.
    pub(super) fn apply_to_declaration(self, function: FunctionValue<'_>) {
        function.set_call_conventions(self.0);
        assert_eq!(
            function.get_call_conventions(),
            self.0,
            "an LLVM declaration retains its checked foreign calling convention",
        );
    }

    /// Applies and reads back this convention on a foreign call site.
    pub(super) fn apply_to_call(self, call: CallSiteValue<'_>) {
        call.set_call_convention(self.0);
        assert_eq!(
            call.get_call_convention(),
            self.0,
            "an LLVM call site retains its checked foreign calling convention",
        );
    }
}

impl<'ctx> LLVMBackendTarget<'ctx> {
    /// Creates the single target machine used for this complete backend request.
    pub(super) fn new(
        context: &'ctx Context,
        description: TargetDescription,
    ) -> Result<Self, LLVMCodeGenerationError> {
        let machine = create_llvm_target_machine(description.target())?;
        Ok(Self {
            context,
            description,
            machine,
        })
    }

    /// Installs the selected machine identity before any LLVM body is lowered.
    pub(super) fn configure_module(&self, module: &Module<'ctx>) {
        module.set_triple(&self.machine.get_triple());
        module.set_data_layout(&self.machine.get_target_data().get_data_layout());
    }

    /// Returns the exact machine that configured and will materialize the module.
    pub(super) const fn target_machine(&self) -> &TargetMachine {
        &self.machine
    }

    /// Returns the exact compiler-neutral evidence consumed by this adapter.
    pub(super) const fn description(&self) -> TargetDescription {
        self.description
    }

    /// Maps a checked foreign calling convention to LLVM's numeric identity.
    ///
    /// LLVM defines its ordinary C convention as identity zero. Calling code
    /// still sets this value explicitly on declarations and call sites rather
    /// than relying on an LLVM default to stand in for checked ABI evidence.
    pub(super) fn foreign_calling_convention(
        &self,
        convention: ForeignCallingConvention,
    ) -> LLVMForeignCallingConvention {
        assert!(
            self.description
                .supported_foreign_calling_conventions()
                .contains(&convention),
            "sealed foreign calls use a convention supported by their retained target"
        );
        match convention {
            ForeignCallingConvention::C => LLVMForeignCallingConvention(0),
        }
    }

    /// Maps one retained foreign ABI value directly to an LLVM basic type.
    pub(super) fn foreign_abi_value_type(
        &self,
        type_: LIRForeignABIValueType,
    ) -> BasicTypeEnum<'ctx> {
        match type_ {
            LIRForeignABIValueType::Integer(layout) => {
                self.integer_type_for_abi_layout(layout).into()
            }
            LIRForeignABIValueType::Pointer(layout) => self.pointer_type_for_layout(layout).into(),
        }
    }

    /// Returns the LLVM integer selected for ordinary Lace `Int`.
    ///
    /// This path deliberately consumes [`LaceIntegerLayout`] rather than
    /// laundering equal width/alignment facts through an ABI carrier. The
    /// common LLVM construction mechanics below do not merge those distinct
    /// sources of language authority.
    pub(super) fn lace_int_type(&self) -> IntType<'ctx> {
        self.integer_type_for_lace_layout(self.lace_int_layout())
    }

    /// Returns the selected C `size_t` carrier for byte-region extents.
    ///
    /// This is an ABI adapter fact, not a second spelling for Lace `Int`.
    /// Region checking keeps source bounds in the language integer type and
    /// converts only the already-proven nonnegative count at the call edge.
    pub(super) fn c_size_type(&self) -> IntType<'ctx> {
        self.integer_type_for_abi_layout(
            self.description
                .c_abi()
                .expect("sealed byte-region calls have selected C ABI evidence")
                .size(),
        )
    }

    /// Returns the exact-width LLVM integer for one logical target carrier.
    ///
    /// The width and alignment checks make the compiler-neutral ABI evidence
    /// and LLVM's selected data layout agree at their first shared boundary.
    pub(super) fn integer_type(&self, type_: MonomorphicLIRTargetIntegerType) -> IntType<'ctx> {
        self.integer_type_for_abi_layout(self.integer_layout(type_))
    }

    /// Returns LLVM's opaque default-address-space pointer for one logical type.
    ///
    /// Raw, typed, and recursively typed C pointers remain distinct in
    /// monomorphic LIR. LLVM 18 intentionally erases that pointee distinction:
    /// all initial C object pointers use the selected target's one audited C
    /// pointer layout and the ordinary address space. This transport mapping
    /// grants no dereference behavior, nullability fact, or parameter attribute.
    pub(super) fn pointer_type(&self, type_: MonomorphicLIRTargetPointerType) -> PointerType<'ctx> {
        let layout = self
            .description
            .c_abi()
            .map(|abi| abi.pointer())
            .unwrap_or_else(|| {
                panic!(
                    "sealed target pointer `{}` has selected C ABI evidence",
                    type_.qualified_name()
                )
            });
        self.pointer_type_for_layout(layout)
    }

    /// Constructs and validates the LLVM integer for ordinary Lace data.
    fn integer_type_for_lace_layout(&self, layout: LaceIntegerLayout) -> IntType<'ctx> {
        self.integer_type_for_physical_layout(
            layout.bit_width(),
            layout.alignment_in_bytes(),
            "selected Lace data-layout",
        )
    }

    /// Constructs and validates the LLVM integer for one retained ABI layout.
    fn integer_type_for_abi_layout(&self, layout: ABIIntegerLayout) -> IntType<'ctx> {
        self.integer_type_for_physical_layout(
            layout.bit_width(),
            layout.alignment_in_bytes(),
            "retained target ABI",
        )
    }

    /// Performs the representation mechanics shared by distinct authorities.
    ///
    /// Callers must first classify their input as ordinary Lace data or as a
    /// foreign ABI carrier. Sharing this final LLVM consistency check is safe
    /// because it consumes only physical facts and never chooses logical type
    /// identity.
    fn integer_type_for_physical_layout(
        &self,
        bit_width: u16,
        alignment_in_bytes: u16,
        authority: &str,
    ) -> IntType<'ctx> {
        let bit_width = NonZeroU32::new(u32::from(bit_width))
            .expect("sealed target integer layouts always have a nonzero width");
        let llvm_type = self
            .context
            .custom_width_int_type(bit_width)
            .expect("an audited target integer width is accepted by LLVM");
        let llvm_data = self.machine.get_target_data();
        assert_eq!(
            llvm_data.get_bit_size(&llvm_type),
            u64::from(bit_width.get()),
            "LLVM integer width agrees with {authority} evidence"
        );
        assert_eq!(
            llvm_data.get_abi_alignment(&llvm_type),
            u32::from(alignment_in_bytes),
            "LLVM integer alignment agrees with {authority} evidence"
        );
        llvm_type
    }

    /// Constructs the sole LLVM pointer carrier and validates retained evidence.
    ///
    /// Both ordinary logical pointers and foreign ABI slots enter through this
    /// routine. Requiring the supplied layout to equal the selected C ABI fact
    /// prevents a stale or independently manufactured foreign signature from
    /// being accepted merely because it happens to fit LLVM's data layout.
    fn pointer_type_for_layout(&self, layout: ABIPointerLayout) -> PointerType<'ctx> {
        let selected_layout = self
            .description
            .c_abi()
            .expect("sealed target-pointer transport has selected C ABI evidence")
            .pointer();
        assert_eq!(
            layout, selected_layout,
            "a retained pointer layout equals the backend request's selected C ABI evidence",
        );

        let address_space = AddressSpace::default();
        let llvm_type = self.context.ptr_type(address_space);
        assert!(
            llvm_type.is_opaque(),
            "LLVM 18 target-pointer transport uses opaque pointers",
        );
        assert_eq!(
            llvm_type.get_address_space(),
            address_space,
            "initial C object pointers use LLVM's default address space",
        );

        let llvm_data = self.machine.get_target_data();
        assert_eq!(
            u64::from(llvm_data.get_pointer_byte_size(Some(address_space))) * u64::from(u8::BITS),
            u64::from(layout.bit_width()),
            "LLVM pointer width agrees with retained target ABI evidence",
        );
        assert_eq!(
            llvm_data.get_abi_alignment(&llvm_type),
            u32::from(layout.alignment_in_bytes()),
            "LLVM pointer alignment agrees with retained target ABI evidence",
        );
        llvm_type
    }

    /// Encodes one checked mathematical value at its selected target width.
    ///
    /// LLVM consumes little-endian 64-bit words and truncates the final word to
    /// the integer type's exact width. Filling high words with the mathematical
    /// sign bit preserves negative values even for a future audited layout wider
    /// than the compiler's current `i128` literal carrier.
    pub(super) fn integer_constant(
        &self,
        type_: MonomorphicLIRTargetIntegerType,
        value: i128,
    ) -> IntValue<'ctx> {
        let layout = self.integer_layout(type_);
        assert!(
            layout.contains_i128(value),
            "sealed target integer constants fit their selected ABI carrier"
        );

        self.signed_integer_constant(self.integer_type(type_), layout.bit_width(), value)
    }

    /// Encodes one ordinary Lace `Int` with the selected language layout.
    pub(super) fn lace_int_constant(&self, value: i128) -> IntValue<'ctx> {
        let layout = self.lace_int_layout();
        assert!(
            layout.contains_i128(value),
            "sealed Int constants fit the selected Lace data layout",
        );
        self.signed_integer_constant(self.lace_int_type(), layout.bit_width(), value)
    }

    /// Encodes one already-range-checked signed value for an exact LLVM width.
    fn signed_integer_constant(
        &self,
        llvm_type: IntType<'ctx>,
        bit_width: u16,
        value: i128,
    ) -> IntValue<'ctx> {
        let word_count = usize::from(bit_width).div_ceil(u64::BITS as usize);
        let mut words = vec![if value < 0 { u64::MAX } else { 0 }; word_count];
        let bits = value as u128;
        words[0] = bits as u64;
        if let Some(high_word) = words.get_mut(1) {
            *high_word = (bits >> u64::BITS) as u64;
        }

        llvm_type.const_int_arbitrary_precision(&words)
    }

    /// Resolves the language-layout authority for ordinary Lace `Int`.
    fn lace_int_layout(&self) -> LaceIntegerLayout {
        self.description
            .lace_data_layout()
            .expect("sealed Lace Int has selected target language-layout evidence")
            .int()
    }

    /// Resolves the audited ABI layout for one sealed logical identity.
    fn integer_layout(&self, type_: MonomorphicLIRTargetIntegerType) -> ABIIntegerLayout {
        let layout = match type_ {
            MonomorphicLIRTargetIntegerType::CInt => self.description.c_abi().map(|abi| abi.int()),
            MonomorphicLIRTargetIntegerType::CSize => {
                self.description.c_abi().map(|abi| abi.size())
            }
            MonomorphicLIRTargetIntegerType::POSIXSSize => {
                self.description.posix_abi().map(|abi| abi.ssize())
            }
        };
        layout.unwrap_or_else(|| {
            panic!(
                "sealed target integer `{}` has selected ABI evidence",
                type_.qualified_name()
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use inkwell::context::Context;
    use lace_ir::{
        LIRForeignABIValueType, MonomorphicLIRTargetIntegerType, MonomorphicLIRTargetPointerType,
    };
    use lace_target::{resolve_target, Target};

    use super::{LLVMBackendTarget, LLVMForeignCallingConvention};

    #[test]
    fn retained_host_abi_facts_match_the_single_llvm_machine_data_layout() {
        let description = resolve_target(Target::Host);
        if description.c_abi().is_none()
            || description.posix_abi().is_none()
            || description.lace_data_layout().is_none()
        {
            return;
        }
        let context = Context::create();
        let target = LLVMBackendTarget::new(&context, description)
            .expect("the LLVM build used by backend tests should support its host");

        let lace_int = target.lace_int_type();
        assert_eq!(
            lace_int.get_bit_width(),
            u32::from(
                description
                    .lace_data_layout()
                    .expect("this host exposes Lace data-layout facts")
                    .int()
                    .bit_width()
            ),
        );
        for type_ in [
            MonomorphicLIRTargetIntegerType::CInt,
            MonomorphicLIRTargetIntegerType::CSize,
            MonomorphicLIRTargetIntegerType::POSIXSSize,
        ] {
            target.integer_type(type_);
        }
        let logical_pointer = target.pointer_type(MonomorphicLIRTargetPointerType::CRawPointer);
        let foreign_pointer = target
            .foreign_abi_value_type(LIRForeignABIValueType::Pointer(
                description
                    .c_abi()
                    .expect("this host exposes C ABI facts")
                    .pointer(),
            ))
            .into_pointer_type();
        assert_eq!(logical_pointer, foreign_pointer);
        assert!(logical_pointer.is_opaque());
    }

    #[test]
    fn negative_foreign_and_lace_integer_constants_preserve_their_signed_value() {
        let description = resolve_target(Target::Host);
        if description.c_abi().is_none() || description.lace_data_layout().is_none() {
            return;
        }
        let context = Context::create();
        let target = LLVMBackendTarget::new(&context, description)
            .expect("the LLVM build used by backend tests should support its host");

        let negative_c_int = target.integer_constant(MonomorphicLIRTargetIntegerType::CInt, -7);
        assert_eq!(negative_c_int.get_type().get_bit_width(), 32);
        assert_eq!(negative_c_int.get_sign_extended_constant(), Some(-7));

        let negative_lace_int = target.lace_int_constant(-7);
        assert_eq!(
            negative_lace_int.get_type().get_bit_width(),
            u32::from(
                description
                    .lace_data_layout()
                    .expect("this host exposes Lace data-layout facts")
                    .int()
                    .bit_width()
            ),
        );
        assert_eq!(negative_lace_int.get_sign_extended_constant(), Some(-7));
    }

    #[test]
    fn the_calling_convention_adapter_applies_to_declarations_and_calls() {
        let context = Context::create();
        let module = context.create_module("foreign-convention-adapter");
        let function =
            module.add_function("foreign", context.void_type().fn_type(&[], false), None);
        let caller = module.add_function("caller", context.void_type().fn_type(&[], false), None);
        let block = context.append_basic_block(caller, "entry");
        let builder = context.create_builder();
        builder.position_at_end(block);
        let call = builder
            .build_call(function, &[], "")
            .expect("the adapter test should build its synthetic call");

        // A non-default identity proves both methods really invoke Inkwell's
        // distinct setters rather than merely observing LLVM's default C value.
        let convention = LLVMForeignCallingConvention(8);
        convention.apply_to_declaration(function);
        convention.apply_to_call(call);
        assert_eq!(function.get_call_conventions(), 8);
        assert_eq!(call.get_call_convention(), 8);
    }
}
