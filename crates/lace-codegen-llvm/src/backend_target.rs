//! One LLVM target adapter for checked scalar layout and artifact emission.
//!
//! The compiler-neutral [`TargetDescription`] retained by monomorphic LIR is
//! the only target authority after semantic checking. This adapter consumes it
//! once, creates the corresponding LLVM target machine, and owns every
//! backend-specific consequence: module triple and data layout, target integer
//! types and constants, and the machine used to emit object code. Keeping these
//! choices together prevents LLVM lowering and artifact materialization from
//! silently selecting different targets.

use std::num::NonZeroU32;

use inkwell::context::Context;
use inkwell::module::Module;
use inkwell::targets::TargetMachine;
use inkwell::types::IntType;
use inkwell::values::IntValue;
use lace_ir::MonomorphicLIRTargetIntegerType;
use lace_target::{ABIIntegerLayout, TargetDescription};

use crate::LLVMCodeGenerationError;

mod target_machine;

use target_machine::create_llvm_target_machine;

/// LLVM target state derived from one sealed program's retained description.
pub(super) struct LLVMBackendTarget<'ctx> {
    context: &'ctx Context,
    description: TargetDescription,
    machine: TargetMachine,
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

    /// Returns the exact-width LLVM integer for one logical target carrier.
    ///
    /// The width and alignment checks make the compiler-neutral ABI evidence
    /// and LLVM's selected data layout agree at their first shared boundary.
    pub(super) fn integer_type(&self, type_: MonomorphicLIRTargetIntegerType) -> IntType<'ctx> {
        let layout = self.layout(type_);
        let bit_width = NonZeroU32::new(u32::from(layout.bit_width()))
            .expect("sealed target integer layouts always have a nonzero width");
        let llvm_type = self
            .context
            .custom_width_int_type(bit_width)
            .expect("an audited target integer width is accepted by LLVM");
        let llvm_data = self.machine.get_target_data();
        assert_eq!(
            llvm_data.get_bit_size(&llvm_type),
            u64::from(layout.bit_width()),
            "LLVM integer width agrees with retained target ABI evidence"
        );
        assert_eq!(
            llvm_data.get_abi_alignment(&llvm_type),
            u32::from(layout.alignment_in_bytes()),
            "LLVM integer alignment agrees with retained target ABI evidence"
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
        let layout = self.layout(type_);
        assert!(
            layout.contains_i128(value),
            "sealed target integer constants fit their selected ABI carrier"
        );

        let word_count = usize::from(layout.bit_width()).div_ceil(u64::BITS as usize);
        let mut words = vec![if value < 0 { u64::MAX } else { 0 }; word_count];
        let bits = value as u128;
        words[0] = bits as u64;
        if let Some(high_word) = words.get_mut(1) {
            *high_word = (bits >> u64::BITS) as u64;
        }

        self.integer_type(type_)
            .const_int_arbitrary_precision(&words)
    }

    /// Resolves the audited ABI layout for one sealed logical identity.
    fn layout(&self, type_: MonomorphicLIRTargetIntegerType) -> ABIIntegerLayout {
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
    use lace_ir::MonomorphicLIRTargetIntegerType;
    use lace_target::{resolve_target, Target};

    use super::LLVMBackendTarget;

    #[test]
    fn retained_host_abi_facts_match_the_single_llvm_machine_data_layout() {
        let description = resolve_target(Target::Host);
        if description.c_abi().is_none() || description.posix_abi().is_none() {
            return;
        }
        let context = Context::create();
        let target = LLVMBackendTarget::new(&context, description)
            .expect("the LLVM build used by backend tests should support its host");

        for type_ in [
            MonomorphicLIRTargetIntegerType::CInt,
            MonomorphicLIRTargetIntegerType::CSize,
            MonomorphicLIRTargetIntegerType::POSIXSSize,
        ] {
            target.integer_type(type_);
        }
    }

    #[test]
    fn negative_target_integer_constants_preserve_their_signed_value() {
        let description = resolve_target(Target::Host);
        if description.c_abi().is_none() {
            return;
        }
        let context = Context::create();
        let target = LLVMBackendTarget::new(&context, description)
            .expect("the LLVM build used by backend tests should support its host");

        let negative = target.integer_constant(MonomorphicLIRTargetIntegerType::CInt, -7);
        assert_eq!(negative.get_type().get_bit_width(), 32);
        assert_eq!(negative.get_sign_extended_constant(), Some(-7));
    }
}
