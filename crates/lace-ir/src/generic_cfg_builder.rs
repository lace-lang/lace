//! Construction of sealed generic-LIR control-flow graphs.
//!
//! Generic LIR exposes immutable functions, but lowering needs a temporary form
//! in which blocks can be allocated before their outgoing edges are known. A
//! **block draft** is that unpublished form: its function-owned identity is
//! stable immediately, while its terminator starts absent and can be installed
//! exactly once. Sealing rejects an absent entry or any unterminated block, so
//! no client can observe a [`GenericLIRFunction`] with incomplete control flow.
//!
//! The builder deliberately checks only construction state. Whole-graph facts
//! such as target resolution, reachability, edge typing, and dominance require
//! all blocks to exist and are proved by `generic_validation` when the enclosing
//! program crosses its publication boundary.

use lace_source::Span;

use crate::{
    GenericLIRBlock, GenericLIRBlockID, GenericLIRBlockParameter, GenericLIRDeclarationID,
    GenericLIRFunction, GenericLIRFunctionID, GenericLIRInstruction, GenericLIRInstructionKind,
    GenericLIRParameter, GenericLIRTerminator, GenericLIRTerminatorKind, GenericLIRType,
    GenericLIRValueID,
};

/// Reports why one generic-LIR CFG construction operation cannot be completed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum GenericLIRCFGConstructionError {
    MissingEntryBlock,
    UnknownBlock(GenericLIRBlockID),
    UnterminatedBlock(GenericLIRBlockID),
    BlockAlreadyTerminated(GenericLIRBlockID),
    EntryBlockAlreadySelected,
    FunctionParameterAfterBlockAllocation,
    #[allow(
        dead_code,
        reason = "block parameters become production inputs with conditional lowering"
    )]
    BlockParameterAfterInstruction(GenericLIRBlockID),
}

/// Builds one function-owned CFG before it crosses the generic-LIR seal.
///
/// Allocation gives blocks and values stable indices immediately. Reordering
/// block drafts for deterministic presentation does not change those identities.
pub(crate) struct GenericLIRFunctionBuilder {
    id: GenericLIRFunctionID,
    declaration: GenericLIRDeclarationID,
    source_span: Option<Span>,
    linkage_stem: String,
    parameters: Vec<GenericLIRParameter>,
    return_type: GenericLIRType,
    entry_block: Option<GenericLIRBlockID>,
    blocks: Vec<GenericLIRBlockDraft>,
    next_block_index: usize,
    next_value_index: usize,
}

impl GenericLIRFunctionBuilder {
    /// Starts an unpublished function with its signature but no control flow.
    pub(crate) fn new(
        id: GenericLIRFunctionID,
        declaration: GenericLIRDeclarationID,
        source_span: Option<Span>,
        linkage_stem: String,
        return_type: GenericLIRType,
    ) -> Self {
        Self {
            id,
            declaration,
            source_span,
            linkage_stem,
            parameters: Vec::new(),
            return_type,
            entry_block: None,
            blocks: Vec::new(),
            next_block_index: 0,
            next_value_index: 0,
        }
    }

    /// Starts a test draft that preserves an existing function's signature.
    #[cfg(any(test, feature = "cfg-test-support"))]
    pub(crate) fn replacing_body(function: &GenericLIRFunction) -> Self {
        let mut builder = Self::new(
            function.id,
            function.declaration,
            function.source_span,
            function.linkage_stem.clone(),
            function.return_type,
        );
        builder.parameters = function.parameters.clone();
        builder.next_value_index = builder
            .parameters
            .iter()
            .map(|parameter| parameter.value.index())
            .max()
            .map_or(0, |index| index + 1);
        builder
    }

    /// Appends one runtime parameter to the function signature.
    ///
    /// Function parameters and body definitions share this allocator, so their
    /// value identities cannot collide even though they dominate at different
    /// program points.
    ///
    /// Returns `FunctionParameterAfterBlockAllocation` once body construction
    /// has begun.
    pub(crate) fn append_function_parameter(
        &mut self,
        declaration: GenericLIRDeclarationID,
        type_: GenericLIRType,
    ) -> Result<GenericLIRValueID, GenericLIRCFGConstructionError> {
        if !self.blocks.is_empty() {
            return Err(GenericLIRCFGConstructionError::FunctionParameterAfterBlockAllocation);
        }
        let value = self.allocate_value();
        self.parameters.push(GenericLIRParameter {
            value,
            declaration,
            type_,
        });
        Ok(value)
    }

    /// Allocates one unterminated block with optional human-oriented metadata.
    pub(crate) fn create_block(
        &mut self,
        display_name: Option<String>,
        source_span: Option<Span>,
    ) -> GenericLIRBlockID {
        let id = GenericLIRBlockID::new(self.id, self.next_block_index);
        self.next_block_index += 1;
        self.blocks.push(GenericLIRBlockDraft {
            id,
            display_name,
            source_span,
            parameters: Vec::new(),
            instructions: Vec::new(),
            terminator: None,
        });
        id
    }

    /// Selects the exact block at which function execution begins.
    ///
    /// Returns `UnknownBlock` for an ID this builder did not allocate and
    /// `EntryBlockAlreadySelected` after the one-shot selection succeeds.
    pub(crate) fn select_entry_block(
        &mut self,
        entry_block: GenericLIRBlockID,
    ) -> Result<(), GenericLIRCFGConstructionError> {
        self.get_block_draft(entry_block)?;
        if self.entry_block.is_some() {
            return Err(GenericLIRCFGConstructionError::EntryBlockAlreadySelected);
        }
        self.entry_block = Some(entry_block);
        Ok(())
    }

    /// Appends a typed parameter definition at one block's entry.
    ///
    /// Returns a construction error for an unknown or terminated block, or when
    /// an instruction has already closed the block-parameter prefix.
    #[allow(
        dead_code,
        reason = "block parameters become production inputs with conditional lowering"
    )]
    pub(crate) fn append_block_parameter(
        &mut self,
        block: GenericLIRBlockID,
        type_: GenericLIRType,
        source_span: Option<Span>,
    ) -> Result<GenericLIRValueID, GenericLIRCFGConstructionError> {
        let draft = self.get_block_draft_mut(block)?;
        if draft.terminator.is_some() {
            return Err(GenericLIRCFGConstructionError::BlockAlreadyTerminated(
                block,
            ));
        }
        if !draft.instructions.is_empty() {
            return Err(GenericLIRCFGConstructionError::BlockParameterAfterInstruction(block));
        }
        let value = self.allocate_value();
        let draft = self
            .get_block_draft_mut(block)
            .expect("the block resolved immediately before value allocation");
        draft.parameters.push(GenericLIRBlockParameter {
            value,
            type_,
            source_span,
        });
        Ok(value)
    }

    /// Appends one instruction and returns its freshly allocated result value.
    ///
    /// Returns a construction error for an unknown or already terminated block.
    pub(crate) fn append_instruction(
        &mut self,
        block: GenericLIRBlockID,
        result_type: GenericLIRType,
        source_span: Option<Span>,
        kind: GenericLIRInstructionKind,
    ) -> Result<GenericLIRValueID, GenericLIRCFGConstructionError> {
        if self.get_block_draft(block)?.terminator.is_some() {
            return Err(GenericLIRCFGConstructionError::BlockAlreadyTerminated(
                block,
            ));
        }
        let result = self.allocate_value();
        self.get_block_draft_mut(block)?
            .instructions
            .push(GenericLIRInstruction {
                result,
                result_type,
                source_span,
                kind,
            });
        Ok(result)
    }

    /// Installs the sole control-flow operation that ends one block.
    ///
    /// Returns a construction error for an unknown block or a second terminator.
    pub(crate) fn terminate_block(
        &mut self,
        block: GenericLIRBlockID,
        source_span: Option<Span>,
        kind: GenericLIRTerminatorKind,
    ) -> Result<(), GenericLIRCFGConstructionError> {
        let draft = self.get_block_draft_mut(block)?;
        if draft.terminator.is_some() {
            return Err(GenericLIRCFGConstructionError::BlockAlreadyTerminated(
                block,
            ));
        }
        draft.terminator = Some(GenericLIRTerminator { source_span, kind });
        Ok(())
    }

    /// Returns whether one block already has its sole terminator.
    ///
    /// Returns `UnknownBlock` when the ID did not come from this builder.
    pub(crate) fn block_is_terminated(
        &self,
        block: GenericLIRBlockID,
    ) -> Result<bool, GenericLIRCFGConstructionError> {
        Ok(self.get_block_draft(block)?.terminator.is_some())
    }

    /// Seals complete drafts into an immutable generic-LIR function.
    ///
    /// Returns `MissingEntryBlock` or the first `UnterminatedBlock` rather than
    /// publishing structurally incomplete control flow.
    pub(crate) fn seal_function(
        self,
    ) -> Result<GenericLIRFunction, GenericLIRCFGConstructionError> {
        let Some(entry_block) = self.entry_block else {
            return Err(GenericLIRCFGConstructionError::MissingEntryBlock);
        };
        let blocks = self
            .blocks
            .into_iter()
            .map(GenericLIRBlockDraft::seal_block)
            .collect::<Result<_, _>>()?;
        Ok(GenericLIRFunction {
            id: self.id,
            declaration: self.declaration,
            source_span: self.source_span,
            linkage_stem: self.linkage_stem,
            parameters: self.parameters,
            return_type: self.return_type,
            entry_block_id: entry_block,
            blocks,
        })
    }

    fn allocate_value(&mut self) -> GenericLIRValueID {
        let value = GenericLIRValueID::new(self.id, self.next_value_index);
        self.next_value_index += 1;
        value
    }

    fn get_block_draft(
        &self,
        block: GenericLIRBlockID,
    ) -> Result<&GenericLIRBlockDraft, GenericLIRCFGConstructionError> {
        self.blocks
            .iter()
            .find(|draft| draft.id == block)
            .ok_or(GenericLIRCFGConstructionError::UnknownBlock(block))
    }

    fn get_block_draft_mut(
        &mut self,
        block: GenericLIRBlockID,
    ) -> Result<&mut GenericLIRBlockDraft, GenericLIRCFGConstructionError> {
        self.blocks
            .iter_mut()
            .find(|draft| draft.id == block)
            .ok_or(GenericLIRCFGConstructionError::UnknownBlock(block))
    }
}

/// Retains the incomplete state that sealed blocks are unable to represent.
struct GenericLIRBlockDraft {
    id: GenericLIRBlockID,
    display_name: Option<String>,
    source_span: Option<Span>,
    parameters: Vec<GenericLIRBlockParameter>,
    instructions: Vec<GenericLIRInstruction>,
    terminator: Option<GenericLIRTerminator>,
}

impl GenericLIRBlockDraft {
    fn seal_block(self) -> Result<GenericLIRBlock, GenericLIRCFGConstructionError> {
        let Some(terminator) = self.terminator else {
            return Err(GenericLIRCFGConstructionError::UnterminatedBlock(self.id));
        };
        Ok(GenericLIRBlock {
            id: self.id,
            display_name: self.display_name,
            source_span: self.source_span,
            parameters: self.parameters,
            instructions: self.instructions,
            terminator,
        })
    }
}
