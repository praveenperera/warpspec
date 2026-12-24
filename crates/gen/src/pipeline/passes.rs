//! The passes one at a time, for a test or a probe that looks at what one of them made

use warpspec_sema::startup::CompilerInput;

use super::analysis::PipelineFacts;
use super::control::{ControlledError, PollState, Polling, Unbounded};
use super::core_ir::VerifiedCore;
use super::lower::LowerError;
use super::schema::Layout;
use super::specialize::Specialized;
use super::{CompileOptions, CompiledPackage};

/// The facts and layout hints of `input`
pub fn analyze<'i, 's>(
    input: &'i CompilerInput<'s>,
    options: CompileOptions,
) -> Result<PipelineFacts<'i, 's>, LowerError> {
    let state = PollState::default();
    let control = Polling::new(&Unbounded, &state);
    super::analysis::analyze(input, options, control).map_err(ControlledError::unbounded)
}

/// The region program of the check `layout` was laid out for
pub fn specialize<'i, 's>(layout: Layout<'i, 's>) -> Result<Specialized<'i, 's>, LowerError> {
    let state = PollState::default();
    let control = Polling::new(&Unbounded, &state);
    super::specialize::specialize(layout, control).map_err(ControlledError::unbounded)
}

/// The package of `facts`, from every pass after the analysis
pub fn finish(facts: PipelineFacts<'_, '_>) -> Result<CompiledPackage, LowerError> {
    let state = PollState::default();
    super::package(facts, Polling::new(&Unbounded, &state)).map_err(ControlledError::unbounded)
}

/// The package of the verified region program `core`
pub fn lower(core: VerifiedCore<'_, '_>) -> Result<CompiledPackage, LowerError> {
    let state = PollState::default();
    super::lower::lower(core, Polling::new(&Unbounded, &state)).map_err(ControlledError::unbounded)
}
