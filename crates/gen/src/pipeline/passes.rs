//! The passes one at a time, for a test or a probe that looks at what one of them made

use super::CompiledPackage;
use super::analysis::PipelineFacts;
use super::control::{ControlledError, PollState, Polling, Unbounded};
use super::lower::Raw;
use super::types::LowerError;

pub use super::analysis::analyze;
pub use super::lower::lower;
pub use super::specialize::specialize;

/// The package of `facts` and the module it was optimized from, from every pass after the
/// analysis
pub fn finish(facts: PipelineFacts<'_, '_>) -> Result<(CompiledPackage, Raw), LowerError> {
    let state = PollState::default();
    super::finished(
        facts,
        Polling::new(&Unbounded, &state),
        super::lower::lower_both,
    )
    .map_err(ControlledError::unbounded)
}
