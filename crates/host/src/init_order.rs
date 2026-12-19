//! Init's states in the order TLC generates them.
//!
//! The authoritative implementation of TLC's check-order and stop-precedence state machine
//! lives in [`crate::check_order`]; this module re-exports the Init-order surface for callers
//! that refer to `crate::init_order`.

pub use crate::check_order::{
    Admit, Candidates, Checked, Cutoff, Gate, InitPropCheck, Item, Live, LiveFail, LiveInit,
    PropertyError, Safety, Stop, check_and_admit_init as check_and_admit,
    check_init_props, check_init_safety as check, distinct_init,
    eval_init_props as init_props, first_init_property_failure as first_property_failure,
    first_init_safety_failure as first_failure, init_items as items, live_init,
    simulator_init_safety as simulator_safety, start_through, stop_init_first as stop_first,
    temporal_init_error as temporal_error,
};

/// Report the prefix actually checked, or the size of a fully generated batch
pub(crate) fn claim_progress<P: crate::generated::Spec>(
    mode: warpspec_abi::check_order::CheckMode,
    emitted: u64,
    inserted: usize,
) -> warpspec_abi::search_counts::Progress {
    use warpspec_abi::check_order::InitBatch as Timing;
    use warpspec_abi::search_counts::{InitBatch, InitPrefix, Progress};
    let inserted = inserted as u64;
    match mode.init_batch() {
        Timing::Streamed => Progress::InitPrefix(InitPrefix { emitted, inserted }),
        Timing::Whole => Progress::InitBatch(InitBatch { size: P::meta().init_generated, inserted }),
    }
}
