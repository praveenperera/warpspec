//! Mock GPU devices for the shared orchestration, and the scenarios that run on them.
//!
//! Each device computes what its kernels would from plain functions, never by calling the code
//! under test, so a scenario's counts and stops have an independent source:
//!
//! - `bfs.rs`: the plain search device and its word budget, with scenarios for the unordered
//!   loop, the ordered loop under `SYMMETRY` or `VIEW`, and the typed end of a search
//! - `compact.rs`: the device-resident compact search
//! - `spill.rs`: the host-chunked compact search and `--spill`
//! - `live.rs`: graph recording, product fixpoints and lassos
//! - `sim.rs`: random walks
//! - `trace.rs`: two-pass counterexample reconstruction
//! - `refusals.rs`: what no launch is admitted for, and sizes no engine has

use std::time::Duration;

use warpspec_lir::admission::{Admitted, KernelMode};
use warpspec_lir::meta::{CheckCoverage, ModelMeta};

use crate::bfs::PlainConfig;

mod bfs;
mod compact;
mod live;
mod refusals;
mod sim;
mod spill;
mod trace;

type SuccFn = fn(u64) -> Vec<u64>;
type FpFn = fn(u64) -> u64;
type InvFn = fn(u64) -> u32;

/// A small fixed search that reports nothing, one batch in flight
const PLAIN: PlainConfig = PlainConfig {
    slots: 64,
    max_slots: 64,
    frontier: 16,
    max_frontier: 16,
    batch: 4,
    grow_load: 2.0,
    fourfold_below: 1 << 26,
    max_in_flight: 1,
    progress_every: Duration::ZERO,
    levels: false,
    progress: None,
    log2_grows: false,
    log_post_level: false,
};

fn plain_cfg(slots: u64, max_slots: u64) -> PlainConfig {
    PlainConfig {
        slots,
        max_slots,
        ..PLAIN
    }
}

/// A launch of `meta`'s kernels, which a mock device plays
pub(crate) fn admit<M: KernelMode>(meta: &ModelMeta) -> Admitted<'_, M> {
    Admitted::check(meta).expect("the mock model is admitted")
}

pub(crate) fn base_meta(init: Vec<u64>, inv_names: Vec<&str>) -> ModelMeta {
    ModelMeta {
        checks: CheckCoverage::UNPRUNED,
        name: "MockModel".into(),
        words: 1,
        init_generated: init.len() as u64,
        init,
        check_deadlock: true,
        invariant_names: inv_names.into_iter().map(String::from).collect(),
        inv_eval_error: 1 << 30,
        inv_overflow: 1 << 29,
        liveness: None,
        runtime: None,
        uses_intern: false,
        invariant_failed: false,
        init_at: Vec::new(),
        unkeyed_init: Vec::new(),
        tlc_action_ids: Vec::new(),
        cursor_words: 1,
        symmetry: false,
        view: false,
        view_init_error: false,
        inv_one_code: false,
        dense_key_bits: 0,
        int_bits: 64,
    }
}
