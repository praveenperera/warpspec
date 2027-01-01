//! What both level loops keep while they run: the buffer sizes, the clocks, and the record of
//! levels and growths a report shows.

use std::time::Instant;

use serde_json::{Value, json};
use warpspec_lir::meta::{ModelMeta, Stop};

use super::growth::{Buffers, init_overflow};
use super::{BfsDevice, PlainConfig, PlainOutcome};
use crate::{Totals, level_stop};

fn ms(since: Instant) -> f64 {
    since.elapsed().as_secs_f64() * 1e3
}

/// A plain search in progress on `dev`, apart from the device buffers, which the level loop
/// holds so that a restart can give them up.
pub(super) struct Run<'a, D> {
    pub(super) dev: &'a D,
    pub(super) meta: &'a ModelMeta,
    pub(super) cfg: &'a PlainConfig,
    pub(super) buffers: Buffers,
    pub(super) gpu_s: f64,
    device: String,
    setup_s: f64,
    start: Instant,
    per_level: Vec<Value>,
    table_grows: Vec<Value>,
    frontier_grows: Vec<Value>,
    frontier_restarts: Vec<Value>,
}

impl<'a, D: BfsDevice> Run<'a, D> {
    /// Allocates the search's first buffers, its setup timed from `t_setup`.
    pub(super) fn open(
        dev: &'a D,
        meta: &'a ModelMeta,
        cfg: &'a PlainConfig,
        t_setup: Instant,
    ) -> Result<(Self, D::State), D::Error> {
        let n_init = meta.init_states() as u64;
        let buffers = Buffers::new(cfg, n_init).ok_or_else(init_overflow::<D>)?;
        let state = dev.init_state(buffers.slots(), buffers.frontier(), meta)?;
        let run = Self {
            dev,
            meta,
            cfg,
            buffers,
            gpu_s: 0.0,
            device: dev.device_name(),
            setup_s: t_setup.elapsed().as_secs_f64(),
            start: Instant::now(),
            per_level: Vec::new(),
            table_grows: Vec::new(),
            frontier_grows: Vec::new(),
            frontier_restarts: Vec::new(),
        };
        Ok((run, state))
    }

    /// Prints and records a level of `n` states at `depth` that took the time since `since`.
    pub(super) fn level(&mut self, depth: u64, n: u64, since: Instant) {
        let ms = ms(since);
        eprintln!("level {depth} states {n} ms {ms:.3}");
        self.per_level.push(json!([depth, n, ms]));
    }

    /// Grows the table, which holds `added` states, before it fills (`refill` once it has).
    /// Returns whether it grew; one that did not stays at its size for the rest of the search.
    pub(super) fn grow_table(
        &mut self,
        state: &mut D::State,
        added: u64,
        refill: bool,
    ) -> Result<bool, D::Error> {
        let since = Instant::now();
        let Some((from, gpu_s)) = self.buffers.grow_table(self.dev, state, added)? else {
            return Ok(false);
        };
        self.gpu_s += gpu_s;
        let size = |slots: u64| {
            if self.cfg.log2_grows {
                u64::from(slots.trailing_zeros())
            } else {
                slots
            }
        };
        let to = self.buffers.slots();
        let grow = json!([size(from), size(to), ms(since), refill]);
        self.table_grows.push(grow);
        Ok(true)
    }

    /// Grows both frontiers in place, keeping the `n` states of `front[cur]`, where the device
    /// has memory to.
    pub(super) fn grow_frontier(
        &mut self,
        state: &mut D::State,
        cur: usize,
        n: u64,
    ) -> Result<(), D::Error> {
        let since = Instant::now();
        if let Some(from) = self.buffers.grow_frontier(self.dev, state, cur, n)? {
            let grow = json!([from, self.buffers.frontier(), ms(since)]);
            self.frontier_grows.push(grow);
        }
        Ok(())
    }

    /// Gives up `state` for a fresh search with larger frontiers, or None when the device has
    /// no memory for them.
    pub(super) fn restart(&mut self, state: D::State) -> Result<Option<D::State>, D::Error> {
        let since = Instant::now();
        let fresh = self.buffers.restart(self.dev, state, self.meta)?;
        Ok(fresh.map(|(fresh, from)| {
            let restart = json!([from, self.buffers.frontier(), ms(since)]);
            self.frontier_restarts.push(restart);
            fresh
        }))
    }

    /// The stop a level at `depth` with error bits `err` and failure code `inv` ends the
    /// search on, or None for a level without an error.
    pub(super) fn stop(&self, depth: u64, err: u64, inv: u32) -> Result<Option<Stop>, D::Error> {
        if err == 0 {
            return Ok(None);
        }
        level_stop(self.meta, depth, Stop::new(err, inv), |init| {
            self.dev.eval_init(init)
        })
        .map(Some)
    }

    /// Ends the search.
    pub(super) fn finish(self, totals: Totals, stop: Option<Stop>) -> PlainOutcome {
        PlainOutcome {
            totals,
            stop,
            device: self.device,
            setup_s: self.setup_s,
            seconds: self.start.elapsed().as_secs_f64(),
            gpu_s: self.gpu_s,
            slots: self.buffers.slots(),
            frontier: self.buffers.frontier(),
            per_level: self.per_level,
            table_grows: self.table_grows,
            frontier_grows: self.frontier_grows,
            frontier_restarts: self.frontier_restarts,
        }
    }
}
