//! The compact search whose visited set and frontier both live on the device

use std::time::Instant;

use eyre::Result;
use serde_json::{Value, json};
use warpspec_lir::admission::{Admitted, Compact};
use warpspec_lir::meta::{ModelMeta, Stop};
use warpspec_store::cset;

use crate::abi::{ERR_SET_FULL, span_full};
use crate::bfs::BfsStats;
use crate::{Ended, Progress, Searched, Seeds, Totals, level_stop};

/// Configuration for [`run_device_compact`].
#[derive(Clone, Copy, Debug)]
pub struct DeviceCompactConfig {
    pub slots: u64,
    pub frontier: u64,
    pub cands: u64,
    pub buckets: u64,
    pub levels: bool,
    pub progress: Option<Progress>,
}

impl DeviceCompactConfig {
    pub(super) fn level_errors(
        &self,
        full: u64,
        reported: u64,
        next: u64,
        sym_overflowed: bool,
    ) -> u64 {
        let lost = full | span_full(reported, next, self.frontier);
        if sym_overflowed {
            lost | (reported & ERR_SET_FULL)
        } else {
            reported | lost
        }
    }

    /// The capacity errors of an expansion that needed `needed` candidates. The device counts
    /// the ones its buffer had no room for too, in 64 bits, so the count neither wraps nor
    /// stops at the buffer's size, and a level that lost one never looks complete
    pub(super) fn candidate_errors(&self, symmetry: bool, err: u64, needed: u64) -> u64 {
        // winner indices must fit in a device word
        let available = if symmetry {
            self.cands.min(u64::from(u32::MAX))
        } else {
            self.cands
        };
        span_full(err, needed, available)
    }
}

/// Outcome of [`run_device_compact`].
#[derive(Clone, Debug)]
pub struct DeviceCompactOutcome {
    pub totals: Totals,
    pub stop: Option<Stop>,
    pub device: String,
    pub setup_s: f64,
    pub seconds: f64,
    pub per_level: Vec<Value>,
    pub extra: Value,
}

impl DeviceCompactOutcome {
    /// The outcome every search reports
    pub fn into_searched(self) -> Searched {
        let mut extra = self.extra;
        extra["levels"] = json!(self.per_level);
        Searched {
            ended: Ended::counted(self.totals, self.stop),
            seeds: Seeds::Distinct,
            device: self.device,
            setup_s: self.setup_s,
            seconds: self.seconds,
            extra,
        }
    }
}

/// What the compact set's kernels have counted over the run
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SetStats {
    /// States that found no entry
    pub lost: u64,
    /// States `filter` found new
    pub added: u64,
    pub err: u64,
}

/// Backend operations for [`run_device_compact`] (all frontiers resident in GPU VRAM).
pub trait CompactDevice {
    type Error: From<warpspec_lir::meta::InitError>;

    fn device_name(&self) -> String;
    fn stopped_error(msg: String) -> Self::Error;

    fn capacity_limit_error(_kind: warpspec_abi::CapacityKind, msg: String) -> Self::Error {
        Self::stopped_error(msg)
    }

    /// Upload `meta.init` into `cur` and seed `init_pruned_stats(meta)` into `stats`.
    fn seed_init(&mut self, meta: &ModelMeta) -> Result<(), Self::Error>;

    /// Launch `seed` or `expand` from `cur` (`n` states) into `cand` through the level table
    /// with deferred invariant checking.
    fn expand(&mut self, seed: bool, n: u64) -> Result<(), Self::Error>;

    /// Read `(n_cand, err_bits)` after `expand`, `n_cand` counting the candidates past the
    /// buffer's end too.
    fn read_expand_header(&self) -> Result<(u64, u64), Self::Error>;

    /// Zero `next_len`.
    fn zero_next_len(&mut self) -> Result<(), Self::Error>;

    /// Launch `filter` on `cand[..n_cand]` into `next` against the compact set, then return `n_next`.
    fn filter(&mut self, n_cand: u64) -> Result<u64, Self::Error>;

    /// Launch deferred invariant check `ws_check` on `next[..n_next]`.
    fn check(&mut self, n_next: u64) -> Result<(), Self::Error>;

    /// Read the counters of `expand` and `check`, and those of the compact set.
    fn read_stats(&self) -> Result<(BfsStats, SetStats), Self::Error>;

    /// Insert `next[..n_next]` into the compact set and return its counters.
    fn vinsert(&mut self, n_next: u64) -> Result<SetStats, Self::Error>;

    /// Zero the per-level deduplication table.
    fn zero_table(&mut self) -> Result<(), Self::Error>;

    /// Synchronize the device (used for accurate `--levels` timing).
    fn synchronize(&self) -> Result<(), Self::Error>;

    /// Swap `cur` and `next` buffers and zero `cand_len` for the next level.
    fn swap_frontiers(&mut self) -> Result<(), Self::Error>;

    /// Evaluate Init fingerprints and invariant codes (for `resolve_init_stop`).
    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>), Self::Error>;

    /// Copy `n_cand` ordered seed states from `cand` into `next` (used at depth 0 under
    /// `SYMMETRY` when the compact set is empty so `ws_filter` does not scramble Init order).
    fn sym_seed_to_next(&mut self, n_cand: u64) -> Result<(), Self::Error>;

    /// Expand `n` parents from `cur` against the read-only compact set into `cand`, `cand_fp`,
    /// `cand_key` (used at levels >= 1 under `SYMMETRY`).
    fn sym_expand(&mut self, n: u64) -> Result<(), Self::Error>;

    /// Read `(cand_fp[0..n_cand], cand_key[0..n_cand])` produced by `sym_expand`.
    fn sym_read_candidates(&self, n_cand: u64) -> Result<(Vec<u64>, Vec<u64>), Self::Error>;

    /// Gather winning candidate indices `winners` from `cand` into `next[0..winners.len()]` in
    /// exact `(parent, succ)` order (writing only entries `< frontier` and setting
    /// `ERR_FRONTIER_FULL` if `winners.len() > frontier`) and check their invariants into `stats`.
    fn sym_gather_and_check(&mut self, winners: &[u32]) -> Result<(), Self::Error>;
}

/// Runs the three-phase device-resident compact search: per level, expand `cur` into `cand`
/// through the level table, filter `cand` into `next` against the compact set, check deferred
/// invariants, and insert `next` into the compact set.
pub fn run_device_compact<D: CompactDevice>(
    dev: &mut D,
    admitted: Admitted<'_, Compact>,
    cfg: &DeviceCompactConfig,
    t_setup: Instant,
) -> Result<DeviceCompactOutcome, D::Error> {
    let meta = admitted.meta();
    let g = cset::Geo::new(cfg.buckets);
    let n_init = meta.init_states() as u64;
    if n_init > cfg.frontier.min(cfg.cands) {
        return Err(D::capacity_limit_error(
            warpspec_abi::CapacityKind::FrontierOverflow,
            "frontier or candidate buffer smaller than Init".into(),
        ));
    }
    let device = dev.device_name();
    let setup_s = t_setup.elapsed().as_secs_f64();

    let start = Instant::now();
    dev.seed_init(meta)?;
    dev.expand(true, n_init)?;

    let mut tot = Totals::default();
    let mut per_level = Vec::new();
    let report = |tot: &Totals| {
        json!({
            "level_slots": cfg.slots,
            "candidates": cfg.cands,
            "compact": {
                "buckets": g.nb,
                "entry_bits": g.wbits,
                "per_bucket": g.per,
                "bytes": g.bytes(),
                "bytes_per_state": g.bytes() as f64 / tot.distinct.max(1) as f64,
                "load": tot.distinct as f64 / (g.nb * g.per as u64) as f64,
            }
        })
    };
    let mut distinct = 0u64;

    loop {
        let t_level = Instant::now();
        let (n_cand, expand_err) = dev.read_expand_header()?;
        let full = cfg.candidate_errors(meta.symmetry, expand_err, n_cand);
        // a missing candidate might have won its orbit, so checking another copy could
        // report a failure that the ordered search never sees
        dev.zero_next_len()?;
        let sym_overflowed = meta.symmetry && full != 0;
        let n_next = if sym_overflowed {
            0
        } else if meta.symmetry && tot.depth == 0 {
            let keep = n_cand.min(cfg.frontier);
            dev.sym_seed_to_next(keep)?;
            dev.check(keep)?;
            n_cand
        } else if meta.symmetry {
            let (fps, keys) = dev.sym_read_candidates(n_cand)?;
            let winners =
                crate::symmetry::read_winners(n_cand, &fps, &keys).map_err(D::stopped_error)?;
            let n_win = winners.len() as u64;
            if n_win > 0 {
                dev.sym_gather_and_check(&winners)?;
            }
            n_win
        } else {
            let n_next = dev.filter(n_cand.min(cfg.cands))?;
            dev.check(n_next.min(cfg.frontier))?;
            n_next
        };

        let (st, f) = dev.read_stats()?;
        let reported = expand_err | st.err | f.err;
        let err = cfg.level_errors(full, reported, n_next, sym_overflowed);
        if err != 0 {
            let inv = if sym_overflowed { 0 } else { st.inv };
            let stop = level_stop(meta, tot.depth, Stop::new(err, inv), |init| {
                dev.eval_init(init)
            })?;
            tot.gen_all = st.gen_all.saturating_add(meta.init_generated);
            tot.gen_in = st.gen_in;
            tot.distinct = distinct.saturating_add(n_next);
            let extra = report(&tot);
            return Ok(DeviceCompactOutcome {
                totals: tot,
                stop: Some(stop),
                device,
                setup_s,
                seconds: start.elapsed().as_secs_f64(),
                per_level,
                extra,
            });
        }
        let f = dev.vinsert(n_next)?;
        let unread = f.err & !ERR_SET_FULL;
        if unread != 0 {
            return Err(D::stopped_error(meta.stop_message(&Stop::new(unread, 0))));
        }
        if f.err & ERR_SET_FULL != 0 {
            // In non-symmetry mode `f.added` tracks cumulative distinct states across filter calls;
            // in symmetry mode we track `distinct` directly on the host.
            let lost = f.lost;
            let held = if meta.symmetry {
                distinct + n_next - lost
            } else {
                f.added - lost
            };
            let cap = g.nb * g.per as u64;
            return Err(D::capacity_limit_error(
                warpspec_abi::CapacityKind::CompactSetFull,
                format!(
                    "compact set full at depth {}: {lost} states found no entry with {held} of {cap} held (load {:.4}, {} buckets of {})",
                    tot.depth,
                    held as f64 / cap as f64,
                    g.nb,
                    g.per
                ),
            ));
        }
        distinct = if meta.symmetry {
            distinct + n_next
        } else {
            f.added
        };

        // The level table only deduplicates within a level (unused past depth 0 under SYMMETRY).
        if !meta.symmetry || tot.depth == 0 {
            dev.zero_table()?;
        }
        if cfg.levels {
            dev.synchronize()?;
            let ms = t_level.elapsed().as_secs_f64() * 1e3;
            eprintln!(
                "level {} candidates {n_cand} new {n_next} ms {ms:.3}",
                tot.depth
            );
            per_level.push(json!([tot.depth, n_cand, n_next, ms]));
        }

        if tot.depth == 0 {
            tot.init = n_next;
        }
        if n_next == 0 {
            let (st, _) = dev.read_stats()?;
            tot.gen_all = st.gen_all.saturating_add(meta.init_generated);
            tot.gen_in = st.gen_in;
            tot.distinct = distinct;
            break;
        }
        tot.depth += 1;
        tot.widest = tot.widest.max(n_next);
        if let Some(p) = cfg.progress {
            p(
                tot.depth,
                st.gen_all.saturating_add(meta.init_generated),
                distinct,
                n_next,
            );
        }
        dev.swap_frontiers()?;
        if meta.symmetry {
            dev.sym_expand(n_next)?;
        } else {
            dev.expand(false, n_next)?;
        }
    }

    let extra = report(&tot);
    Ok(DeviceCompactOutcome {
        totals: tot,
        stop: None,
        device,
        setup_s,
        seconds: start.elapsed().as_secs_f64(),
        per_level,
        extra,
    })
}
