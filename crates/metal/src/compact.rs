//! The compact search on Apple silicon (`--compact`, and `--spill` on top of it): thin Metal
//! `SpillDevice` adapter delegating the level loop and spill engine to `warpspec-gpu::spill`
//! and `warpspec-gpu::compact`.

mod device;

use std::num::NonZeroUsize;
use std::path::PathBuf;
use std::time::Instant;

use eyre::{Result, bail, eyre};
use serde_json::{Value, json};
use warpspec_gpu::compact::{HostCompactOutcome, compact_report, run_host_compact};
use warpspec_gpu::spill::{SpillAdapter, SpillOutcome, run_spill};
use warpspec_lir::meta::ViewMode;
use warpspec_store::spill::Config as SpillConfig;

use crate::bfs::{MAX_SLOTS_LOG2, MIN_SLOTS_LOG2, Totals, search_error};
use crate::runtime::Gpu;
use crate::{Model, Stop, cset};
pub use device::MAX_CANDS;
use device::Metal;

use warpspec_gpu::{Ended, SearchError, Searched, Seeds};
pub use warpspec_gpu::{Full, Limit};

/// Where `--spill` keeps what the GPU cannot, and the host memory it may fill first
#[derive(Clone, Debug)]
pub struct SpillOptions {
    pub dir: PathBuf,
    /// Bytes of runs and frontier chunks host memory may hold before they go to files; by
    /// default half the memory available once the GPU's buffers are taken
    pub ram: Option<u64>,
}

/// How to size and run a compact search
#[derive(Clone, Debug)]
pub struct Options {
    /// Buckets of the compact set, 64 bytes each
    pub buckets: u64,
    /// The level table, which removes duplicates within a level, holds 2^level_slots_log2
    /// fingerprints
    pub level_slots_log2: u32,
    /// States a frontier chunk holds, the most one dispatch expands
    pub chunk: u64,
    /// States the candidate buffer holds, and the miss buffer beside it
    pub cands: u64,
    /// Threads per threadgroup
    pub group: NonZeroUsize,
    /// Print each level's size and time on stderr
    pub levels: bool,
    pub spill: Option<SpillOptions>,
}

impl Options {
    /// Bytes of GPU buffers a search of states of `words` words allocates
    pub fn device_bytes(&self, words: usize) -> u64 {
        let state = 8 * words as u64;
        self.buckets
            .saturating_mul(cset::WORDS as u64 * 8)
            .saturating_add(8u64 << self.level_slots_log2.min(60))
            .saturating_add(self.chunk.saturating_mul(state))
            .saturating_add(self.cands.saturating_mul(2 * state + 16))
    }
}

/// A finished compact search
#[derive(Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub device: String,
    /// Search time, from the seed dispatch to the last level's result
    pub seconds: f64,
    pub compile_s: f64,
    /// Buffer allocation and clearing
    pub setup_s: f64,
    /// GPU time summed over every command buffer
    pub gpu_s: f64,
    pub geo: cset::Geo,
    /// With `--spill`, the tier's report: its memory budget, flushes, runs, bytes moved
    pub spill: Option<Value>,
    /// `[depth, states, new states, ms]` per level when `levels` was asked for
    pub per_level: Vec<Value>,
    pub stop: Option<Stop>,
    pub opts: Options,
}

/// Searches `model` as [`run`] does, with the outcome and the typed errors every GPU search
/// reports
pub fn search(model: &Model, opts: &Options) -> Result<Searched, SearchError> {
    let out = run(model, opts).map_err(search_error)?;
    let held = out.stop.is_none().then_some(out.totals.distinct);
    Ok(Searched {
        ended: match out.stop {
            None => Ended::Drained(out.totals),
            // the compact set and the spill tier count no part of a level they stopped in
            Some(stop) => Ended::Stopped {
                stop,
                partial: None,
            },
        },
        seeds: Seeds::Distinct,
        device: out.device,
        setup_s: out.setup_s,
        seconds: out.seconds,
        extra: json!({
            "level_slots": 1u64 << out.opts.level_slots_log2,
            "chunk": out.opts.chunk,
            "candidates": out.opts.cands,
            "compile_s": out.compile_s,
            "gpu_s": out.gpu_s,
            "levels": out.per_level,
            "compact": compact_report(out.geo, held),
            "spill": out.spill,
        }),
    })
}

/// Compiles `model` with the compact kernels and searches it
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    warpspec_gpu::checks_pruned(model.meta()).map_err(eyre::Report::new)?;
    model
        .meta()
        .refuse_under_view(ViewMode::Compact)
        .map_err(|why| eyre!(why))?;
    if !(cset::MIN_NB..=1 << 32).contains(&opts.buckets) {
        bail!("--compact takes {}..=2^32 buckets", cset::MIN_NB);
    }
    if !(MIN_SLOTS_LOG2..=MAX_SLOTS_LOG2).contains(&opts.level_slots_log2) {
        bail!(
            "the Metal level table needs 2^{MIN_SLOTS_LOG2} to 2^{MAX_SLOTS_LOG2} slots, not 2^{}",
            opts.level_slots_log2
        );
    }
    if opts.chunk == 0 || opts.chunk > u64::from(u32::MAX) {
        bail!(
            "a Metal frontier chunk holds 1 to 2^32 - 1 states, not {}",
            opts.chunk
        );
    }
    if opts.cands == 0 || opts.cands > MAX_CANDS {
        bail!(
            "the Metal candidate buffer holds 1 to 2^31 - 1 states, not {}",
            opts.cands
        );
    }
    let words = model.meta().words;
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    let avail = crate::memory::available();
    let spill = match &opts.spill {
        None => None,
        Some(s) => {
            let ram = match s.ram {
                Some(r) => r,
                None => avail
                    .map(|a| a.saturating_sub(opts.device_bytes(words)) / 2)
                    .ok_or_else(|| {
                        eyre!("cannot read the memory available on this system; pass --spill-ram")
                    })?,
            };
            Some(SpillConfig {
                dir: s.dir.clone(),
                ram,
            })
        }
    };

    let gpu = Gpu::new().map_err(|e| eyre::Report::new(SearchError::Device(e.to_string())))?;
    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.compact_source(), model.pipeline_cache())?;
    let compile_s = t_compile.elapsed().as_secs_f64();
    let t_setup = Instant::now();
    let eng = Metal::new(&gpu, &lib, model, opts, threads)?;
    let group = eng.group;
    let g = eng.g;
    let setup_s = t_setup.elapsed().as_secs_f64();

    let mut adapter = SpillAdapter::new(eng);
    let start = Instant::now();
    let (totals, spill_report, per_level, stop) = match &spill {
        Some(cfg) => match run_spill(&mut adapter, model.meta(), cfg, threads, opts.levels)? {
            SpillOutcome::Done { totals, mut spill } => {
                let levels = spill
                    .as_object_mut()
                    .and_then(|o| o.remove("levels"))
                    .and_then(|v| v.as_array().cloned())
                    .unwrap_or_default();
                (totals, Some(spill), levels, None)
            }
            SpillOutcome::Stopped(stop) => (Totals::default(), None, Vec::new(), Some(stop)),
            SpillOutcome::SpanLimit(limit) => return Err(limit.into()),
        },
        None => match run_host_compact(&mut adapter, model.meta(), threads, opts.levels)? {
            HostCompactOutcome::Done { totals, levels } => (totals, None, levels, None),
            HostCompactOutcome::Stopped { stop } => {
                (Totals::default(), None, Vec::new(), Some(stop))
            }
        },
    };
    let seconds = start.elapsed().as_secs_f64();
    Ok(Outcome {
        totals,
        device: gpu.name(),
        seconds,
        compile_s,
        setup_s,
        gpu_s: adapter.dev().gpu_s,
        geo: g,
        spill: spill_report,
        per_level,
        stop,
        opts: Options {
            group,
            ..opts.clone()
        },
    })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use warpspec_gpu::spill::SpillDevice;

    use super::*;
    use crate::compact::device::{ZERO_PIECE, pieces};
    use crate::{GOLDEN_EWD998, ModelMeta};

    /// The golden EWD998 at three nodes, whose program defines the `EWD_N` its source reads
    fn model() -> Model {
        Model::golden_ewd998(3).expect("three nodes fit the golden layout")
    }

    /// Metadata alone, for checks that refuse a model before its program compiles
    fn raw_model() -> Model {
        Model::raw_for_test(
            ModelMeta {
                checks: warpspec_lir::CheckCoverage::UNPRUNED,
                name: "golden".into(),
                words: 1,
                init: vec![0],
                init_generated: 1,
                check_deadlock: false,
                invariant_names: Vec::new(),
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
            },
            GOLDEN_EWD998.to_string(),
        )
    }

    #[test]
    fn zero_pieces_cover_each_block_once() {
        assert_eq!(pieces(0, 4).count(), 0);
        assert_eq!(pieces(4, 4).collect::<Vec<_>>(), [(0, 4)]);
        assert_eq!(pieces(10, 4).collect::<Vec<_>>(), [(0, 4), (4, 4), (8, 2)]);
        let big: Vec<_> = pieces(1 << 34, ZERO_PIECE).collect();
        assert_eq!(big.len(), 16);
        assert_eq!(big[15], (15 << 30, 1 << 30));
        assert!(big.iter().all(|&(_, n)| n <= u64::from(u32::MAX)));
    }

    #[test]
    fn a_model_that_left_out_a_check_never_reaches_the_compact_search() {
        let mut m = raw_model();
        m.meta_mut_for_test().checks = warpspec_lir::CheckCoverage::Incomplete(
            warpspec_lir::MissingChecks::Configured(warpspec_lir::PrunedChecks::NotNeeded),
        );
        let opts = Options {
            buckets: 1000,
            level_slots_log2: MIN_SLOTS_LOG2,
            chunk: 1,
            cands: 64,
            group: crate::DEFAULT_GROUP,
            levels: false,
            spill: None,
        };
        let Err(err) = run(&m, &opts) else {
            panic!("a verdict search of a probe's model");
        };
        assert_eq!(
            err.to_string(),
            "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
        );
    }

    #[test]
    fn metal_clears_every_piece() {
        let gpu = Gpu::new().expect("a Metal device");
        let m = model();
        let lib = gpu.compile(&m.compact_source()).expect("compile");
        let opts = Options {
            buckets: 1000,
            level_slots_log2: MIN_SLOTS_LOG2,
            chunk: 1,
            cands: 64,
            group: crate::DEFAULT_GROUP,
            levels: false,
            spill: None,
        };
        let mut eng = Metal::new(&gpu, &lib, &m, &opts, 1).expect("engine");
        let words = eng.set.bytes / 8;
        // SAFETY: nothing is queued
        unsafe { eng.set.slice_mut::<u64>(words).fill(u64::MAX) };
        eng.zero_in(|m| &m.set, 7).expect("clear");
        // SAFETY: the clear finished
        let set = unsafe { eng.set.slice::<u64>(words) };
        assert!(set.iter().all(|&w| w == 0));
    }

    #[test]
    fn metal_inserts_decode_to_the_keys_inserted() {
        let gpu = Gpu::new().expect("a Metal device");
        let m = model();
        let lib = gpu.compile(&m.compact_source()).expect("compile");
        let mut x = 7u64;
        let mut next = || {
            x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = x;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        for nb in [16, 64, 1000, 1 << 16] {
            let opts = Options {
                buckets: nb,
                level_slots_log2: MIN_SLOTS_LOG2,
                chunk: 1,
                cands: 4096,
                group: crate::DEFAULT_GROUP,
                levels: false,
                spill: None,
            };
            let mut eng = Metal::new(&gpu, &lib, &m, &opts, 4).expect("engine");
            let g = eng.g;
            let cap = g.nb * g.per as u64;
            let keys: Vec<u64> = (0..cap * 4 / 5)
                .map(|_| next())
                .chain([0, 1, u64::MAX])
                .collect();
            let lost: u64 = keys
                .chunks(1000)
                .map(|c| eng.insert_batch(&[], c).expect("insert"))
                .sum();
            assert_eq!(lost, 0, "nb {nb}");
            let mut back = Vec::new();
            eng.flush_hot_buckets(cap / 3 + 1, &mut |k| {
                back.extend(k);
                Ok(())
            })
            .expect("flush");
            back.sort_unstable();
            let want: BTreeSet<u64> = keys.iter().copied().collect();
            assert_eq!(back.len(), want.len(), "nb {nb}: a key decoded twice");
            assert!(back.iter().copied().eq(want.iter().copied()), "nb {nb}");

            let more: Vec<u64> = (0..cap + 50).map(|_| next()).collect();
            let lost: u64 = more
                .chunks(opts.cands as usize)
                .map(|c| eng.insert_batch(&[], c).expect("insert"))
                .sum();
            assert!(lost >= 50, "nb {nb}: lost {lost}");
            let mut held = 0;
            eng.flush_hot_buckets(cap, &mut |k| {
                held += k.len() as u64;
                Ok(())
            })
            .expect("flush");
            assert_eq!(held + lost, cap + 50, "nb {nb}");
        }
    }
}
