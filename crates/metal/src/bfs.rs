//! The breadth-first search on Apple silicon GPUs: thin Metal `BfsDevice` adapter delegating
//! the pipelined level loop, table growth, refill, and stop resolution to `warpspec-gpu::bfs`.

mod args;
mod device;

use std::num::{NonZeroU32, NonZeroUsize};
use std::time::{Duration, Instant};

use eyre::Result;
use serde_json::Value;
use warpspec_gpu::SearchError;
use warpspec_gpu::bfs::{PlainConfig, PlainOutcome, run_plain};
use warpspec_lir::meta::{ChecksRefusal, InitError};

use crate::runtime::{AllocError, ArchiveUse, CompileError, Gpu};
use crate::{Model, Stop};
pub(crate) use args::{Args, CTL_N, CTL_WORDS, STATS_WORDS, bytes_of, read_stats};
use device::MetalBfs;

pub use crate::{MAX_SLOTS_LOG2, MIN_SLOTS_LOG2};
pub(crate) use device::{eval_init_states, state_bytes};
pub use warpspec_gpu::abi::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
};
pub use warpspec_gpu::bfs::BATCH;
pub use warpspec_gpu::{Progress, Totals};

/// How to size and run a search
#[derive(Clone, Debug)]
pub struct Options {
    /// The visited set holds 2^slots_log2 fingerprints of 8 bytes
    pub slots_log2: u32,
    /// States each of the two frontier buffers holds
    pub frontier: u64,
    /// The frontiers may grow, fourfold at a time, up to this many states: before a level
    /// that would hold a quarter of them, and from scratch after a level that overflowed
    /// them. Equal to `frontier`, they never grow and a full one stops the search
    pub max_frontier: u64,
    /// Threads per threadgroup
    pub group: NonZeroUsize,
    /// Print each level's size and time on stderr, which takes one command buffer a level
    pub levels: bool,
    /// Levels encoded in one command buffer; the GPU stops the search itself, so levels past
    /// the last cost an empty dispatch each
    pub batch: u32,
    /// The table may grow, fourfold or twofold at a time, up to 2^max_slots_log2 slots:
    /// before a level once it holds `grow_load` of its slots, and after a level it filled,
    /// which then runs again. Equal to `slots_log2`, the table never grows and a full one
    /// stops the search
    pub max_slots_log2: u32,
    /// The fraction of its slots a table fills before it grows
    pub grow_load: f64,
    /// Called after each batch of levels with the depth, the states generated and distinct so
    /// far, and the states the next level expands, for the live progress a long run shows
    pub progress: Option<Progress>,
    /// Whether the search may keep a dense bitmap for a model whose one word is its own key
    /// ([`warpspec_gpu::dense::plain_key`]); `--no-dense-bitmap` keeps the table
    pub dense: bool,
}

impl Options {
    /// A fixed fingerprint table of 2^slots_log2 slots and frontiers of `frontier` states,
    /// which fills as its capacity says: a dense bitmap is the auto-sized search's choice
    pub fn fixed(slots_log2: u32, frontier: u64) -> Self {
        Self {
            slots_log2,
            frontier,
            max_frontier: frontier,
            group: crate::DEFAULT_GROUP,
            levels: false,
            batch: BATCH,
            max_slots_log2: slots_log2,
            grow_load: 0.5,
            progress: None,
            dense: false,
        }
    }
}
/// Most states a frontier holds: the kernels count them in uints
pub const MAX_FRONTIER: u64 = u32::MAX as u64;

/// A finished search: its counts and timings, and why it stopped early, if it did
#[derive(Debug)]
pub struct Outcome {
    pub totals: Totals,
    pub device: String,
    /// Search time, from the seed dispatch to the last level's result
    pub seconds: f64,
    /// MSL compile and pipeline creation
    pub compile_s: f64,
    /// Buffer allocation and clearing
    pub setup_s: f64,
    /// GPU time summed over every command buffer
    pub gpu_s: f64,
    /// `[depth, states, ms]` per level when `levels` was asked for
    pub per_level: Vec<Value>,
    /// Each time the table grew: `[from log2, to log2, ms, after a full level]`
    pub grows: Vec<Value>,
    /// The table's final size, log2 of its slots
    pub slots_log2: u32,
    /// The dense key the table was a bitmap of, if it was one
    pub dense: Option<warpspec_gpu::dense::DenseKey>,
    pub stop: Option<Stop>,
    pub opts: Options,
}
/// How often a search with a progress hook drains its pipeline to read one batch's counters
const PROGRESS_EVERY: Duration = Duration::from_millis(250);

/// A search as the device boundary settles it: the shared plain outcome, which only
/// `warpspec_gpu::bfs::PlainOutcome::end` decodes, beside how the run compiled
#[derive(Debug)]
pub struct Searched {
    /// The level-synchronous search's counts and stop, undecoded
    pub plain: PlainOutcome,
    /// MSL compile and pipeline creation
    pub compile_s: f64,
    /// How the model's binary archive served the search's pipelines
    pub archive: ArchiveUse,
    /// The dense key the table was a bitmap of, if it was one
    pub dense: Option<warpspec_gpu::dense::DenseKey>,
    /// Threads per threadgroup the kernels ran with
    pub group: NonZeroUsize,
}

/// Compiles `model` and searches its state space
///
/// A failure keeps its typed source for downcasting: `runtime::CompileError` for MSL or a
/// pipeline Metal refused, `runtime::AllocError` for a buffer it could not give,
/// `warpspec_gpu::CapacityLimit` for a typed capacity stop, else a [`SearchError`]
pub fn run(model: &Model, opts: &Options) -> Result<Outcome> {
    let s = searched(model, opts)?;
    let out = s.plain;
    Ok(Outcome {
        totals: out.totals,
        device: out.device,
        seconds: out.seconds,
        compile_s: s.compile_s,
        setup_s: out.setup_s,
        gpu_s: out.gpu_s,
        per_level: out.per_level,
        grows: out.table_grows,
        slots_log2: out.slots.trailing_zeros(),
        dense: s.dense,
        stop: out.stop,
        opts: Options {
            group: s.group,
            ..opts.clone()
        },
    })
}

/// `run`, keeping the shared plain outcome and typing why no outcome came: options the
/// Metal buffers cannot take, no device, kernels that would not load, or what the search
/// itself stopped on
pub fn search(model: &Model, opts: &Options) -> Result<Searched, SearchError> {
    searched(model, opts).map_err(search_error)
}

/// The one search `run` and `search` share, its failure an eyre report whose typed source
/// [`search_error`] reads
fn searched(model: &Model, opts: &Options) -> Result<Searched> {
    warpspec_gpu::checks_pruned(model.meta()).map_err(eyre::Report::new)?;
    let range = MIN_SLOTS_LOG2..=MAX_SLOTS_LOG2;
    if !range.contains(&opts.slots_log2) || !range.contains(&opts.max_slots_log2) {
        return Err(eyre::Report::new(SearchError::Capacity(format!(
            "the Metal visited set needs 2^{MIN_SLOTS_LOG2} to 2^{MAX_SLOTS_LOG2} slots, not 2^{} to 2^{}",
            opts.slots_log2, opts.max_slots_log2
        ))));
    }
    warpspec_gpu::bfs::check_frontier(
        "Metal",
        (opts.frontier, opts.max_frontier),
        Some(MAX_FRONTIER),
    )
    .map_err(eyre::Report::new)?;
    let n_init = model.init_states() as u64;
    if n_init > opts.max_frontier {
        return Err(eyre::Report::new(warpspec_gpu::CapacityLimit::new(
            warpspec_gpu::CapacityKind::FrontierOverflow,
            "frontier smaller than Init",
        )));
    }

    let gpu = Gpu::new().map_err(|e| eyre::Report::new(SearchError::Device(e.to_string())))?;
    let t_compile = Instant::now();
    let lib = gpu.compile_cached(&model.source(), model.pipeline_cache())?;
    let kernel = |name: &str| gpu.kernel(&lib, name);
    let seed = kernel("ws_seed")?;
    let seed_ordered = kernel("ws_seed_ordered")?;
    let expand = kernel("ws_expand")?;
    let expand_sym = kernel("ws_expand_sym")?;
    let sym_commit = kernel("ws_sym_commit")?;
    let step = kernel("ws_step")?;
    let zero = kernel("ws_zero")?;
    let rehash = kernel("ws_rehash")?;
    let compile_s = t_compile.elapsed().as_secs_f64();
    let group = opts.group.min(expand.max_threads()).min(seed.max_threads());
    let group_u32 = NonZeroU32::try_from(group)
        .map_err(|e| eyre::Report::new(SearchError::Load(e.to_string())))?;

    // a dense bitmap is a fixed table of 2^k slots, 2^(k+6) bits, which no state the model
    // reaches fills; the table's smallest size may hold more bits than the model's keys
    let dense =
        warpspec_gpu::dense::plain_key(model.meta(), opts.dense, 8u64 << opts.max_slots_log2);
    let (slots_log2, max_slots_log2) = match dense {
        Some(key) => {
            let k = key.bits().saturating_sub(6).max(MIN_SLOTS_LOG2);
            (k, k)
        }
        None => (opts.slots_log2, opts.max_slots_log2),
    };
    let t_setup = Instant::now();
    let dev = MetalBfs {
        gpu: &gpu,
        lib: &lib,
        seed,
        seed_ordered,
        expand,
        expand_sym,
        sym_commit,
        step,
        zero,
        rehash,
        words: model.meta().words,
        group,
        group_u32,
        deadlock: model.meta().check_deadlock,
        dense: dense.is_some(),
        max_table_bytes: gpu.max_buffer(),
    };
    let cfg = PlainConfig {
        slots: 1u64 << slots_log2,
        max_slots: 1u64 << max_slots_log2,
        frontier: opts.frontier,
        max_frontier: opts.max_frontier,
        batch: opts.batch,
        grow_load: opts.grow_load,
        // k + 2 <= 26 <=> k <= 24 <=> slots < 1 << 25
        fourfold_below: 1 << 25,
        max_in_flight: 2,
        progress_every: PROGRESS_EVERY,
        levels: opts.levels,
        progress: opts.progress,
        log2_grows: true,
        log_post_level: true,
    };
    let plain = run_plain(&dev, model.meta(), &cfg, t_setup);
    drop(dev);
    // written back before the outcome returns, so a later run of the same program loads it
    let archive = lib.finish();
    Ok(Searched {
        plain: plain?,
        compile_s,
        archive,
        dense,
        group,
    })
}

/// Why a Metal search or tracer gave no outcome, typed by the error it raised: a stop already
/// typed, a typed capacity stop, MSL or a pipeline Metal refused (`ws_init_eval`'s too), a
/// buffer that did not fit, the model's Init evidence or checks, else the driver
pub(crate) fn search_error(e: eyre::Report) -> SearchError {
    let e = match e.downcast::<SearchError>() {
        Ok(s) => return s,
        Err(e) => e,
    };
    let e = match e.downcast::<CompileError>() {
        Ok(c) => return SearchError::Load(c.0),
        Err(e) => e,
    };
    let e = match e.downcast::<warpspec_gpu::CapacityLimit>() {
        Ok(c) => {
            return SearchError::CapacityLimit {
                kind: c.kind,
                message: c.message,
            };
        }
        Err(e) => e,
    };
    let e = match e.downcast::<AllocError>() {
        Ok(a) => return SearchError::Capacity(a.0),
        Err(e) => e,
    };
    let e = match e.downcast::<InitError>() {
        Ok(i) => return SearchError::Init(i),
        Err(e) => e,
    };
    let e = match e.downcast::<warpspec_gpu::trace::OrderedRecordError>() {
        Ok(r) => return SearchError::OrderedRecord(r),
        Err(e) => e,
    };
    match e.downcast::<ChecksRefusal>() {
        Ok(r) => SearchError::Checks(r),
        Err(e) => SearchError::Stopped(format!("{e:#}")),
    }
}

#[cfg(test)]
mod tests {
    use eyre::eyre;
    use warpspec_gpu::bfs::BfsDevice;

    use super::*;
    use crate::ModelMeta;
    use crate::bfs::args::{CTL_DEPTH, CTL_STOPPED, Stats, StepArgs};
    use crate::runtime::{Arg, Library};
    use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_TABLE_FULL};

    /// State 0 has no successor and every other state steps to the next; no invariant fails
    const STEPPER: &str = "
constant uint PRUNED_PROPERTY = 0u;
constant uint PRUNED_TRUNCATED = 0u;

template <typename S>
uint successors(thread const State& st, thread S& sink) {
    if (st[0] == 0) {
        return 0;
    }
    sink.generated();
    State t;
    t[0] = st[0] + 1;
    sink.emit(t);
    return 1;
}

uint invariants_hold(thread const State& st) { return 0; }

bool fingerprint(thread const State& st, thread ulong& key) {
    key = (st[0] + 1) * 0x9e3779b97f4a7c15ul;
    return true;
}
";

    fn stepper() -> Model {
        Model::raw_for_test(
            ModelMeta {
                dropped_checks: false,
                name: "stepper".into(),
                words: 1,
                init: vec![1],
                init_generated: 1,
                check_deadlock: true,
                invariant_names: Vec::new(),
                inv_eval_error: 1 << 30,
                inv_overflow: 1 << 29,
                liveness: None,
                runtime: None,
                uses_intern: false,
                invariant_failed: false,
                pruned: Default::default(),
                init_at: Vec::new(),
                tlc_action_ids: Vec::new(),
                cursor_words: 1,
                symmetry: false,
                view: false,
                view_init_error: false,
                inv_one_code: false,
                dense_key_bits: 0,
                int_bits: 64,
            },
            STEPPER.to_string(),
        )
    }

    #[test]
    fn metal_depth_limit_stops_indirect_dispatch_without_wrapping() {
        let gpu = Gpu::new().unwrap();
        let lib = gpu.compile(&stepper().source()).unwrap();
        let step = gpu.kernel(&lib, "ws_step").unwrap();
        let next = gpu.buffer(4, "next").unwrap();
        let stats = gpu.buffer(STATS_WORDS * 4, "stats").unwrap();
        let ctl = gpu.buffer(CTL_WORDS * 4, "control").unwrap();
        let grid = gpu.buffer(12, "grid").unwrap();
        let args = StepArgs {
            grow_at: u64::MAX,
            front_at: u64::MAX,
            group: 1,
            pad: 0,
        };
        for depth in [u32::MAX - 1, u32::MAX] {
            // SAFETY: each buffer is idle and holds the indicated number of words
            unsafe {
                next.slice_mut::<u32>(1)[0] = 1;
                let control = ctl.slice_mut::<u32>(CTL_WORDS);
                control[CTL_STOPPED] = 0;
                control[CTL_DEPTH] = depth;
                grid.slice_mut::<u32>(3)[0] = 1;
            }
            let mut batch = gpu.batch().unwrap();
            batch.dispatch(
                &step,
                &[
                    Arg::Buf(&next),
                    Arg::Buf(&stats),
                    Arg::Buf(&ctl),
                    Arg::Buf(&grid),
                    Arg::Bytes(bytes_of(&args)),
                ],
                1,
                NonZeroUsize::MIN,
            );
            batch.finish().unwrap();
            // SAFETY: finish completed all writes to the control and grid buffers
            unsafe {
                let control = ctl.slice::<u32>(CTL_WORDS);
                assert_eq!(control[CTL_DEPTH], u32::MAX);
                assert_ne!(control[CTL_STOPPED], 0);
                assert_eq!(grid.slice::<u32>(3)[0], 0);
            }
        }
    }

    /// `ws_step` builds its pipeline and pauses exactly when the added counter, compared in
    /// its two 32-bit halves, reaches `grow_at`
    ///
    /// Apple's shader compiler cannot legalize a 64-bit value combined from two adjacent
    /// atomic loads, which failed the whole `ws_step` pipeline at creation
    #[test]
    fn metal_ws_step_builds_and_pauses_across_the_32_bit_boundary() {
        let gpu = Gpu::new().unwrap();
        let lib = gpu.compile(&stepper().source()).unwrap();
        let step = gpu.kernel(&lib, "ws_step").unwrap();
        let next = gpu.buffer(4, "next").unwrap();
        let stats = gpu.buffer(STATS_WORDS * 4, "stats").unwrap();
        let ctl = gpu.buffer(CTL_WORDS * 4, "control").unwrap();
        let grid = gpu.buffer(12, "grid").unwrap();
        // added in (lo, hi) words, and the pause threshold it is compared against
        for (added, grow_at, pauses) in [
            (0u64, 0u64, true),
            (0xffff_ffff, 0x1_0000_0000, false),
            (0x1_0000_0000, 0x1_0000_0000, true),
            (0x1_0000_0001, 0x1_0000_0000, true),
            (0x2_0000_0000, 0x1_ffff_ffff, true),
            (0x1_ffff_ffff, 0x2_0000_0000, false),
            (u64::MAX, u64::MAX, true),
        ] {
            let args = StepArgs {
                grow_at,
                front_at: u64::MAX,
                group: 1,
                pad: 0,
            };
            // SAFETY: each buffer is idle and holds the indicated number of words
            unsafe {
                next.slice_mut::<u32>(1)[0] = 1;
                let st = stats.slice_mut::<u32>(STATS_WORDS);
                st[4] = added as u32;
                st[5] = (added >> 32) as u32;
                let control = ctl.slice_mut::<u32>(CTL_WORDS);
                control[CTL_STOPPED] = 0;
                grid.slice_mut::<u32>(3)[0] = 1;
            }
            let mut batch = gpu.batch().unwrap();
            batch.dispatch(
                &step,
                &[
                    Arg::Buf(&next),
                    Arg::Buf(&stats),
                    Arg::Buf(&ctl),
                    Arg::Buf(&grid),
                    Arg::Bytes(bytes_of(&args)),
                ],
                1,
                NonZeroUsize::MIN,
            );
            batch.finish().unwrap();
            // SAFETY: finish completed all writes to the control and grid buffers
            unsafe {
                let control = ctl.slice::<u32>(CTL_WORDS);
                assert_eq!(
                    control[CTL_STOPPED] != 0,
                    pauses,
                    "added {added:#x}, grow_at {grow_at:#x}"
                );
                assert_eq!(grid.slice::<u32>(3)[0], u32::from(!pauses));
            }
        }
    }

    fn expand_after(gpu: &Gpu, lib: &crate::runtime::Library, err: u32) -> (Stats, u32, usize) {
        let k = MIN_SLOTS_LOG2;
        let kernel = gpu.kernel(lib, "ws_expand").expect("ws_expand");
        let cur = gpu.buffer(16, "cur").expect("cur");
        let next = gpu.buffer(16, "next").expect("next");
        let next_len = gpu.buffer(4, "next length").expect("next length");
        let table = gpu.buffer(8 << k, "table").expect("table");
        let stats = gpu.buffer(STATS_WORDS * 4, "stats").expect("stats");
        let ctl = gpu.buffer(CTL_WORDS * 4, "ctl").expect("ctl");
        // SAFETY: nothing is queued, and each slice fits its buffer
        unsafe {
            cur.slice_mut::<u64>(2).copy_from_slice(&[5, 0]);
            stats.slice_mut::<u32>(STATS_WORDS)[6] = err;
            ctl.slice_mut::<u32>(CTL_WORDS)[CTL_N] = 2;
        }
        let args = Args {
            n: 2,
            next_cap: 2,
            k,
            deadlock: 1,
            dense: 0,
            pad: 0,
        };
        let mut b = gpu.batch().expect("batch");
        b.dispatch(
            &kernel,
            &[
                Arg::Buf(&cur),
                Arg::Buf(&next),
                Arg::Buf(&next_len),
                Arg::Buf(&table),
                Arg::Buf(&stats),
                Arg::Bytes(args.bytes()),
                Arg::Buf(&ctl),
            ],
            2,
            NonZeroUsize::new(32).unwrap(),
        );
        b.finish().expect("expand");
        // SAFETY: the command buffer finished
        let (len, used) = unsafe {
            (
                next_len.slice::<u32>(1)[0],
                table
                    .slice::<u32>(2 << k)
                    .iter()
                    .filter(|&&w| w != 0)
                    .count(),
            )
        };
        (read_stats(&stats), len, used)
    }

    /// Every failure a Metal search or tracer raises settles by its typed source, so a
    /// pipeline Metal refuses, `ws_init_eval`'s too, is a load stop and never a driver stop
    #[test]
    fn a_failure_settles_by_its_typed_source() {
        let typed = |e: eyre::Report| match search_error(e) {
            SearchError::Load(m) => format!("load: {m}"),
            SearchError::Capacity(m) => format!("capacity: {m}"),
            SearchError::CapacityLimit { kind, message } => format!("{kind:?}: {message}"),
            SearchError::Device(m) => format!("device: {m}"),
            SearchError::Stopped(m) => format!("stopped: {m}"),
            other => format!("{other:?}"),
        };
        let refused = "pipeline for ws_init_eval: refused";
        assert_eq!(
            typed(eyre::Report::new(CompileError(refused.into()))),
            format!("load: {refused}")
        );
        assert_eq!(
            typed(eyre::Report::new(AllocError("Init's states".into()))),
            "capacity: Init's states"
        );
        assert_eq!(
            typed(eyre::Report::new(warpspec_gpu::CapacityLimit::new(
                warpspec_gpu::CapacityKind::FrontierOverflow,
                "frontier smaller than Init",
            ))),
            "FrontierOverflow: frontier smaller than Init"
        );
        assert_eq!(
            typed(eyre::Report::new(SearchError::Device("no GPU".into()))),
            "device: no GPU"
        );
        assert_eq!(typed(eyre!("lost the device")), "stopped: lost the device");
        // the trace walk's records keep their typed error, as CUDA's tracer does
        let record = warpspec_gpu::trace::OrderedRecordError::Copy { at: 3 };
        assert!(matches!(
            search_error(eyre::Report::new(record)),
            SearchError::OrderedRecord(r) if r == record
        ));
    }

    #[test]
    fn invalid_frontier_bounds_take_precedence_over_init_overflow() {
        let zero = Options::fixed(MIN_SLOTS_LOG2, 0);
        assert_eq!(zero.group.get(), 256);
        assert!(matches!(
            search(&stepper(), &zero),
            Err(SearchError::Capacity(_))
        ));
        let mut opts = Options::fixed(MIN_SLOTS_LOG2, 1);
        opts.max_frontier = 0;
        assert!(matches!(
            search(&stepper(), &opts),
            Err(SearchError::Capacity(_))
        ));
    }

    /// MSL Metal will not compile stays a `CompileError` callers of `run` and
    /// `Tracer::with_run` can downcast, and a load stop for the device boundary
    #[test]
    fn msl_metal_refuses_stays_a_typed_compile_error() {
        let broken = Model::raw_for_test(stepper().meta().clone(), "not MSL".to_string());
        let opts = Options::fixed(MIN_SLOTS_LOG2, 64);
        let Err(err) = run(&broken, &opts) else {
            panic!("a search of MSL Metal refuses");
        };
        assert!(err.downcast_ref::<CompileError>().is_some(), "{err:#}");
        assert!(
            matches!(search(&broken, &opts), Err(SearchError::Load(_))),
            "a load stop"
        );
        let Err(err) = crate::trace::Tracer::with_run(&broken, crate::trace::MAX_RUN) else {
            panic!("trace kernels of MSL Metal refuses");
        };
        assert!(err.downcast_ref::<CompileError>().is_some(), "{err:#}");
        assert!(
            matches!(
                crate::trace::Tracer::open(&broken, crate::trace::MAX_RUN),
                Err(SearchError::Load(_))
            ),
            "a load stop"
        );
    }

    #[test]
    fn a_model_that_left_out_a_check_never_reaches_the_search() {
        let mut m = stepper();
        m.meta_mut_for_test().dropped_checks = true;
        let Err(err) = run(&m, &Options::fixed(MIN_SLOTS_LOG2, 64)) else {
            panic!("a verdict search of a probe's model");
        };
        assert_eq!(
            err.to_string(),
            "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
        );
    }

    #[test]
    fn a_model_that_leaves_out_a_check_never_reaches_sim_trace_or_liveness() {
        let mut dropped = stepper();
        dropped.meta_mut_for_test().dropped_checks = true;
        let mut skipped = stepper();
        skipped.meta_mut_for_test().pruned = warpspec_lir::meta::Pruned::Skipped;
        for (m, why) in [
            (
                dropped,
                "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it",
            ),
            (
                skipped,
                "the model's kernels skip the checks TLC makes on the states its CONSTRAINT or ACTION_CONSTRAINT prunes; generate it again with this warpspec",
            ),
        ] {
            let Err(err) = crate::sim::Simulator::new(&m, crate::StepRule::Successor) else {
                panic!("a simulation of a model without its checks");
            };
            assert_eq!(err.to_string(), why);
            let Err(err) = crate::trace::Tracer::new(&m) else {
                panic!("a trace of a model without its checks");
            };
            assert_eq!(err.to_string(), why);
            let live_opts = crate::live::Options {
                slots_log2: MIN_SLOTS_LOG2,
                states: 1,
                edges: 1,
                group: NonZeroUsize::new(64).unwrap(),
            };
            let Err(err) = crate::live::run(&m, &live_opts) else {
                panic!("liveness on a model without its checks");
            };
            assert_eq!(err.to_string(), why);
        }
    }

    /// A successor whose fingerprint traps has no key to look up, so every Metal pass that
    /// fingerprints stops at it and none takes it for a repeat of Init's state
    #[test]
    fn metal_stops_at_a_successor_whose_fingerprint_traps() {
        use warpspec_gpu::live::Verdict;
        use warpspec_trace::{Candidate, OrderedEnd, Target, reconstruct, reconstruct_ordered};

        let model = crate::test_support::trapped_key(false);
        let group = crate::DEFAULT_GROUP;
        let exact = run(&model, &Options::fixed(MIN_SLOTS_LOG2, 64)).expect("the exact search");
        let compact = crate::compact::Options {
            buckets: 1000,
            level_slots_log2: MIN_SLOTS_LOG2,
            chunk: 1,
            cands: 64,
            group,
            levels: false,
            spill: None,
        };
        let compact = crate::compact::run(&model, &compact).expect("the compact search");
        for (search, stop) in [("exact", exact.stop), ("compact", compact.stop)] {
            let stop = stop.unwrap_or_else(|| panic!("the {search} search passed"));
            assert_eq!(stop.err, warpspec_abi::ERR_ENCODING, "{search}");
        }
        assert_eq!(exact.totals.distinct, 1);
        // a stopped compact search reports no totals
        assert_eq!(compact.totals, Totals::default());

        let live = crate::live::Options {
            slots_log2: MIN_SLOTS_LOG2,
            states: 2,
            edges: 1,
            group,
        };
        let live = crate::live::run(&crate::test_support::trapped_key(true), &live)
            .expect("the liveness pass");
        let Verdict::Stopped(stop) = live.verdict else {
            panic!("the liveness pass answered {:?}", live.verdict);
        };
        assert_eq!(stop.err, warpspec_abi::ERR_ENCODING);

        let mut tracer = crate::trace::Tracer::new(&model).expect("the trace kernels");
        let shown = reconstruct(&mut tracer, Target::Invariant(1), 100);
        assert!(matches!(
            shown,
            Err(warpspec_trace::search::Error::Evidence(_))
        ));
        let path = reconstruct_ordered(&mut tracer, 100).expect("the ordered replay");
        assert_eq!(path.end, OrderedEnd::Successor);
        let results: Vec<_> = path.edges().map(|e| e.result.clone()).collect();
        assert_eq!(results, [Candidate::Trapped(vec![1])]);
    }

    #[test]
    fn a_full_metal_table_still_reports_a_deadlock() {
        let gpu = Gpu::new().expect("a Metal device");
        let lib = gpu.compile(&stepper().source()).expect("compile");

        let (st, len, used) = expand_after(&gpu, &lib, 0);
        assert_eq!(st.err, ERR_DEADLOCK);
        assert_eq!((st.gen_all, st.gen_in, st.added), (1, 1, 1));
        assert_eq!((len, used), (1, 2));

        let (st, len, used) = expand_after(&gpu, &lib, ERR_TABLE_FULL as u32);
        assert_eq!(st.err, ERR_TABLE_FULL | ERR_DEADLOCK);
        assert_eq!((st.gen_all, st.gen_in, st.added), (1, 1, 0));
        assert_eq!((len, used), (0, 0));
    }

    /// Finite 16-state counter `0 -> 1 -> ... -> 15 -> 0` for table-growth fallback tests
    const RING16: &str = "
constant uint PRUNED_PROPERTY = 0u;
constant uint PRUNED_TRUNCATED = 0u;

template <typename S>
uint successors(thread const State& st, thread S& sink) {
    sink.generated();
    State t;
    t[0] = (st[0] + 1) % 16;
    sink.emit(t);
    return 1;
}

uint invariants_hold(thread const State& st) { return 0; }

bool fingerprint(thread const State& st, thread ulong& key) {
    key = (st[0] + 1) * 0x9e3779b97f4a7c15ul;
    return true;
}
";

    fn ring16() -> Model {
        let mut meta = stepper().meta().clone();
        meta.name = "ring16".into();
        meta.init = vec![0];
        meta.check_deadlock = false;
        Model::raw_for_test(meta, RING16.to_string())
    }

    fn make_metal_bfs<'g>(
        gpu: &'g Gpu,
        lib: &'g Library,
        meta: &ModelMeta,
        max_table_bytes: usize,
    ) -> MetalBfs<'g> {
        let kernel = |name: &str| gpu.kernel(lib, name).expect(name);
        let seed = kernel("ws_seed");
        let expand = kernel("ws_expand");
        let group = crate::DEFAULT_GROUP
            .min(expand.max_threads())
            .min(seed.max_threads());
        MetalBfs {
            gpu,
            lib,
            seed,
            seed_ordered: kernel("ws_seed_ordered"),
            expand,
            expand_sym: kernel("ws_expand_sym"),
            sym_commit: kernel("ws_sym_commit"),
            step: kernel("ws_step"),
            zero: kernel("ws_zero"),
            rehash: kernel("ws_rehash"),
            words: meta.words,
            group,
            group_u32: NonZeroU32::try_from(group).unwrap(),
            deadlock: meta.check_deadlock,
            dense: false,
            max_table_bytes,
        }
    }

    /// When no larger table fits, `grow_table` returns `Ok(None)` without failing or corrupting
    /// the existing table; when 4x exceeds capacity and 2x fits, it steps down cleanly to 2x;
    /// and `run_plain` caps `max_slots` and finishes with exact counts in both cases
    #[test]
    fn metal_grow_table_falls_back_on_capacity_and_steps_down_from_4x_to_2x() {
        let gpu = Gpu::new().expect("a Metal device");
        let model = ring16();
        let meta = model.meta();
        let lib = gpu.compile(&model.source()).expect("compile");
        let k0 = MIN_SLOTS_LOG2;
        let slots0 = 1u64 << k0;
        let bytes0 = usize::try_from(8u64 << k0).unwrap();

        // 1. Direct grow_table: no larger size fits -> Ok(None), table stays bit-for-bit intact
        let mut dev = make_metal_bfs(&gpu, &lib, meta, bytes0);
        let mut state = dev.init_state(slots0, 64, meta).unwrap();
        let cb = dev
            .submit_batch(&state, 0, 4, 1, false, u64::MAX, u64::MAX)
            .unwrap();
        dev.wait_batch(cb).unwrap();
        let st = dev.read_stats(&state).unwrap();
        assert_eq!(st.added, 4);
        // SAFETY: batch completed and no commands are queued on `state.table`
        let before = unsafe { state.table.slice::<u32>(2 << k0).to_vec() };
        assert!(before.iter().any(|&w| w != 0));

        assert!(
            dev.grow_table(&mut state, slots0 * 4, st.added)
                .unwrap()
                .is_none()
        );
        assert_eq!(state.k, k0);
        // SAFETY: grow_table did not touch `state.table` and nothing is queued
        let after = unsafe { state.table.slice::<u32>(2 << k0).to_vec() };
        assert_eq!(after, before);

        // 2. Direct grow_table: 4x exceeds capacity, 2x fits -> steps down to 2x and moves all keys
        dev.max_table_bytes = bytes0 * 2;
        let grown = dev
            .grow_table(&mut state, slots0 * 4, st.added)
            .unwrap()
            .expect("2x table should fit after 4x exceeds capacity");
        assert_eq!(grown.0, slots0 * 2);
        assert_eq!(state.k, k0 + 1);
        // SAFETY: rehash completed and nothing is queued on the grown table
        let nonempty = unsafe {
            state
                .table
                .slice::<u32>(2 << (k0 + 1))
                .as_chunks::<2>()
                .0
                .iter()
                .filter(|pair| pair[0] != 0)
                .count()
        };
        assert_eq!(nonempty as u64, st.added);

        // 3. End-to-end run_plain: proactive growth hits capacity -> caps max_slots and finishes
        let base_cfg = PlainConfig {
            slots: slots0,
            max_slots: slots0 * 4,
            frontier: 64,
            max_frontier: 64,
            batch: 1,
            // force proactive table growth as soon as at least 1 state is added
            grow_load: 1e-9,
            fourfold_below: 1 << 25,
            max_in_flight: 2,
            progress_every: PROGRESS_EVERY,
            levels: false,
            progress: None,
            log2_grows: true,
            log_post_level: true,
        };
        dev.max_table_bytes = bytes0;
        let capped = run_plain(&dev, meta, &base_cfg, Instant::now()).unwrap();
        assert_eq!(capped.stop, None);
        assert_eq!(
            (
                capped.totals.gen_all,
                capped.totals.distinct,
                capped.totals.depth
            ),
            (17, 16, 16)
        );
        assert_eq!(capped.slots, slots0);
        assert!(capped.table_grows.is_empty(), "{:?}", capped.table_grows);

        // 4. End-to-end run_plain: 4x exceeds capacity, 2x fits -> grows once to 2x and finishes
        dev.max_table_bytes = bytes0 * 2;
        let stepped = run_plain(&dev, meta, &base_cfg, Instant::now()).unwrap();
        assert_eq!(stepped.stop, None);
        assert_eq!(
            (
                stepped.totals.gen_all,
                stepped.totals.distinct,
                stepped.totals.depth
            ),
            (17, 16, 16)
        );
        assert_eq!(stepped.slots, slots0 * 2);
        assert_eq!(stepped.table_grows.len(), 1, "{:?}", stepped.table_grows);
        assert_eq!(stepped.table_grows[0][0], serde_json::json!(k0));
        assert_eq!(stepped.table_grows[0][1], serde_json::json!(k0 + 1));
    }
}
