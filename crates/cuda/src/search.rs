//! The breadth-first search on NVIDIA GPUs: thin CUDA driver adapter over `warpspec-gpu`'s
//! shared plain BFS, device-resident `--compact`, and `--spill` orchestration.

mod compact;
mod kernels;
mod plain;

use std::path::PathBuf;
use std::time::Instant;

use serde_json::{Value, json};
use warpspec_gpu::bfs::PlainOutcome;
use warpspec_gpu::checks_pruned;
use warpspec_lir::meta::ViewMode;

use crate::Stop;
use crate::compile::Kernels;
use crate::driver::{Device, Driver, DriverError, Function};
use compact::compact;
pub(crate) use kernels::{Commit, Gpu, Level, SymTable};
use plain::{plain, summarize};

pub use warpspec_gpu::abi::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
};
pub use warpspec_gpu::bfs::{BATCH, MAX_SLOTS, check_frontier, first_fit, growth_sizes};
pub use warpspec_gpu::{Progress, SearchError, Totals};

/// How to search, from the check's flags
#[derive(Clone, Debug)]
pub struct Options {
    /// The CUDA device to search on, numbered as the driver numbers them after
    /// CUDA_VISIBLE_DEVICES
    pub device: usize,
    /// Fingerprint table slots: the visited set, or with `compact` the level's table. The
    /// plain search's first table when `max_slots` is larger
    pub slots: u64,
    /// The most slots the plain search's table grows to; equal to `slots`, a fixed table
    pub max_slots: u64,
    /// States a frontier buffer holds, the plain search's first when `max_frontier` is
    /// larger
    pub frontier: u64,
    /// The most states the plain search's frontiers grow to; equal to `frontier`, fixed
    pub max_frontier: u64,
    /// Levels the plain search queues between reads of its control words
    pub batch: u32,
    /// Report a state with no successor as a deadlock: the cfg's CHECK_DEADLOCK, unless
    /// `--no-deadlock` turns it off
    pub deadlock: bool,
    /// Whether `--frontier` left the frontier free, so the search starts it no larger than
    /// two frontiers of the model's states fit in the device's memory beside the table
    /// (`ModelMeta::default_frontier`)
    pub fit_frontier: bool,
    /// Buckets of the compact visited set
    pub compact: Option<u64>,
    /// The spill tier behind the compact set
    pub spill: Option<SpillConfig>,
    /// Host threads the spill tier sorts and decodes with
    pub threads: usize,
    /// Per-level timings on stderr and in the report
    pub levels: bool,
    /// Called as each level starts with the depth, the states generated and distinct so far,
    /// and the states the level expands, for the live progress a long run shows; the plain
    /// search calls it once a batch, for the level the next batch starts with
    pub progress: Option<Progress>,
    /// Whether the plain search may keep a dense bitmap for a model whose one word is its own
    /// key ([`warpspec_gpu::dense::plain_key`]); `--no-dense-bitmap` keeps the table
    pub dense: bool,
}

/// `--spill` and the host memory it may fill before it writes files
#[derive(Clone, Debug)]
pub struct SpillConfig {
    pub dir: PathBuf,
    pub ram: u64,
}

/// A search that ran: its counts, or the error bits it stopped on
#[derive(Clone, Debug)]
pub struct Searched {
    pub totals: Totals,
    /// Why the search stopped early, if it did
    pub stop: Option<Stop>,
    /// The GPU's name
    pub device: String,
    /// Seconds loading the kernels and allocating
    pub setup_s: f64,
    /// Seconds searching
    pub seconds: f64,
    /// The search's own report: levels, compact set and spill tier
    pub extra: Value,
}

pub(crate) type R<T> = Result<T, SearchError>;

pub(crate) fn drv_err(e: DriverError) -> SearchError {
    if e.is_out_of_memory() {
        SearchError::Capacity(format!("the GPU has too little memory for the search: {e}"))
    } else {
        SearchError::Stopped(format!("CUDA: {e}"))
    }
}

/// Keep the loaded module alive through each function looked up on this device.
pub(crate) fn load_functions(
    kernels: &Kernels,
    ordinal: usize,
) -> R<(Device, impl Fn(&str) -> R<Function> + use<>)> {
    let drv = Driver::load().map_err(|e| SearchError::Device(e.to_string()))?;
    let dev = drv
        .device(ordinal)
        .map_err(|e| SearchError::Device(e.to_string()))?;
    let module = kernels
        .load(&dev)
        .map_err(|e| SearchError::Load(e.to_string()))?;
    let f = move |name: &str| {
        module
            .function(name)
            .map_err(|e| SearchError::Load(e.to_string()))
    };
    Ok((dev, f))
}

/// Searches the model `kernels` were compiled from with them, on CUDA device `opts.device`.
pub fn run(kernels: &Kernels, opts: &Options) -> R<Searched> {
    let model = kernels.model();
    if opts.compact.is_some() || opts.spill.is_some() {
        model
            .meta()
            .refuse_under_view(ViewMode::Compact)
            .map_err(|why| SearchError::Stopped(why.into()))?;
    }
    if let Some(nb) = opts.compact {
        warpspec_gpu::compact::validate_buckets(nb)?;
    }
    let (gpu, frontier, t_setup) = prepare(kernels, opts)?;
    let device = gpu.dev.name().to_string();
    let mut searched = match (opts.compact, &opts.spill) {
        (None, None) => {
            let (out, dense) = plain(model, &gpu, opts, frontier, t_setup)?;
            Ok(summarize(out, dense))
        }
        (Some(nb), None) => compact(model, &gpu, opts, frontier, nb, t_setup),
        (Some(nb), Some(cfg)) => {
            crate::spill::run(model, gpu, opts, frontier, (nb, cfg), t_setup, device)
        }
        (None, Some(_)) => Err(SearchError::Stopped(
            "--spill keeps the hot tier of the visited set in the compact set; it needs --compact"
                .into(),
        )),
    }?;
    if searched.extra.get("frontier").is_none() {
        searched.extra["frontier"] = json!(frontier);
    }
    Ok(searched)
}

/// Run plain BFS and preserve all evidence for verdict settlement
pub fn verdict(kernels: &Kernels, opts: &Options) -> R<PlainOutcome> {
    if opts.compact.is_some()
        || opts.spill.is_some()
        || opts.deadlock != kernels.model().meta().check_deadlock
    {
        return Err(SearchError::Stopped(
            "CUDA verdict requires plain BFS with the model's deadlock setting".into(),
        ));
    }
    let (gpu, frontier, start) = prepare(kernels, opts)?;
    plain(kernels.model(), &gpu, opts, frontier, start).map(|(out, _)| out)
}

fn prepare(kernels: &Kernels, opts: &Options) -> R<(Gpu, u64, Instant)> {
    let model = kernels.model();
    if opts.slots == 0 || opts.max_slots < opts.slots || opts.max_slots > MAX_SLOTS {
        return Err(SearchError::Capacity(format!(
            "the CUDA visited set needs 1 to {MAX_SLOTS} slots, not {} to {}",
            opts.slots, opts.max_slots
        )));
    }
    check_frontier("CUDA", (opts.frontier, opts.max_frontier), None)?;
    if kernels.program() != crate::Program::Search {
        return Err(SearchError::Load(
            "the search needs the search kernels, not the simulation's".into(),
        ));
    }
    checks_pruned(model.meta())?;
    let t_setup = Instant::now();
    let gpu = Gpu::open(kernels, opts)?;
    let budget = (gpu.dev.total_mem() as u64).saturating_sub(opts.slots.saturating_mul(8)) / 2;
    let frontier = if opts.fit_frontier {
        opts.frontier.min(model.meta().default_frontier(budget))
    } else {
        opts.frontier
    };
    Ok((gpu, frontier, t_setup))
}

/// The search's result, with `extra` and the per-level timings
pub(crate) fn finish(
    totals: Totals,
    stop: Option<Stop>,
    device: String,
    setup_s: f64,
    start: Instant,
    per_level: Vec<Value>,
    mut extra: Value,
) -> Searched {
    let seconds = start.elapsed().as_secs_f64();
    extra["levels"] = json!(per_level);
    Searched {
        totals,
        stop,
        device,
        setup_s,
        seconds,
        extra,
    }
}

#[cfg(test)]
mod tests {
    use warpspec_ptx::abi::{CTL_WORDS, STOP_DONE, STOP_PAUSE};

    use super::*;
    use crate::compile::test_support::unloaded;
    use crate::sim::Simulator;
    use crate::{Model, ModelMeta};
    use warpspec_gpu::abi::{
        ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
    };
    use warpspec_ptx::abi::{
        CTL_DEPTH, CTL_N, CTL_SNAP, CTL_STOPPED, CTL_WIDEST, FLAG_CSET, FLAG_DEADLOCK,
        FLAG_DEFER_INV,
    };

    fn metadata() -> ModelMeta {
        ModelMeta::parse(json!({
            "name": "M", "words": 1, "init": [0], "init_generated": 1,
            "check_deadlock": false, "invariant_names": [],
            "inv_eval_error": 1u32 << 31, "inv_overflow": 1u32 << 30, "liveness": null,
            "symmetry": false,
        }))
        .expect("metadata")
    }

    fn options() -> Options {
        Options {
            device: 0,
            slots: 16,
            max_slots: 16,
            frontier: 8,
            max_frontier: 8,
            batch: 4,
            deadlock: false,
            fit_frontier: false,
            compact: None,
            spill: None,
            threads: 1,
            levels: false,
            progress: None,
            dense: false,
        }
    }

    /// Frontier sizes no search can start with are a capacity stop before any device opens, as
    /// Metal's `invalid_frontier_bounds_take_precedence_over_init_overflow` holds it to
    #[test]
    fn invalid_frontier_bounds_stop_before_a_cuda_device_opens() {
        let kernels = unloaded(
            Model::raw_for_test(metadata(), String::new()),
            crate::Program::Search,
        );
        for (frontier, max_frontier) in [(0, 8), (0, 0), (1, 0), (8, 4)] {
            let opts = Options {
                frontier,
                max_frontier,
                ..options()
            };
            for stop in [run(&kernels, &opts).err(), verdict(&kernels, &opts).err()] {
                let Some(SearchError::Capacity(why)) = stop else {
                    panic!("{frontier} to {max_frontier}: {stop:?}");
                };
                assert_eq!(
                    why,
                    format!(
                        "the CUDA frontier holds at least 1 state, so it cannot start at {frontier} and grow to {max_frontier}"
                    )
                );
            }
        }
    }

    /// A probe's model that left out a check: no CUDA search or simulation runs it, which
    /// each refuses before it opens a device
    #[test]
    fn a_model_that_left_out_a_check_never_reaches_a_cuda_device() {
        let mut meta = metadata();
        meta.dropped_checks = true;
        let model = || Model::raw_for_test(meta.clone(), String::new());
        let opts = options();
        assert!(matches!(
            run(&unloaded(model(), crate::Program::Search), &opts),
            Err(SearchError::Checks(
                warpspec_gpu::ChecksRefusal::DroppedChecks
            ))
        ));
        assert!(matches!(
            Simulator::open(
                &unloaded(
                    model(),
                    crate::Program::Simulate(crate::StepRule::Successor)
                ),
                0
            ),
            Err(SearchError::Checks(
                warpspec_gpu::ChecksRefusal::DroppedChecks
            ))
        ));
        assert!(matches!(
            crate::trace::Tracer::open(&unloaded(model(), crate::Program::Search), 0),
            Err(SearchError::Checks(
                warpspec_gpu::ChecksRefusal::DroppedChecks
            ))
        ));
        let skipped = Model::raw_for_test(
            ModelMeta {
                dropped_checks: false,
                pruned: warpspec_lir::meta::Pruned::Skipped,
                ..meta.clone()
            },
            String::new(),
        );
        assert!(matches!(
            Simulator::open(
                &unloaded(
                    skipped.clone(),
                    crate::Program::Simulate(crate::StepRule::Successor)
                ),
                0
            ),
            Err(SearchError::Checks(
                warpspec_gpu::ChecksRefusal::SkippedPruned
            ))
        ));
        assert!(matches!(
            crate::trace::Tracer::open(&unloaded(skipped, crate::Program::Search), 0),
            Err(SearchError::Checks(
                warpspec_gpu::ChecksRefusal::SkippedPruned
            ))
        ));
    }

    /// bfs.cuh and warpspec-ptx's kernels share the control words' layout and flags
    #[test]
    fn the_nvrtc_kernels_share_the_control_words() {
        for (name, v) in [
            ("WS_CTL_N", CTL_N as u64),
            ("WS_CTL_STOPPED", CTL_STOPPED as u64),
            ("WS_CTL_DEPTH", CTL_DEPTH as u64),
            ("WS_CTL_WIDEST", CTL_WIDEST as u64),
            ("WS_CTL_SNAP", CTL_SNAP as u64),
        ] {
            assert!(
                crate::KERNELS.contains(&format!("#define {name} {v}\n")),
                "{name}"
            );
        }
        for (name, v) in [
            ("WS_STOP_DONE", STOP_DONE),
            ("WS_STOP_PAUSE", STOP_PAUSE),
            ("WS_FLAG_DEADLOCK", FLAG_DEADLOCK),
            ("WS_FLAG_DEFER_INV", FLAG_DEFER_INV),
            ("WS_FLAG_CSET", FLAG_CSET),
            ("WS_ERR_INVARIANT", ERR_INVARIANT),
            ("WS_ERR_FRONTIER_FULL", ERR_FRONTIER_FULL),
            ("WS_ERR_ENCODING", ERR_ENCODING),
            ("WS_ERR_TABLE_FULL", ERR_TABLE_FULL),
            ("WS_ERR_DEADLOCK", ERR_DEADLOCK),
            ("WS_ERR_SET_FULL", ERR_SET_FULL),
        ] {
            assert!(
                crate::KERNELS.contains(&format!("#define {name} {v}ull\n")),
                "{name}"
            );
        }
        assert!(!crate::KERNELS.contains("&& CHECK_DEADLOCK"));
        assert_eq!(CTL_WORDS, CTL_SNAP + 2);
    }

    /// A kernel that read a key itself could miss what `ws_key` says of a state without one
    #[test]
    fn kernels_read_keys_through_ws_key() {
        let calls = |s: &str| {
            s.lines()
                .map(|l| l.split("//").next().unwrap_or_default())
                .filter(|l| l.contains("fingerprint("))
                .count()
        };
        assert_eq!(calls(crate::KERNELS), 1);
        assert_eq!(calls(crate::SIM_KERNELS), 0);
    }
}
