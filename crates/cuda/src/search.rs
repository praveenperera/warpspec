//! The breadth-first search on NVIDIA GPUs: thin CUDA driver adapter over `warpspec-gpu`'s
//! shared plain BFS, device-resident `--compact`, and `--spill` orchestration.

mod compact;
mod kernels;
mod plain;

use std::path::PathBuf;
use std::time::Instant;

use serde_json::{Value, json};
use warpspec_gpu::bfs::PlainOutcome;
use warpspec_lir::admission::{Admitted, Compact, KernelMode, Search};

use crate::Stop;
use crate::compile::Kernels;
use crate::driver::{Device, Driver, DriverError, Function};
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
    /// Fingerprint table slots: the visited set, or for [`compact`] the level's table. The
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

/// The compact visited set of `--compact`, and the tier `--spill` puts behind it
#[derive(Clone, Debug)]
pub struct CompactOptions {
    /// Buckets of the set
    pub buckets: u64,
    /// The tier that takes the keys the set has no room for
    pub spill: Option<SpillConfig>,
}

/// `--spill`: the host memory it may fill before it writes files, and its workers
#[derive(Clone, Debug)]
pub struct SpillConfig {
    pub dir: PathBuf,
    pub ram: u64,
    /// Host threads the tier sorts and decodes with
    pub threads: usize,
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

/// Loads the kernels of an admitted launch. Each function it looks up keeps the module
/// loaded
pub(crate) fn load_functions<M: KernelMode>(
    admitted: Admitted<'_, M, Kernels>,
    ordinal: usize,
) -> R<(Device, impl Fn(&str) -> R<Function> + use<M>)> {
    let drv = Driver::load().map_err(|e| SearchError::Device(e.to_string()))?;
    let dev = drv
        .device(ordinal)
        .map_err(|e| SearchError::Device(e.to_string()))?;
    let module = admitted
        .program()
        .load(&dev)
        .map_err(|e| SearchError::Load(e.to_string()))?;
    let f = move |name: &str| {
        module
            .function(name)
            .map_err(|e| SearchError::Load(e.to_string()))
    };
    Ok((dev, f))
}

/// The plain search of the admitted model on CUDA device `opts.device`
pub fn run(admitted: Admitted<'_, Search, Kernels>, opts: &Options) -> R<Searched> {
    let (gpu, frontier, t_setup) = prepare(admitted, opts)?;
    let (out, dense) = plain(admitted.model(), &gpu, opts, frontier, t_setup)?;
    Ok(summarize(out, dense))
}

/// Run plain BFS and preserve all evidence for verdict settlement
pub fn verdict(admitted: Admitted<'_, Search, Kernels>, opts: &Options) -> R<PlainOutcome> {
    if opts.deadlock != admitted.meta().check_deadlock {
        return Err(SearchError::Stopped(
            "CUDA verdict requires plain BFS with the model's deadlock setting".into(),
        ));
    }
    let (gpu, frontier, start) = prepare(admitted, opts)?;
    plain(admitted.model(), &gpu, opts, frontier, start).map(|(out, _)| out)
}

/// The search of the admitted model over the compact visited set `tier` describes, which its
/// spill tier backs if it has one
pub fn compact(
    admitted: Admitted<'_, Compact, Kernels>,
    opts: &Options,
    tier: &CompactOptions,
) -> R<Searched> {
    warpspec_gpu::compact::validate_buckets(tier.buckets)?;
    let (gpu, frontier, t_setup) = prepare(admitted, opts)?;
    let model = admitted.model();
    let mut searched = match &tier.spill {
        None => compact::compact(model, &gpu, opts, frontier, tier.buckets, t_setup),
        Some(cfg) => {
            let device = gpu.dev.name().to_string();
            crate::spill::run(
                model,
                gpu,
                opts,
                frontier,
                (tier.buckets, cfg),
                t_setup,
                device,
            )
        }
    }?;
    if searched.extra.get("frontier").is_none() {
        searched.extra["frontier"] = json!(frontier);
    }
    Ok(searched)
}

fn prepare<M: KernelMode>(
    admitted: Admitted<'_, M, Kernels>,
    opts: &Options,
) -> R<(Gpu, u64, Instant)> {
    if opts.slots == 0 || opts.max_slots < opts.slots || opts.max_slots > MAX_SLOTS {
        return Err(SearchError::Capacity(format!(
            "the CUDA visited set needs 1 to {MAX_SLOTS} slots, not {} to {}",
            opts.slots, opts.max_slots
        )));
    }
    check_frontier("CUDA", (opts.frontier, opts.max_frontier), None)?;
    let t_setup = Instant::now();
    let gpu = Gpu::open(admitted, opts)?;
    let budget = (gpu.dev.total_mem() as u64).saturating_sub(opts.slots.saturating_mul(8)) / 2;
    let frontier = if opts.fit_frontier {
        opts.frontier.min(admitted.meta().default_frontier(budget))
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
    use warpspec_lir::{CheckCoverage, MissingChecks, PrunedChecks};
    use warpspec_ptx::abi::{CTL_WORDS, STOP_DONE, STOP_PAUSE};

    use super::*;
    use crate::compile::test_support::unloaded;
    use crate::{Model, ModelMeta, Program, StepRule};
    use warpspec_gpu::abi::{
        ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
    };
    use warpspec_lir::admission::{Live, Mode, Refusal, Simulate, Trace};
    use warpspec_lir::meta::{ChecksRefusal, ViewMode};
    use warpspec_ptx::abi::{
        CTL_DEPTH, CTL_N, CTL_SNAP, CTL_STOPPED, CTL_WIDEST, FLAG_CSET, FLAG_DEADLOCK,
        FLAG_DEFER_INV,
    };

    fn metadata() -> ModelMeta {
        ModelMeta::new("M", &warpspec_gen::fixtures::width(1), None)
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
        let admitted = Admitted::check(&kernels).unwrap();
        for (frontier, max_frontier) in [(0, 8), (0, 0), (1, 0), (8, 4)] {
            let opts = Options {
                frontier,
                max_frontier,
                ..options()
            };
            let tier = CompactOptions {
                buckets: warpspec_store::cset::MIN_NB,
                spill: None,
            };
            for stop in [
                run(admitted, &opts).err(),
                verdict(admitted, &opts).err(),
                compact(Admitted::check(&kernels).unwrap(), &opts, &tier).err(),
            ] {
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

    /// The modes a program's kernels launch for, and none when its model left out a check:
    /// nothing else lets either compiler's kernels near a device
    #[test]
    fn kernels_are_admitted_only_with_every_check_and_for_their_own_modes() {
        fn refusals(kernels: &Kernels) -> [Option<Refusal>; 5] {
            [
                Admitted::<Search, _>::check(kernels).err(),
                Admitted::<Compact, _>::check(kernels).err(),
                Admitted::<Simulate, _>::check(kernels).err(),
                Admitted::<Trace, _>::check(kernels).err(),
                Admitted::<Live, _>::check(kernels).err(),
            ]
        }
        let walks = Program::Simulate(StepRule::Successor);
        let kernels =
            |meta: ModelMeta, program| unloaded(Model::raw_for_test(meta, String::new()), program);
        assert_eq!(
            refusals(&kernels(metadata(), Program::Search)),
            [
                None,
                None,
                Some(Refusal::Kernels(Mode::Simulate)),
                None,
                Some(Refusal::Kernels(Mode::Live)),
            ]
        );
        assert_eq!(
            refusals(&kernels(metadata(), walks)),
            [
                Some(Refusal::Kernels(Mode::Search)),
                Some(Refusal::Kernels(Mode::Compact)),
                None,
                Some(Refusal::Kernels(Mode::Trace)),
                Some(Refusal::Kernels(Mode::Live)),
            ]
        );
        for (missing, expected) in [
            (
                MissingChecks::Configured(PrunedChecks::NotNeeded),
                ChecksRefusal::DroppedChecks,
            ),
            (MissingChecks::Pruned, ChecksRefusal::SkippedPruned),
        ] {
            let meta = ModelMeta {
                checks: CheckCoverage::Incomplete(missing),
                ..metadata()
            };
            let refused = || Some(Refusal::Checks(expected.clone()));
            let [search, compact, _, trace, _] = refusals(&kernels(meta.clone(), Program::Search));
            let [_, _, simulate, ..] = refusals(&kernels(meta, walks));
            assert_eq!(
                [search, compact, simulate, trace],
                std::array::from_fn(|_| refused())
            );
        }
        let viewed = ModelMeta {
            view: true,
            ..metadata()
        };
        let [search, compact, _, trace, _] = refusals(&kernels(viewed.clone(), Program::Search));
        let [_, _, simulate, ..] = refusals(&kernels(viewed, walks));
        assert_eq!(
            [search, compact, simulate, trace],
            [
                None,
                Some(Refusal::View(ViewMode::Compact)),
                Some(Refusal::View(ViewMode::Simulate)),
                None,
            ]
        );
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
