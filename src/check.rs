//! `warpspec check`: generate, compile (cached) and run, collecting everything into a report

use crate::effects::{refused, unresolved};
use std::num::{NonZeroU32, NonZeroUsize};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};
use warpspec_abi::effect_gate::{
    AfterSearch, ReplayOutcome, SpeculativeReuseProof, SpeculativeRun, StartupDirective,
    StartupOutcome, StartupStatus, can_reuse_speculative,
};

use warpspec_abi::UNSETTLED_REPLAY;
use warpspec_abi::check_order::CheckMode;
use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};

use crate::alias::{AliasRun, Unaliased};
use crate::backend::{Backend, BackendChoice, GpuSetup, NoGpu};
use crate::cache::{self, Cache, CacheHit, CacheUse, MODEL_FILE};
use crate::capability::{self, Engine, Request, SpecFeature, StorageMode};
use crate::cpu_backend::{CpuBackend, CpuBackendChoice};
use crate::download;
use crate::eligibility::{self, Gpu};
use crate::generator::{
    self, AfterCheck, EffectMode, GenFlags, Generated, Ints, Lowering, RunSeed, SimulateMode,
};
use crate::nvrtc_install;
use crate::outcome::{
    BfsTotals, CheckStage, Diagnostics, EvalError, Failure, InitTotals, OverflowSite, Stop,
    StopKind, StopTotals, Verdict,
};
use crate::report::{CacheInfo, Draft, Mode, Report, Simulation};
use crate::runner::{self, BuildError, BuildPlan, Exe, RunPlan, Search, Simulate};
use crate::runtime;
use crate::symmetry_liveness::{SymmetryLiveness, SymmetryRun};
use crate::widen;
use crate::zero_rustc;

/// `--threads`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Threads {
    Auto,
    Fixed(NonZeroUsize),
}

impl Threads {
    pub fn count(self) -> usize {
        self.count_nonzero().get()
    }

    pub fn count_nonzero(self) -> NonZeroUsize {
        match self {
            Self::Fixed(n) => n,
            Self::Auto => std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN),
        }
    }
}

/// The exploration order a check's verdict must follow under the cfg's VIEW, which keeps the
/// first state found with each view: which state stands for a view, and so the verdict and
/// counts, follows the order states are expanded and their successors generated
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ViewOrder {
    /// TLC's with one worker, under the cfg's VIEW: states expanded in queue order and each
    /// one's successors in Next's order, which only the CPU search on one thread keeps, as the
    /// GPU searches expand a level's states in parallel
    Queue,
    /// Any order TLC's several workers could take, or no VIEW to make the order matter
    Free,
}

impl ViewOrder {
    /// The order `--threads` or `-workers` asks for with `threads`: one worker's, or several's
    pub fn of(threads: Threads) -> Self {
        match threads {
            Threads::Fixed(n) if n.get() == 1 => Self::Queue,
            _ => Self::Free,
        }
    }
}

/// `--threads`: a count TLC's `-workers` takes too, a Java int, from 1 to 2^31 - 1, or `auto`
pub fn parse_threads(s: &str) -> Result<Threads, String> {
    if s == "auto" {
        return Ok(Threads::Auto);
    }
    s.parse::<NonZeroUsize>()
        .ok()
        .filter(|n| i32::try_from(n.get()).is_ok())
        .map(Threads::Fixed)
        .ok_or_else(|| format!("expected a thread count from 1 to 2147483647 or `auto`, not {s:?}"))
}

/// `--num-traces`: a count as [`parse_count`] reads it, up to 2^63 - 1, the largest
/// `-simulate num` TLC takes, a Java long
pub fn parse_traces(s: &str) -> Result<u64, String> {
    let n = parse_count(s)?;
    if i64::try_from(n).is_err() {
        return Err(format!("TLC simulates at most 2^63 - 1 behaviors, not {s}"));
    }
    Ok(n)
}

/// `--depth` under `--simulate`: a count as [`parse_count`] reads it, up to 2^31 - 1, the
/// largest `-depth` TLC takes, a Java int, or `-1` for unbounded behavior length
pub fn parse_sim_depth(s: &str) -> Result<u64, String> {
    if s == "-1" {
        return Ok(Simulate::UNBOUNDED_DEPTH);
    }
    let n = parse_count(s)?;
    if i32::try_from(n).is_err() {
        return Err(format!(
            "TLC walks at most 2^31 - 1 steps a behavior, not {s}"
        ));
    }
    Ok(n)
}

/// A positive count written as a number or as `2^k`
pub fn parse_count(s: &str) -> Result<u64, String> {
    let n = match s.split_once('^') {
        Some(("2", k)) => k
            .parse::<u32>()
            .ok()
            .and_then(|k| 1u64.checked_shl(k).filter(|_| k < 64)),
        Some(_) => None,
        None => s.replace('_', "").parse::<u64>().ok(),
    };
    n.filter(|&n| n > 0)
        .ok_or_else(|| format!("expected a positive number or 2^k, not {s:?}"))
}

/// The most slots a fingerprint table can index: `slot_of` scales a fingerprint's high 32
/// bits by the slot count, so slots past 2^32 would never be used (and the product overflows)
pub const MAX_SLOTS: u64 = 1 << 32;

/// `--slots`: a count as [`parse_count`] reads it, from 1 to 2^32
pub fn parse_slots(s: &str) -> Result<u64, String> {
    let n = parse_count(s)?;
    if n > MAX_SLOTS {
        return Err(format!(
            "a fingerprint table holds at most 2^32 slots (32 GiB), not {s}"
        ));
    }
    Ok(n)
}

/// `--gpu-device`'s CUDA device number: 0, 1, ..., as the driver numbers the GPUs after
/// CUDA_VISIBLE_DEVICES; whether the machine has that many is the probe's to say
pub fn parse_gpu_device(s: &str) -> Result<usize, String> {
    s.parse::<u16>()
        .map(usize::from)
        .map_err(|_| format!("expected a CUDA device number such as 0 or 1, not {s:?}"))
}

/// `--dfid`'s bound: the most states a behavior may have, at least 1. TLC's `-dfid 0` checks
/// the initial states as `-dfid 1` does, so 0 is refused rather than given a meaning of its own
pub fn parse_depth(s: &str) -> Result<NonZeroU32, String> {
    s.parse::<NonZeroU32>()
        .map_err(|_| format!("expected the most states a behavior may have, 1 or more, not {s:?}"))
}

/// A byte count such as `0`, `4096`, `512M`, `64G` or `1TiB`
pub fn parse_bytes(s: &str) -> Result<u64, String> {
    let t = s.trim();
    let t = t
        .strip_suffix("iB")
        .or_else(|| t.strip_suffix('B'))
        .unwrap_or(t);
    let (num, shift) = match t.chars().last() {
        Some('K' | 'k') => (&t[..t.len() - 1], 10),
        Some('M' | 'm') => (&t[..t.len() - 1], 20),
        Some('G' | 'g') => (&t[..t.len() - 1], 30),
        Some('T' | 't') => (&t[..t.len() - 1], 40),
        _ => (t, 0),
    };
    num.replace('_', "")
        .parse::<u64>()
        .ok()
        .and_then(|n| n.checked_mul(1 << shift))
        .ok_or_else(|| format!("expected a byte count such as 512M or 64G, not {s:?}"))
}

/// A seed for a simulation that names none: 53 bits, so a JSON reader that holds numbers as
/// doubles reads it back exactly
pub fn random_seed() -> u64 {
    use std::hash::{BuildHasher, Hasher};
    let mut h = std::hash::RandomState::new().build_hasher();
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    h.write_u128(now.map_or(0, |d| d.as_nanos()));
    h.finish() & ((1 << 53) - 1)
}

pub struct CheckOptions {
    pub spec: PathBuf,
    pub cfg: Option<PathBuf>,
    pub backend: BackendChoice,
    /// `--cpu-backend` or `WARPSPEC_CPU_BACKEND`: what compiles the model a CPU check runs
    pub cpu_backend: CpuBackendChoice,
    /// `--simulate`: walk random behaviors instead of searching every state; the BFS sizing
    /// options are `None` alongside it
    pub simulate: Option<Simulate>,
    /// `--replay N`: walk behavior N of the simulation alone, on the CPU
    pub replay: Option<u64>,
    /// An explicit `-seed` or `--seed` on the command line: `TLCGet("config").seed` reports
    /// it, but TLC's draws for it are its own, so the generator refuses a draw on constants
    /// under it
    pub seed: Option<u64>,
    pub threads: Threads,
    /// The order the verdict follows under the cfg's VIEW: `Queue` from a one-worker request,
    /// which `run` keeps only when the cfg has a VIEW, and then searches on one CPU thread
    pub view_order: ViewOrder,
    pub slots: Option<u64>,
    pub compact: Option<u64>,
    /// `--fp128`: the visited set keys on 128-bit fingerprints, on the CPU's plain table
    pub fp128: bool,
    /// `--no-dense-bitmap`: the plain search keeps its fingerprint table even for a model whose
    /// one packed word is its own key, on the CPU and the GPU
    pub no_dense_bitmap: bool,
    /// GPU frontier buffer capacity in states; the runner's default when `None`
    pub frontier: Option<u64>,
    /// `--gpu-device`, kept apart from device 0 so that a hint can name the flag it was given
    pub gpu_device: Option<usize>,
    /// `--spill`, which needs `compact`
    pub spill: Option<runner::Spill>,
    /// `--auto-ram`: the memory budget of a CPU search without `--slots` or `--compact`
    pub auto_ram: Option<u64>,
    /// `--checkpoint` and `--recover`, which run on the CPU
    pub checkpoint: Option<runner::Checkpoint>,
    pub generator: GenFlags,
    /// `--dfid`: search depth first to behaviors of at most this many states
    pub dfid: Option<NonZeroU32>,
    /// Report no deadlock whatever the cfg says, a runner flag that keeps the cache key
    pub no_deadlock: bool,
    /// Check again with a wider layout when a successor leaves the state encoding (`widen`)
    pub auto_widen: bool,
    pub no_trace: bool,
    pub trace_limit: Option<u64>,
    /// TLC's `-maxSetSize`: the cap on one action's successors as TLC rebuilds a trace step;
    /// TLC's default without one
    pub max_set_size: Option<u64>,
    /// `--continue`: search on past every failure and report them all
    pub continue_search: bool,
    pub cache_dir: Option<PathBuf>,
    pub cache_max: Option<cache::CacheLimit>,
    pub no_cache: bool,
    /// Compile and cache the runner without running it
    pub build_only: bool,
    /// `--install-nvrtc`: download NVRTC from NVIDIA, when none is found, without asking
    pub install_nvrtc: bool,
    /// Progress lines on stderr
    pub progress: bool,
    pub diagnostics: runner::Diagnostics,
    /// `--diff-trace` and `--dump-trace-json`/`--dump-trace-tla`
    pub trace_output: crate::trace_dump::TraceOutput,
    /// How temporal PROPERTIES under a SYMMETRY are checked: `warpspec check`'s
    /// `--unsafe-symmetry-liveness`, or `warpspec tlc`'s default and `--sound-symmetry-liveness`;
    /// None for a run that never checks them over the state graph (`warpspec conform`)
    pub symmetry_liveness: Option<crate::symmetry_liveness::SymmetryRequest>,
    /// `warpspec tlc -lncheck off` in exhaustive BFS mode: still evaluates all safety,
    /// initial-state, action properties and temporal atoms on every reachable state/edge, and
    /// skips only the final temporal liveness cycle violation
    pub lncheck_off: bool,
}

impl CheckOptions {
    /// The CUDA device the check runs on: `--gpu-device`, or 0
    pub fn device(&self) -> usize {
        self.gpu_device.unwrap_or(0)
    }

    /// Whether a GPU backend traces a failure, `settles` saying only its trace settles the
    /// verdict (`gpu_trace::settled_by_trace`): that one always, as `--no-trace` must not
    /// change the verdict or TLC's exit code; `run` then leaves the trace out of the report
    pub fn traces(&self, settles: bool) -> bool {
        !self.no_trace || settles
    }
}

/// The spec and cfg, absolute and checked to exist
#[derive(Clone, Debug)]
pub struct Inputs {
    pub spec: PathBuf,
    pub cfg: PathBuf,
}

impl Inputs {
    /// `cfg`, or the .cfg named like the spec beside it. As in TLC, which reads the cfg
    /// first, a missing cfg is a cfg error (exit 151) even when the spec is missing too, and
    /// a missing spec a spec error (exit 150)
    pub fn resolve(spec: &Path, cfg: Option<&Path>) -> Result<Self, Stop> {
        let usage = |m: String| Stop::new(StopKind::Usage, m);
        if spec.extension().is_none_or(|e| e != "tla") {
            return Err(usage(format!("spec {} is not a .tla file", spec.display())));
        }
        let missing_spec = !spec.is_file();
        let also = || match missing_spec {
            true => format!(", nor is the spec {} found", spec.display()),
            false => String::new(),
        };
        let cfg = match cfg {
            Some(c) if c.is_file() => c.to_path_buf(),
            Some(c) => {
                return Err(Stop::new(
                    StopKind::Config,
                    format!("config {} not found{}", c.display(), also()),
                ));
            }
            None => {
                let c = spec.with_extension("cfg");
                if !c.is_file() {
                    return Err(Stop::new(
                        StopKind::Config,
                        format!(
                            "no config given and {} does not exist{}",
                            c.display(),
                            also()
                        ),
                    )
                    .with_hint("pass the .cfg as the second argument"));
                }
                c
            }
        };
        if missing_spec {
            // TLC reads the cfg first, so a malformed one is the error it reports
            if let Err(d) = warpspec_syntax::cfg::parse_file(&cfg) {
                return Err(Stop::new(
                    StopKind::Config,
                    format!("{d}, nor is the spec {} found", spec.display()),
                ));
            }
            return Err(Stop::new(
                StopKind::Spec,
                format!("spec {} not found", spec.display()),
            ));
        }
        let spec =
            std::path::absolute(spec).map_err(|e| usage(format!("{}: {e}", spec.display())))?;
        let cfg =
            std::path::absolute(&cfg).map_err(|e| usage(format!("{}: {e}", cfg.display())))?;
        Ok(Self { spec, cfg })
    }
}

/// An invariant whose evaluation fails on an initial state is TLC's error computing the
/// initial states (exit 75 in search, exit 255 in simulation). The CPU and CUDA runners say
/// so themselves; for a runner that does not, such as Metal's, a one-state trace to the
/// failure shows it
fn initial_invariant_error(draft: &mut Draft, verdict: &mut Verdict) {
    let sim = draft.mode == Mode::Simulate;
    if sim && let Verdict::Error(EvalError::InitInvariant(n)) = &*verdict {
        *verdict = Verdict::Error(EvalError::SimInitInvariant(n.clone()));
        return;
    }
    let Verdict::Error(EvalError::Invariant { name: n, .. }) = &*verdict else {
        return;
    };
    if draft
        .trace
        .as_ref()
        .and_then(serde_json::Value::as_array)
        .is_some_and(|steps| steps.len() == 1)
    {
        *verdict = Verdict::Error(if sim {
            EvalError::SimInitInvariant(n.clone())
        } else {
            EvalError::InitInvariant(n.clone())
        });
        if let Some(t) = &mut draft.trace_text {
            let rest = t.split_once('\n').map(|(_, r)| r).unwrap_or_default();
            *t = format!("{}\n{rest}", crate::report::describe(verdict));
        }
    }
}

/// A model whose SPECIFICATION has no `[][Next]_v` stops on the first state it expands, where
/// TLC raises its own error, with no trace as TLC prints none; Next's only slot raises that
/// error, so the search failing to compute a successor is it
fn no_next_action(draft: &mut Draft, verdict: &mut Verdict) {
    if !draft.no_next_action || !verdict.computing_a_successor_failed() {
        return;
    }
    // a --continue search runs to its end and names no level it stopped in, and Next
    // generates nothing here, so its totals are Init's, where TLC stops as level 1 starts
    if let Verdict::Violations { stats, .. } = &*verdict {
        let generated = stats.search.init.generated;
        draft.stopped_bfs = Some(StopTotals::Compiled(BfsTotals {
            depth: 1,
            generated,
            distinct: stats.distinct,
            queue: stats.distinct,
            init: Some(InitTotals {
                distinct: stats.distinct,
                generated,
            }),
        }));
    }
    *verdict = Verdict::Error(EvalError::NoNextAction);
    draft.trace = None;
    draft.lasso_trace = None;
    draft.trace_text = None;
}

/// Runs a whole check; every failure ends up as the report's verdict. A check that stops on
/// an encoding overflow computing a successor or evaluating an invariant or liveness atom runs
/// again from scratch with a wider layout while one holds the value (`widen`), and the
/// report is the last run's. Tier 0's cold check runs once, before the first compiled run,
/// and its fallback takes only what the last compiled run left: a refusal, or an overflow
/// no wider layout settled
pub fn run(opts: CheckOptions) -> Report {
    run_with_generate(opts, false)
}

/// Runs a check in TLC `-generate` probabilistic single-successor mode on the CPU
pub fn run_generate(opts: CheckOptions) -> Report {
    run_with_generate(opts, true)
}

fn run_with_generate(mut opts: CheckOptions, generate: bool) -> Report {
    let start = Instant::now();
    if generate {
        // Probabilistic single-successor generation runs on the CPU driver
        opts.backend = BackendChoice::Cpu;
    }
    // TLC's integer overflow is told from the failing state, and a POSTCONDITION reads the
    // counterexample, so for either the trace is always built, as it is for an overflow
    // computing a successor (`CheckOptions::traces`), and `--no-trace` only leaves it out of
    // the report; the verdict and its exit code are the same either way
    let cfg = Inputs::resolve(&opts.spec, opts.cfg.as_deref())
        .ok()
        .map(|i| i.cfg);
    let configured = cfg
        .as_deref()
        .map(crate::postcondition::Configured::read)
        .unwrap_or_default();
    let mode = Mode::of(opts.simulate.is_some(), opts.dfid.is_some());
    // TLC's -dumpTrace is a POSTCONDITION of its own, so the evaluation writes those files;
    // a mode whose run TLC checks none of them after evaluates none, nor anything they do
    let postconditions = mode.checks_postconditions()
        && (configured.any()
            || !opts.generator.postconditions.is_empty()
            || !opts.trace_output.no_dumps());
    // TLC counts the _POSSIBLE predicates as its search meets each state and step, which the
    // CPU's labeled search writes to a witness log here for the generator to count them over;
    // the scratch space holds it until they are checked
    let possible = match configured.possible.is_empty() && opts.diagnostics.dump.is_none() {
        true => None,
        false => match Cache::locate(opts.cache_dir.as_deref()).and_then(|c| c.scratch("possible"))
        {
            Ok(scratch) => Some(scratch),
            Err(e) => {
                return Report {
                    draft: Draft::new(Some(&opts.spec)),
                    verdict: Verdict::Stopped(Stop::new(
                        StopKind::Runner,
                        format!("prepare search output: {e:#}"),
                    )),
                };
            }
        },
    };
    if let Some(s) = &possible {
        if !configured.possible.is_empty() {
            opts.diagnostics.possible_log = Some(s.path().join("witness.jsonl"));
        }
        // a _POSSIBLE predicate replayed after the search may stop TLC before it wrote any
        // state, or partway, so the dump waits in the scratch space until that is known
        if opts.diagnostics.dump.is_some() {
            opts.diagnostics.dump_stage = Some(s.path().join("dump"));
        }
    }
    // one worker's order matters only under a VIEW, where it searches on one CPU thread; the
    // generator reports a cfg that does not parse
    let parsed_cfg = cfg
        .as_deref()
        .and_then(|c| warpspec_syntax::cfg::parse_file(c).ok());
    let view = parsed_cfg.as_ref().is_some_and(|c| c.view.is_some());
    let has_alias = parsed_cfg.as_ref().is_some_and(|c| c.alias.is_some());
    match (opts.view_order, view) {
        (ViewOrder::Queue, true) => opts.threads = Threads::Fixed(NonZeroUsize::MIN),
        _ => opts.view_order = ViewOrder::Free,
    }
    // TLC's simulator checks each state Init emits and picks a behavior's first state among
    // them, repeats included, where its search keeps one state of each fingerprint
    if opts.simulate.is_some() {
        opts.generator.init = crate::generator::InitStates::Emitted;
    }
    opts.diagnostics.counterexample = postconditions;
    let hide_trace = opts.no_trace;
    // a POSTCONDITION reads the counterexample TLC passes it, and an ALIAS may print, write,
    // or refuse on the failing trace, so the search keeps the trace while the report hides it
    if opts.no_trace && (opts.generator.ints == Ints::Tlc || postconditions || has_alias) {
        opts.no_trace = false;
    }
    // the flags a cold check's tier 0 ran beside, under which `interp::warm` looks for the
    // generation, before widening changes them
    let warm_flags = opts.generator.clone();
    let mut log = widen::Log::default();
    let mut narrow: Option<Narrow> = None;
    let mut cold = Cold::Pending;
    // Check loaded `.tla` files once for stale PlusCal translations, matching TLC/SANY
    let pcal_warnings = stale_pcal_warnings(&opts);
    // every layout the check tries runs the generator its first run pinned
    let after_search_mode = if postconditions
        || (opts.trace_output.view && view)
        || cfg.as_deref().and_then(crate::alias::configured).is_some()
    {
        AfterSearch::Reevaluates
    } else {
        AfterSearch::ExplainOnError
    };
    let mut generator = match generator::CheckGenerator::new(after_search_mode) {
        Ok(g) => g,
        Err(stop) => {
            return Report {
                draft: Draft::new(Some(&opts.spec)),
                verdict: Verdict::Stopped(stop),
            };
        }
    };
    loop {
        let mut draft = Draft::new(Some(&opts.spec));
        draft.mode = mode;
        draft.continue_search = opts.continue_search;
        draft.pcal_warnings = pcal_warnings.clone();
        let mut after = None;
        let (mut verdict, compiled) = match run_into(
            &opts,
            &mut generator,
            &mut draft,
            &mut after,
            &mut cold,
            generate,
        ) {
            Ran::Settled(v) => (v, false),
            Ran::Compiled(v) => (v, true),
        };
        // tier 0 declines a SPECIFICATION with no [][Next]_v, so only a compiled verdict
        // reads the model's own stop there
        if compiled {
            no_next_action(&mut draft, &mut verdict);
        }
        let unbuilt = match &verdict {
            Verdict::Stopped(s) if compiled && s.kind == StopKind::Generation => {
                Some(s.message.clone())
            }
            _ => None,
        };
        if let (Some(n), Some(why)) = (narrow.take(), unbuilt) {
            // a wider layout can be too wide to pack (a flag widened for no need makes
            // another value too wide), so the next one is tried, and with none left the
            // narrow run's report stands
            let tried = log.steps.pop().expect("a widening led to this run");
            if let Some((&to, rest)) = n.rest.split_first() {
                let step = widen::Step { to, ..tried };
                crate::progress::diagnostic(step.describe());
                opts.generator = to.apply(&n.flags);
                log.steps.push(step);
                narrow = Some(Narrow {
                    rest: rest.to_vec(),
                    ..n
                });
                continue;
            }
            let first = why.lines().next().unwrap_or_default().to_string();
            opts.generator = n.flags;
            (draft, verdict, after) = (n.draft, n.verdict, n.after);
            log.cause = n.cause;
            log.refused = Some(format!("the wider layout does not generate: {first}"));
        } else if compiled {
            log.cause = widen::Cause::of(&verdict, &draft.overflow_sites, draft.level_overflow);
            // a mixed predicate has an internal check name only the generated model uses
            if let Some(widen::Cause::Site(site)) = &log.cause
                && site.kind == widen::SiteKind::InvariantEffect
                && site.at != site.detail
                && let Verdict::EncodingLimit(OverflowSite::Invariant(name)) = &mut verdict
            {
                name.clone_from(&site.detail);
                draft.runner = None;
                draft.runner_log.clear();
                draft.trace_text = None;
            }
            // TLC's own error, which no layout settles
            if let Some(v) = widen::fingerprint_error(&verdict, log.cause.as_ref()) {
                verdict = v;
                log.cause = None;
            }
            if let Some(cause) = log.cause.clone() {
                match next_room(&opts, &verdict, &log, &cause).and_then(|rooms| {
                    generator.effects.lock().can_retry().map_err(Some)?;
                    Ok(rooms)
                }) {
                    Ok(choices) => {
                        let (&to, rest) = choices.split_first().expect("a wider room");
                        let step = widen::Step {
                            cause,
                            met: widen::Met::of(&verdict),
                            from: widen::Room::of(&opts.generator),
                            to,
                        };
                        // stderr either way, as the rerun changes what the report describes
                        crate::progress::diagnostic(step.describe());
                        let flags = opts.generator.clone();
                        opts.generator = to.apply(&flags);
                        log.steps.push(step);
                        narrow = Some(Narrow {
                            draft,
                            verdict,
                            after,
                            flags,
                            cause: log.cause.clone(),
                            rest: rest.to_vec(),
                        });
                        continue;
                    }
                    Err(why) => log.refused = why,
                }
            }
        }
        // no wider run settled whether the successor that overflowed beside the failed
        // invariant fails one TLC checks first, so neither that invariant nor its trace is
        // surely TLC's, and the check stops on the overflow, whatever kept it from widening
        let failed = match log.cause {
            Some(widen::Cause::SameLevel) => Some(unsettled_level(&mut draft, &mut verdict)),
            _ => None,
        };
        // tier 0 answers what no compiled run settled, with no limit, and the overflow stands
        // only where it refuses the spec too
        if compiled {
            verdict = crate::interp::fallback(
                &opts,
                generate,
                &mut generator,
                &mut draft,
                &mut after,
                verdict,
            );
            // when tier 0 handed off an error on a spec with `_POSSIBLE`, the compiled search
            // has not evaluated the `_POSSIBLE` predicates yet; replay the pure search-time
            // witness prefix before checking agreement so an earlier `_POSSIBLE` error is
            // compared against tier 0's error
            if draft
                .tier0
                .as_ref()
                .and_then(|t| t.handed.as_ref())
                .is_some()
                && draft.possible_registers.is_none()
                && let Some(log) = opts.diagnostics.possible_log.as_deref()
                && let Some(check) = &after
                && let Some(scope) = crate::postcondition::witness_scope(draft.mode, &verdict, true)
                && let Err(stop) = crate::postcondition::replay_witnesses(
                    check,
                    scope,
                    Some(log),
                    &mut draft,
                    &mut verdict,
                )
            {
                draft.clear_verdict_outputs();
                verdict = Verdict::Stopped(stop);
            }
            verdict = match crate::interp::agree(&mut draft, &mut after, verdict) {
                crate::interp::Agreement::Agrees(v) => v,
                crate::interp::Agreement::Disputed(v) => {
                    crate::interp::dispute_warm(&opts, &warm_flags);
                    v
                }
            };
        }
        // `-lncheck off` skips only the final exhaustive temporal liveness cycle violation (for
        // compiled, cold tier-0, and tier-0 fallback runs alike) while keeping all safety,
        // initial-state, action properties, and temporal atom evaluations
        if opts.lncheck_off
            && mode == Mode::Exhaustive
            && let Verdict::LivenessViolated {
                stats: Some(stats), ..
            } = verdict
        {
            draft.clear_trace();
            verdict = Verdict::Passed(*stats);
        }
        let unsettled = match failed {
            Some(failed) if matches!(verdict, Verdict::EncodingLimit(_)) => {
                note_to(
                    &mut draft,
                    &opts,
                    format!(
                        "{failed} failed in a level where a successor left the encoding or raised an error, which TLC may meet before {failed}, so the check stops on the overflow"
                    ),
                );
                true
            }
            _ => false,
        };
        // an invariant that fails to evaluate on an initial state stops TLC as it computes
        // them, which the `_POSSIBLE` replay orders against them
        initial_invariant_error(&mut draft, &mut verdict);
        let mut trace_output = opts.trace_output.clone();
        // the counterexample files not yet written, which TLC writes among the command
        // line's POSTCONDITIONs
        let mut pending = None;
        // the interpreter ran them on its own machine already
        let postconditions = postconditions && !draft.interpreted_finalizers;
        let ctx = AfterContext {
            opts: &opts,
            postconditions,
            unsettled,
            hide_trace,
        };
        let mut execution = generator.effects.lock();
        let follow = postconditions
            && !draft
                .rebuild
                .as_ref()
                .is_some_and(|r| r.kind.blocks_finalizers())
            && crate::postcondition::finalizers_follow(mode, &verdict, draft.then_deadlocked);
        if let Err(stop) = execution.prepare(&mut draft, &verdict) {
            verdict = Verdict::Stopped(stop);
        }
        if let Err(stop) = execution.finish(&verdict, follow) {
            verdict = Verdict::Stopped(stop);
        }
        if let Some(check) = after
            && let Err(stop) = after_search(
                &mut execution.gate,
                &ctx,
                &check,
                &mut trace_output,
                &mut pending,
                &mut draft,
                &mut verdict,
            )
        {
            // what the passes before the stop rewrote is no longer TLC's answer, so the check
            // reports no trace, rebuild error, totals, or dumps beside the stop
            draft.clear_verdict_outputs();
            pending = Some(Vec::new());
            verdict = Verdict::Stopped(stop);
        }
        resolve_unknown_stop(&mut draft, &mut verdict);
        if let Some(stop) =
            unsettled_replay(&draft, &verdict).or_else(|| unsettled_error_class(&draft, &verdict))
        {
            draft.clear_verdict_outputs();
            pending = Some(Vec::new());
            verdict = Verdict::Stopped(stop);
        }
        if let Some(r) = &draft.rebuild {
            let n = format!(
                "TLC raises an error rebuilding the counterexample's last step ({}), so it prints the states before that step and then the error, keeping the verdict{}",
                r.message.trim_end_matches('.'),
                // the interpreter's own schedule decided what followed the printer
                if r.kind.blocks_finalizers() && !draft.interpreted_finalizers {
                    "; it checks no POSTCONDITION"
                } else {
                    ""
                }
            );
            note_to(&mut draft, &opts, n);
        }
        // the POSTCONDITIONs read the traces above; the report shows none of them, a
        // continued search's failures' included
        if hide_trace {
            draft.hide_traces(&mut verdict);
        }
        // a trace the check hides is dumped nowhere either, nor one TLC failed printing or a
        // refused stop, before the postconditions that write -dumpTrace's files
        let pending = match hide_trace
            || draft
                .rebuild
                .as_ref()
                .is_some_and(|r| r.kind.blocks_finalizers())
            || draft.view_error.is_some()
            || unresolved(&verdict)
        {
            true => Vec::new(),
            false => pending
                .unwrap_or_else(|| trace_output.render(&opts.generator.libs, &draft, &verdict)),
        };
        if let Some(why) = &log.refused {
            note_to(
                &mut draft,
                &opts,
                format!("not checked again with a wider layout: {why}"),
            );
        }
        if !unresolved(&verdict)
            && let (Some(stage), Some(dump)) =
                (&opts.diagnostics.dump_stage, &opts.diagnostics.dump)
            && let Err(e) = settle_dump(stage, dump, &mut draft)
        {
            verdict = Verdict::Stopped(Stop::new(StopKind::Runner, e));
        }
        if let Err(stop) = execution.publish(&verdict, &mut draft) {
            verdict = Verdict::Stopped(stop);
        }
        if !unresolved(&verdict) {
            trace_output.apply(&pending, opts.simulate.is_some(), &mut draft, &mut verdict);
        }
        draft.close_stop(&mut verdict);
        drop(possible);
        draft.auto_widen = Some((log, widen::Room::of(&opts.generator)));
        draft.timings.total_s = start.elapsed().as_secs_f64();
        return Report { draft, verdict };
    }
}

/// Whether any loaded module of `opts.spec` mentions `TLCGet("config")` (so `-depth -1`
/// must refuse rather than silently report `i32::MAX` where TLC reports `-1`)
fn spec_reads_tlc_config(opts: &CheckOptions) -> bool {
    if !opts.spec.is_file() {
        return false;
    }
    let search: Vec<warpspec_syntax::SearchDir> = opts
        .generator
        .lib_first
        .iter()
        .cloned()
        .map(warpspec_syntax::SearchDir::Dir)
        .chain(std::iter::once(warpspec_syntax::SearchDir::RootDir))
        .chain(
            opts.generator
                .libs
                .iter()
                .cloned()
                .map(warpspec_syntax::SearchDir::Dir),
        )
        .collect();
    let library = warpspec_syntax::Library::with_path(search);
    let mut paths = vec![opts.spec.clone()];
    paths.extend(warpspec_syntax::resolved_paths(&opts.spec, &library));
    let spec_dir = opts.spec.parent().unwrap_or_else(|| Path::new("."));
    for op in &opts.generator.postconditions {
        let filename = format!("{}.tla", op.module);
        let candidate = opts
            .generator
            .lib_first
            .iter()
            .chain(std::iter::once(&spec_dir.to_path_buf()))
            .chain(opts.generator.libs.iter())
            .map(|d| d.join(&filename))
            .find(|p| p.is_file());
        if let Some(p) = candidate {
            paths.extend(warpspec_syntax::resolved_paths(&p, &library));
            paths.push(p);
        }
    }
    for path in paths {
        let Ok(text) = std::fs::read_to_string(&path) else {
            continue;
        };
        if !text.contains("TLCGet") {
            continue;
        }
        let stem = path
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        if let Ok(module) = warpspec_syntax::parse(&stem, &text) {
            if module_reads_tlc_config(&module) {
                return true;
            }
        } else if text.contains("config") {
            return true;
        }
    }
    false
}

fn module_reads_tlc_config(module: &warpspec_syntax::ast::Module) -> bool {
    use warpspec_syntax::ast::{AssumeProveOrExpr, DefKind, Unit};
    for unit in &module.units {
        match unit {
            Unit::Def(def) => match &def.kind {
                DefKind::Op { body, .. } => {
                    if expr_reads_tlc_config(body) {
                        return true;
                    }
                }
                DefKind::Fcn { bounds, body } => {
                    if bounds.iter().any(|b| expr_reads_tlc_config(&b.set))
                        || expr_reads_tlc_config(body)
                    {
                        return true;
                    }
                }
                DefKind::Instance { instance: inst, .. } => {
                    if inst.substs.iter().any(|s| match &s.value {
                        warpspec_syntax::ast::OpOrExpr::Expr(e) => expr_reads_tlc_config(e),
                        warpspec_syntax::ast::OpOrExpr::Lambda(l) => expr_reads_tlc_config(&l.body),
                        warpspec_syntax::ast::OpOrExpr::Op(_) => false,
                    }) {
                        return true;
                    }
                }
            },
            Unit::Instance { instance: inst, .. } => {
                if inst.substs.iter().any(|s| match &s.value {
                    warpspec_syntax::ast::OpOrExpr::Expr(e) => expr_reads_tlc_config(e),
                    warpspec_syntax::ast::OpOrExpr::Lambda(l) => expr_reads_tlc_config(&l.body),
                    warpspec_syntax::ast::OpOrExpr::Op(_) => false,
                }) {
                    return true;
                }
            }
            Unit::Assume { expr, .. } if expr_reads_tlc_config(expr) => return true,
            Unit::Theorem(thm) => match &thm.body {
                AssumeProveOrExpr::Expr(e) if expr_reads_tlc_config(e) => return true,
                _ => {}
            },
            Unit::Module(inner) if module_reads_tlc_config(inner) => return true,
            _ => {}
        }
    }
    false
}

fn expr_reads_tlc_config(expr: &warpspec_syntax::ast::Expr) -> bool {
    use warpspec_syntax::ast::{ExprKind, LetItem, OpOrExpr, PathKind};
    match &expr.kind {
        ExprKind::Name(gid) => {
            let last = gid.last();
            if let PathKind::Name(id) = &last.kind
                && id.name.as_ref() == "TLCGet"
                && let Some(args) = &last.args
                && let [OpOrExpr::Expr(arg)] = args.items.as_slice()
            {
                // Refuse `"config"` or any non-literal key (e.g. a variable holding `"config"`)
                return match &arg.kind {
                    ExprKind::Str(s) => s.as_ref() == "config",
                    ExprKind::Number(_) => false,
                    _ => true,
                };
            }
            gid.path.iter().any(|seg| {
                seg.args.as_ref().is_some_and(|a| {
                    a.items.iter().any(|item| match item {
                        OpOrExpr::Expr(e) => expr_reads_tlc_config(e),
                        OpOrExpr::Lambda(l) => expr_reads_tlc_config(&l.body),
                        OpOrExpr::Op(_) => false,
                    })
                })
            })
        }
        ExprKind::Prefix(_, e)
        | ExprKind::Postfix(_, e)
        | ExprKind::Paren(e)
        | ExprKind::Select(e, _)
        | ExprKind::Label { body: e, .. } => expr_reads_tlc_config(e),
        ExprKind::Infix(_, a, b) | ExprKind::SetOfFcns(a, b) => {
            expr_reads_tlc_config(a) || expr_reads_tlc_config(b)
        }
        ExprKind::Times(xs)
        | ExprKind::SetEnum(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Conj(xs)
        | ExprKind::Disj(xs)
        | ExprKind::BareBracket { args: xs, .. } => xs.iter().any(expr_reads_tlc_config),
        ExprKind::FcnAppl(f, args) => {
            expr_reads_tlc_config(f) || args.iter().any(expr_reads_tlc_config)
        }
        ExprKind::SubsetOf(b, p) => expr_reads_tlc_config(&b.set) || expr_reads_tlc_config(p),
        ExprKind::SetOfAll(e, bs) | ExprKind::FcnConst(bs, e) => {
            expr_reads_tlc_config(e) || bs.iter().any(|b| expr_reads_tlc_config(&b.set))
        }
        ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
            fs.iter().any(|(_, e)| expr_reads_tlc_config(e))
        }
        ExprKind::Except(base, specs) => {
            expr_reads_tlc_config(base)
                || specs.iter().any(|s| {
                    expr_reads_tlc_config(&s.value)
                        || s.path.iter().any(|c| match c {
                            warpspec_syntax::ast::ExceptComponent::Index(es) => {
                                es.iter().any(expr_reads_tlc_config)
                            }
                            warpspec_syntax::ast::ExceptComponent::Field(_) => false,
                        })
                })
        }
        ExprKind::Action { action, sub, .. } => {
            expr_reads_tlc_config(action) || expr_reads_tlc_config(sub)
        }
        ExprKind::Fairness { sub, action, .. } => {
            expr_reads_tlc_config(sub)
                || matches!(action.as_ref(), OpOrExpr::Expr(e) if expr_reads_tlc_config(e))
        }
        ExprKind::Quant { bounds, body, .. } => {
            bounds.iter().any(|b| expr_reads_tlc_config(&b.set)) || expr_reads_tlc_config(body)
        }
        ExprKind::UnboundQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
            expr_reads_tlc_config(body)
        }
        ExprKind::If(c, t, e) => {
            expr_reads_tlc_config(c) || expr_reads_tlc_config(t) || expr_reads_tlc_config(e)
        }
        ExprKind::Case { arms, other } => {
            arms.iter()
                .any(|(g, v)| expr_reads_tlc_config(g) || expr_reads_tlc_config(v))
                || other.as_deref().is_some_and(expr_reads_tlc_config)
        }
        ExprKind::Let(items, body) => {
            expr_reads_tlc_config(body)
                || items.iter().any(|item| match item {
                    LetItem::Def(d) => match &d.kind {
                        warpspec_syntax::ast::DefKind::Op { body, .. } => {
                            expr_reads_tlc_config(body)
                        }
                        warpspec_syntax::ast::DefKind::Fcn { bounds, body } => {
                            bounds.iter().any(|b| expr_reads_tlc_config(&b.set))
                                || expr_reads_tlc_config(body)
                        }
                        warpspec_syntax::ast::DefKind::Instance { instance: inst, .. } => {
                            inst.substs.iter().any(|s| match &s.value {
                                OpOrExpr::Expr(e) => expr_reads_tlc_config(e),
                                OpOrExpr::Lambda(l) => expr_reads_tlc_config(&l.body),
                                OpOrExpr::Op(_) => false,
                            })
                        }
                    },
                    LetItem::Recursive(_) => false,
                })
        }
        ExprKind::Choose { set, body, .. } => {
            set.as_deref().is_some_and(expr_reads_tlc_config) || expr_reads_tlc_config(body)
        }
        ExprKind::Number(_) | ExprKind::Decimal(_, _) | ExprKind::Str(_) => false,
    }
}

/// Checks the root spec and any on-disk modules it imports for stale PlusCal translations
fn stale_pcal_warnings(opts: &CheckOptions) -> Vec<String> {
    if !opts.spec.is_file() {
        return Vec::new();
    }
    let search: Vec<warpspec_syntax::SearchDir> = opts
        .generator
        .lib_first
        .iter()
        .cloned()
        .map(warpspec_syntax::SearchDir::Dir)
        .chain(std::iter::once(warpspec_syntax::SearchDir::RootDir))
        .chain(
            opts.generator
                .libs
                .iter()
                .cloned()
                .map(warpspec_syntax::SearchDir::Dir),
        )
        .collect();
    let library = warpspec_syntax::Library::with_path(search);
    let mut paths = vec![opts.spec.clone()];
    paths.extend(warpspec_syntax::resolved_paths(&opts.spec, &library));
    crate::pcal::check_stale_files(&paths)
        .into_iter()
        .map(|(_, _, msg)| msg)
        .collect()
}

/// Moves the state dump the runner wrote to `stage` to its own path, as TLC wrote it: whole
/// when no `_POSSIBLE` predicate stopped TLC first, with no state when one stopped it on an
/// initial state, and not at all when one stopped it where what TLC had written is not known,
/// a check that stops with no verdict
fn settle_dump(stage: &Path, dump: &runner::StateDump, draft: &mut Draft) -> Result<(), String> {
    let d = &mut draft.diagnostics;
    let fail = |e: std::io::Error| format!("writing {}: {e}", dump.path.display());
    match draft.possible_stop {
        None => {
            // the scratch space may be on another file system than the dump, so rename
            // directly when possible, else copy into a sibling staging file in the destination
            // directory and atomically rename it into place
            if stage.exists() && std::fs::rename(stage, &dump.path).is_err() {
                use std::sync::atomic::{AtomicU64, Ordering};
                static NEXT: AtomicU64 = AtomicU64::new(0);
                let name = dump
                    .path
                    .file_name()
                    .map(|n| n.to_string_lossy().into_owned())
                    .unwrap_or_else(|| "dump".into());
                let part = dump.path.with_file_name(format!(
                    ".{name}.warpspec-{}-{}.part",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                let res =
                    std::fs::copy(stage, &part).and_then(|_| std::fs::rename(&part, &dump.path));
                if res.is_err() {
                    let _ = std::fs::remove_file(&part);
                }
                res.map_err(fail)?;
            }
            if let Some(s) = &mut d.dump_states {
                s.path.clone_from(&dump.path);
            }
            if let Some(s) = &mut d.dump_dot {
                s.path.clone_from(&dump.path);
            }
        }
        Some(crate::postcondition::PossibleStop::Init) => {
            let format = match dump.format {
                runner::DumpFormat::Dot { labels, colorize } => {
                    warpspec_host::dump::Format::Dot { labels, colorize }
                }
                runner::DumpFormat::States => warpspec_host::dump::Format::States,
            };
            warpspec_host::dump::empty(&dump.path, format).map_err(|e| format!("{e:#}"))?;
            if let Some(s) = &mut d.dump_states {
                s.path.clone_from(&dump.path);
                s.states = 0;
            }
            if let Some(s) = &mut d.dump_dot {
                s.path.clone_from(&dump.path);
                (s.nodes, s.edges) = (0, 0);
            }
        }
        Some(crate::postcondition::PossibleStop::Unknown) => {
            d.dump_states = None;
            d.dump_dot = None;
        }
    }
    let _ = std::fs::remove_file(stage);
    Ok(())
}

/// The stop for a simulation whose behavior failed on an error its CONSTRAINT or
/// ACTION_CONSTRAINT raised on a successor (`raised`, from the verdict before `--tlc-ints`
/// explained it). TLC's simulator checks that successor's invariants and `[][A]_v` conjuncts
/// before the constraints, which warpspec's build checks only after them, so with any to
/// check (`successor_checks`) its answer is not surely TLC's. The CPU runners, Metal's trace
/// and CUDA's replay all name the stage, so this one check covers every simulator
fn simulated_constraint_error(
    raised: Option<(CheckStage, Option<String>)>,
    successor_checks: bool,
) -> Result<(), Stop> {
    let Some((stage, action)) = raised else {
        return Ok(());
    };
    let constraint = match stage {
        CheckStage::Next => return Ok(()),
        // with nothing TLC checks on the successor first, its error is the first TLC meets too
        _ if !successor_checks => return Ok(()),
        CheckStage::Constraint => "CONSTRAINT",
        CheckStage::ActionConstraint => "ACTION_CONSTRAINT",
    };
    let action = action.as_deref().unwrap_or("Next");
    Err(Stop::new(
        StopKind::Runner,
        format!(
            "the simulation stopped on an error the {constraint} raised on a successor of action {action}: TLC's simulator checks that successor's invariants and action properties before its {constraint}, and warpspec checks them after it, so warpspec cannot answer as TLC does"
        ),
    )
    .classified(warpspec_abi::wire::StopDisposition::Unsettled).with_hint("check the spec without -simulate, whose search checks the constraints before the invariants as TLC's does"))
}

/// The stop of a breadth-first or depth-first check whose invariant failed to evaluate on a
/// successor where no pass told what TLC's replay of the step meets first, which gives
/// TLC's exit: warpspec never reports TLC's 76 in its place
fn unsettled_replay(draft: &Draft, verdict: &Verdict) -> Option<Stop> {
    if let Verdict::Error(EvalError::ContinuedInvariant { name, raised }) = verdict {
        return raised.unsettled(name).map(|why| {
            Stop::new(StopKind::Runner, why)
                .classified(warpspec_abi::wire::StopDisposition::Unsettled)
        });
    }
    let Verdict::Error(EvalError::Invariant { name, replay }) = verdict else {
        return None;
    };
    let (mode, hint) = match draft.mode {
        Mode::Exhaustive => (
            CheckMode::Bfs,
            "check this spec with --cpu-backend interp, or with TLC",
        ),
        // the interpreter runs no depth-first search
        Mode::Dfid => (CheckMode::Dfid, "check this spec with TLC"),
        Mode::Simulate => return None,
    };
    let why = replay.unsettled(mode)?;
    Some(
        Stop::unsettled(format!(
                "evaluating invariant {name} failed on a successor, and {UNSETTLED_REPLAY}, which gives TLC's exit: {why}"
            ),
        )
        .with_hint(hint),
    )
}

/// The stop of a breadth-first check whose `Next` or `[][A]_v` action-property error has an
/// unsettled class (`Raised::Unknown`, core exit 75 vs standard-module exit 255) after any
/// bounded tier-0 recheck could not settle it: warpspec never guesses TLC's exit code
fn unsettled_error_class(draft: &Draft, verdict: &Verdict) -> Option<Stop> {
    use warpspec_abi::check_order::DoNextError;
    let reported = verdict.reported();
    let what = match reported.as_ref() {
        Verdict::Error(EvalError::Next {
            action,
            raised,
            keep_call_stack,
            ..
        }) if DoNextError::Next
            .repeated_exit(draft.mode.into(), *keep_call_stack, raised.kind())
            .is_none() =>
        {
            match action {
                Some(a) => format!("evaluating action {a}"),
                None => "computing a successor".to_string(),
            }
        }
        Verdict::Error(EvalError::ActionProperty {
            property,
            raised,
            keep_call_stack,
            ..
        }) if DoNextError::ActionProperty
            .repeated_exit(draft.mode.into(), *keep_call_stack, raised.kind())
            .is_none() =>
        {
            format!("evaluating action property {property}")
        }
        _ => return None,
    };
    Some(
        Stop::unsettled(format!(
            "{what} encountered an evaluation error. TLC's evaluation order may affect \
                 whether it raises the error or which exit code it returns (core exit 75 vs \
                 standard-module exit 255), so the check stops rather than guess TLC's exit code"
        ))
        .with_hint("check this spec with --cpu-backend interp, or with TLC"),
    )
}

/// Turns an invariant verdict whose level also overflowed computing a successor into that
/// overflow, dropping the invariant's trace, which a wider layout's search might not take,
/// and gives the failed invariant's name
fn unsettled_level(draft: &mut Draft, verdict: &mut Verdict) -> String {
    let failed = match &*verdict {
        Verdict::Violated { property } => property.clone(),
        Verdict::Error(
            EvalError::Invariant { name: n, .. } | EvalError::PrunedInvariant { name: n, .. },
        ) => n.clone(),
        _ => unreachable!("a same-level cause names a failed invariant"),
    };
    *verdict = Verdict::EncodingLimit(OverflowSite::Next {
        action: None,
        site: None,
    });
    draft.clear_trace();
    failed
}

/// Whether this breadth-first stop must be refused because warpspec cannot match TLC's stop,
/// cannot give TLC's totals at it, or cannot tell whether TLC fails rebuilding its trace
fn unknown_stop(draft: &Draft, verdict: &Verdict) -> Option<(bool, String)> {
    let unknown = draft
        .rebuild
        .as_ref()
        .map(|r| r.kind)
        .filter(|k| k.unknown());
    let unknown_rebuild = unknown.is_some();
    let why = match (&draft.stopped_bfs, unknown) {
        (Some(StopTotals::Unknown(why)), _) => Some(why.clone()),
        (_, Some(_)) => Some(
            "whether TLC fails rebuilding the counterexample's last step is not known".to_string(),
        ),
        _ => None,
    }?;
    let action_prop = matches!(verdict, Verdict::PropertyViolated { kind, .. } if kind == "action");
    if (!unknown_rebuild && verdict.stats().is_some() && !action_prop)
        || draft.mode != Mode::Exhaustive
        || matches!(verdict, Verdict::Stopped(_) | Verdict::EncodingLimit(_))
    {
        return None;
    }
    Some((unknown_rebuild, why))
}

/// Refuses a breadth-first stop when warpspec cannot match TLC's stop, cannot give TLC's
/// totals at it, or cannot tell whether TLC fails rebuilding its counterexample's last step,
/// before trace formatting, trace dumps, or postconditions run on a verdict TLC does not make
fn resolve_unknown_stop(draft: &mut Draft, verdict: &mut Verdict) {
    let Some((unknown_rebuild, why)) = unknown_stop(draft, verdict) else {
        return;
    };
    let found = crate::report::describe(verdict);
    let found = found.strip_prefix("Error: ").unwrap_or(&found);
    let message = if unknown_rebuild {
        format!("{}: {why}", found.trim_end_matches('.'))
    } else {
        format!(
            "{}, but warpspec cannot give TLC's totals where its search stopped: {why}",
            found.trim_end_matches('.')
        )
    };
    draft.trace = None;
    draft.lasso_trace = None;
    draft.trace_text = None;
    draft.trace_bare_end = false;
    draft.rebuild = None;
    draft.view_error = None;
    draft.alias = None;
    draft.postcondition = None;
    draft.stopped_bfs = None;
    draft.trace_dumps.clear();
    *verdict = Stop::new(StopKind::Runner, message)
        .classified(warpspec_abi::wire::StopDisposition::Unsettled)
        .into();
}

/// Settings the post-search generator passes read from `run`
struct AfterContext<'a> {
    opts: &'a CheckOptions,
    postconditions: bool,
    unsettled: bool,
    hide_trace: bool,
}

/// The generator's passes over a finished check: TLC's integer errors, search-time `_POSSIBLE`
/// witness replay, the ALIAS or `-view`, and the post-search finalizers, which stop the check
/// when its generator can no longer evaluate them
fn after_search(
    gate: &mut warpspec_abi::effect_gate::EffectGate,
    ctx: &AfterContext<'_>,
    check: &AfterCheck,
    trace_output: &mut crate::trace_dump::TraceOutput,
    pending: &mut Option<Vec<crate::trace_dump::Rendered>>,
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<(), Stop> {
    if matches!(verdict, Verdict::Stopped(_)) {
        return Ok(());
    }
    let opts = ctx.opts;
    let log = opts.diagnostics.possible_log.as_deref();
    let needs_replay = crate::postcondition::witness_scope(draft.mode, verdict, log.is_some())
        .is_some()
        || crate::explain::applies(
            verdict,
            draft.stopped_bfs.as_ref(),
            opts.generator.ints == Ints::Tlc,
        )
        || ((trace_output.view || crate::alias::configured(&check.cfg).is_some())
            && (draft.trace.is_some()
                || draft.lasso_trace.is_some()
                || matches!(verdict, Verdict::Violations { .. })));
    let mut replay =
        if needs_replay && (!unresolved(verdict) || matches!(verdict, Verdict::EncodingLimit(_))) {
            Some(gate.ordered_replay().map_err(refused)?)
        } else {
            None
        };
    let result = replay_search(replay.as_mut(), ctx, check, trace_output, draft, verdict);
    if let Some(replay) = replay {
        let outcome = if result.is_err() || unresolved(verdict) || draft.view_error.is_some() {
            ReplayOutcome::CancelsFinalizers
        } else {
            ReplayOutcome::Kept
        };
        gate.finish_replay(replay, outcome)
            .map_err(|r| refused(r.error))?;
    }
    let Some(plan) = result? else { return Ok(()) };
    // an initial violation keeps its original state, later steps use ALIAS. A hidden trace is
    // dumped nowhere, the POSTCONDITIONs' place for the dumps included
    let dumps = pending.insert(match ctx.hide_trace {
        true => Vec::new(),
        false => trace_output.render(&opts.generator.libs, draft, verdict),
    });
    if plan == crate::postcondition::Plan::WitnessAndFinalizers
        && !unresolved(verdict)
        && draft.view_error.is_none()
    {
        let mut post = Some(gate.run_postcondition().map_err(refused)?);
        let result = crate::postcondition::apply_finalizers(
            &mut post,
            &opts.diagnostics,
            check,
            log,
            dumps,
            draft,
            verdict,
        );
        gate.finish_postcondition(post.ok_or_else(|| refused("missing postcondition owner"))?)
            .map_err(|r| refused(r.error))?;
        result?;
    }
    Ok(())
}

fn replay_search(
    replay: Option<&mut warpspec_abi::effect_gate::OrderedReplay>,
    ctx: &AfterContext<'_>,
    check: &AfterCheck,
    trace_output: &mut crate::trace_dump::TraceOutput,
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<Option<crate::postcondition::Plan>, Stop> {
    let opts = ctx.opts;
    let log = opts.diagnostics.possible_log.as_deref();
    // every backend's trace is in the draft by now, so one pass explains them all, over the
    // states' own variables, before witness replay or the ALIAS reads them; pruned-successor
    // invariant errors also run here without `--tlc-ints` to classify Assert (14), module
    // EvalException (255) and core errors (75)
    // a simulation's error raised in CONSTRAINT or ACTION_CONSTRAINT, before `--tlc-ints`
    // rewrites it
    let raised = match &*verdict {
        Verdict::Error(EvalError::Next { action, stage, .. }) if draft.mode == Mode::Simulate => {
            Some((*stage, action.clone()))
        }
        _ => None,
    };
    let tlc_ints = opts.generator.ints == Ints::Tlc;
    if !ctx.unsettled && crate::explain::applies(verdict, draft.stopped_bfs.as_ref(), tlc_ints) {
        crate::explain::apply(check, draft, verdict, tlc_ints)?;
    }
    // tier 0 already evaluated `_POSSIBLE` predicates during its search in TLC's order, so it
    // needs no search-time witness replay (only post-search finalizers when TLC runs them)
    let needs_witness_replay = log.is_some() && draft.possible_registers.is_none();
    let stop_unknown = unknown_stop(draft, verdict).is_some();
    let plan = match crate::postcondition::AfterSearch::for_run(
        draft.mode,
        verdict,
        needs_witness_replay,
        ctx.postconditions,
        draft
            .rebuild
            .as_ref()
            .is_some_and(|r| r.kind.blocks_finalizers())
            || stop_unknown,
        draft.then_deadlocked,
    ) {
        crate::postcondition::AfterSearch::Nothing => {
            resolve_unknown_stop(draft, verdict);
            return Ok(None);
        }
        crate::postcondition::AfterSearch::Format(plan) => plan,
    };
    if raised.is_some() {
        // TLC's simulator checks each successor's INVARIANTs, and the `[][A]_v` conjuncts of
        // its PROPERTIES unless --skip-liveness, before the constraints
        let cfg = warpspec_syntax::cfg::parse_file(&check.cfg)
            .map_err(|e| Stop::new(StopKind::Config, format!("{}: {e}", check.cfg.display())))?;
        let successor_checks = !cfg.invariants.is_empty()
            || (!opts.generator.skip_liveness && !cfg.properties.is_empty());
        simulated_constraint_error(raised, successor_checks)?;
    }
    // search-time `_POSSIBLE` witness replay runs before trace formatting, unknown-rebuild
    // refusal, and post-search finalizers whenever post-search finalizers are skipped (e.g. a
    // trace rebuild error, an unknown rebuild/stop, or a search error), so a rebuild problem
    // never hides an earlier `_POSSIBLE` stop
    let preempted = match plan {
        crate::postcondition::Plan::WitnessOnly(scope) => {
            crate::postcondition::replay_witnesses(check, scope, log, draft, verdict)?
        }
        crate::postcondition::Plan::None | crate::postcondition::Plan::WitnessAndFinalizers => {
            false
        }
    };
    if ctx.unsettled || preempted {
        return Ok(None);
    }
    resolve_unknown_stop(draft, verdict);
    if matches!(verdict, Verdict::Stopped(_)) {
        return Ok(None);
    }
    let alias = crate::alias::configured(&check.cfg).filter(|_| !draft.interpreted_finalizers);
    let scope_before_format =
        crate::postcondition::witness_scope(draft.mode, verdict, needs_witness_replay);
    let view = warpspec_syntax::cfg::parse_file(&check.cfg).is_ok_and(|c| c.view.is_some());
    if let Some(name) = alias {
        let run = AliasRun {
            name,
            check: check.clone(),
            unaliased: match (trace_output.view && view, trace_output.diff) {
                (false, _) => Unaliased::Variables,
                (true, false) => Unaliased::View,
                (true, true) => Unaliased::ViewDiffed,
            },
        };
        crate::alias::apply(replay, &run, draft, verdict)?;
    } else if trace_output.view && view {
        // TLC's -view prints the states as the cfg's VIEW of them, unless an ALIAS prints
        // them, and diffs them over their variables, so the view diffs them here
        let diff = trace_output.diff.then_some(opts.simulate.is_none());
        let diffed = crate::alias::apply_view(check, diff, draft, verdict)?;
        trace_output.diff &= !diffed;
    }
    // a witness failure can precede the failure that stopped trace formatting
    if (matches!(verdict, Verdict::Stopped(_)) || draft.view_error.is_some())
        && plan == crate::postcondition::Plan::WitnessAndFinalizers
        && let Some(scope) = scope_before_format
    {
        crate::postcondition::replay_witnesses(check, scope, log, draft, verdict)?;
    }
    Ok(Some(plan))
}

/// The last run that stopped on an overflow, kept while the wider layouts tried after it
/// fail to generate: its report, the flags it ran under, and the rooms left to try
struct Narrow {
    draft: Draft,
    verdict: Verdict,
    after: Option<AfterCheck>,
    flags: GenFlags,
    cause: Option<widen::Cause>,
    rest: Vec<widen::Room>,
}

/// The rooms the next run of the check may get for an overflow at `cause`, in the order
/// they are tried; `Err(None)` when auto-widening is off, else `Err` says why no wider layout
/// is tried
fn next_room(
    opts: &CheckOptions,
    verdict: &Verdict,
    log: &widen::Log,
    cause: &widen::Cause,
) -> Result<Vec<widen::Room>, Option<String>> {
    // an error TLC raises, a value of a kind the encoding lacks, or a successor forked past
    // what a run counts, is no layout's to hold
    let fixed = matches!(cause, widen::Cause::EvalError | widen::Cause::Fork)
        || matches!(cause, widen::Cause::Site(s) if matches!(s.kind, widen::SiteKind::Value | widen::SiteKind::Fingerprint | widen::SiteKind::RuntimeEffect | widen::SiteKind::InvariantEffect));
    if !opts.auto_widen || fixed {
        return Err(None);
    }
    if opts.checkpoint.is_some() {
        return Err(Some(
            "a checkpoint holds states of one layout, so --checkpoint and --recover never widen it; pass a larger --int-bits or --seq-words, or --seq-cap-room, from the start".into(),
        ));
    }
    // a --continue search goes on past every violation, so on a spec with no bound a wider
    // rerun would search until the table fills, where this one has violations to report; it
    // lists the overflow it skipped, so the search is known to be incomplete
    if let Verdict::Violations { found, .. } = verdict
        && found
            .all()
            .iter()
            .any(|f| f.failure != Failure::EncodingOverflow(None))
    {
        return Err(Some(
            "--continue had found violations already, and a wider search past the overflow may not end; pass a larger --int-bits or --seq-words, or --seq-cap-room, to search past it".into(),
        ));
    }
    if log.steps.len() >= widen::MAX_WIDENINGS {
        return Err(Some(format!(
            "it was widened {} times already",
            widen::MAX_WIDENINGS
        )));
    }
    // the last widening left this check's bound where it was, so the flag does not set it;
    // a cut's own refusal says why once `--seq-cap-room` is set
    if let (widen::Cause::Site(s), Some(last)) = (cause, log.steps.last())
        && last.cause == *cause
        && s.kind != widen::SiteKind::Cut
    {
        return Err(Some(format!(
            "{}, which the last widening did not move",
            cause.describe()
        )));
    }
    widen::Room::of(&opts.generator)
        .choices(cause)
        .map_err(Some)
}

/// Where tier 0's cold check stands across the runs of one check
enum Cold {
    /// The first run has not started
    Pending,
    /// The first run handed the spec to the compiled pipeline, leaving this record of why,
    /// which every later run's report keeps
    HandedOn(Option<crate::interp::Tier0>),
}

/// What answered one run of a check
enum Ran {
    /// Tier 0's cold check, or an option refused before either tier ran: final, never
    /// widened or handed to the fallback
    Settled(Verdict),
    /// The compiled pipeline, whose overflow may widen and whose refusal or unsettled
    /// overflow goes to tier 0's fallback
    Compiled(Verdict),
}

/// Runs the check into `report` with the check's `generator`, setting `after` once the
/// generator and the inputs that evaluate the finished check's traces and POSTCONDITIONs are
/// known; a cold check, or `--cpu-backend interp`, runs the tier-0 interpreter on the first
/// run only
fn run_into(
    opts: &CheckOptions,
    generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
    cold: &mut Cold,
    generate: bool,
) -> Ran {
    // the options are refused alike whichever tier checks the spec
    if let Err(s) = check_options_with_generate(opts, generate) {
        return Ran::Settled(Verdict::Stopped(s));
    }
    let race = match cold {
        Cold::Pending => {
            let first = crate::interp::before(opts, generate, generator, report, after);
            *cold = Cold::HandedOn(report.tier0.clone());
            match first {
                Ok(Some(v)) => return Ran::Settled(v),
                Err(s) => return Ran::Settled(Verdict::Stopped(s)),
                Ok(None) => crate::interp::Race::after_cold(report),
            }
        }
        Cold::HandedOn(t) => {
            report.tier0 = t.clone();
            None
        }
    };
    let raced = race.is_some();
    let ran = match prepare_with_generate(opts, generator, report, after, race, generate) {
        Ok(Prep::Ready(ready)) => Ran::Compiled(
            run_ready(
                opts,
                report,
                *ready,
                generate,
                &generator.effects,
                after.as_mut(),
            )
            .unwrap_or_else(Verdict::Stopped),
        ),
        Ok(Prep::Done(v)) => Ran::Compiled(v),
        Ok(Prep::Settled(v)) => Ran::Settled(v),
        Err(s) => Ran::Compiled(Verdict::Stopped(s)),
    };
    // the race ran tier 0 again, and what it handed on is what every later run keeps
    if raced {
        *cold = Cold::HandedOn(report.tier0.clone());
    }
    ran
}

/// Spawns the simulation runner with explicit `WARPSPEC_SIMULATE_GENERATE` control so
/// `-generate` enables single-successor mode and an inherited `WARPSPEC_SIMULATE_GENERATE`
/// variable cannot hijack an explicit `--simulate` / `-simulate` run
fn run_simulate_runner(
    exe: &Exe,
    plan: &RunPlan,
    generate: bool,
) -> Result<runner::RunOutput, Stop> {
    let mut cmd = runner::command_for(exe, plan);
    if generate {
        cmd.env("WARPSPEC_SIMULATE_GENERATE", "1");
    } else {
        cmd.env_remove("WARPSPEC_SIMULATE_GENERATE");
    }
    let start = Instant::now();
    let runner = PathBuf::from(cmd.get_program());
    let filter: crate::proc::LineFilter = crate::progress::runner_line;
    let out = crate::proc::output_filtered(&mut cmd, filter)
        .map_err(|e| Stop::new(StopKind::Runner, format!("run {}: {e}", runner.display())))?
        .1;
    Ok(runner::RunOutput {
        summary: None,
        success: out.status.success(),
        stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        seconds: start.elapsed().as_secs_f64(),
    })
}

/// [`run_into`] through a compiled runner, once [`prepare`] made it `ready`, which keeps the
/// scratch space the runner reads until this function returns
fn run_ready(
    opts: &CheckOptions,
    report: &mut Draft,
    mut ready: Ready,
    generate: bool,
    effects: &crate::effects::CheckEffects,
    after: Option<&mut AfterCheck>,
) -> Result<Verdict, Stop> {
    let (exe, gpu, cache) = (&ready.exe, ready.gpu, &ready.cache);
    let cuda_found = ready.cuda_found.take();
    if opts.build_only {
        return Ok(Verdict::Built);
    }
    // set for the search, whose live header prints TLC's warning from it, and cleared below
    // unless the liveness pass ran
    report.symmetry_liveness = ready.symmetry_liveness.take();
    if let Some(run) = report.symmetry_liveness.as_ref().filter(|r| r.announced()) {
        note_to(report, opts, run.note());
    }

    let mut plan = run_plan(opts, gpu);
    if report.no_next_action
        && let Search::Bfs(bfs) = &mut plan.search
    {
        // TLC stops at level 1 on TLC_STATES_AND_NO_NEXT_ACTION even under -continue,
        // without expanding states through Next's synthetic error slot
        bfs.continue_search = false;
    }
    // a cached model from an older generator writes no `invariant_failed`, so the zero-rustc
    // backends would report only the first invariant an initial state fails
    if opts.continue_search && !report.no_next_action && !ready.runner.invariant_failed {
        return Err(Stop::new(
            StopKind::Generation,
            "unsupported: the generated model has no invariant_failed, so --continue would report only the first invariant an initial state fails".to_string(),
        )
        .classified(warpspec_abi::wire::StopDisposition::Unsupported)
        .with_hint("re-run with --no-cache or clear the cache with `warpspec cache clean`"));
    }
    // every expansion shares the same TLC registers
    if ready.runner.one_worker == Some(true) && plan.threads > 1 {
        plan.threads = 1;
        report.threads = Some(1);
        note_to(
            report,
            opts,
            "the model writes TLC's registers with TLCSet, so the search runs on one worker, as TLC's does".to_string(),
        );
    }
    // the cache is on a disk the user chose for builds, where /tmp may be memory; never pass a
    // symlinked or non-directory `v1/spill` to the runner or orphan spill cleanup
    if let Search::Bfs(b) = &mut plan.search {
        b.auto_spill_dir = cache.verified_spill_dir();
        b.symmetry_liveness = report.symmetry_liveness.as_ref().map_or_default(|r| r.mode);
    }
    // a GPU simulation's failing behavior, walked again alone for its trace
    if let (Search::Simulate(sim), Some(behavior)) =
        (&plan.search, cuda_found.as_ref().and_then(|f| f.replay))
    {
        plan.search = Search::Replay {
            sim: sim.clone(),
            behavior,
        };
        plan.threads = 1;
    }
    crate::progress::search_starts(report);
    let output = match if generate {
        run_simulate_runner(exe, &plan, true)
    } else if opts.simulate.is_some() && std::env::var_os("WARPSPEC_SIMULATE_GENERATE").is_some() {
        run_simulate_runner(exe, &plan, false)
    } else {
        runner::run(exe, &plan)
    } {
        Ok(o) => o,
        Err(e) => {
            report.symmetry_liveness = None;
            return without_trace(
                opts,
                report,
                cuda_found.as_ref(),
                e,
                "the CPU runner that reconstructs it did not run: ",
            );
        }
    };
    let mut parsed = output.parse_outcome(&report.overflow_sites);
    // the runner names an overflow beside the invariant a level failed in its typed stop record,
    // whose successor may fail an invariant TLC checks first
    let rerun_overflow = parsed.level_overflow;
    report.level_overflow = rerun_overflow;
    if opts.continue_search && !report.no_next_action {
        continued(report, opts, &mut parsed.verdict);
    }
    // a CUDA check reran the CPU runner for the trace, and keeps the GPU search's log
    let found_overflow = cuda_found.as_ref().is_some_and(|f| f.level_overflow);
    let sim_replay = cuda_found.as_ref().is_some_and(|f| f.replay.is_some());
    let settled = cuda_found.map(|f| f.settle(&parsed)).transpose()?;
    // a rerun that kept another state for a view traced another failure, if any
    if settled.as_ref().is_none_or(|s| s.traced) {
        if let (Some(check), Some(regs)) = (after, parsed.recovery_regs) {
            check.regs = Some(
                regs.into_iter()
                    .map(|(id, value)| (id, value.to_string()))
                    .collect(),
            );
        }
        report.rebuild = parsed.trace_rebuild.map(crate::report::Rebuild::of);
        report.trace = parsed.trace;
        report.lasso_trace = parsed.lasso_trace;
        report.trace_text = parsed.trace_text;
        report.then_deadlocked = parsed.then_deadlocked;
    }
    if let Some(s) = settled {
        if sim_replay {
            crate::gpu_sim::adjust_next_overflow_generated(report, &s.verdict);
        }
        // a rerun that traced none of the GPU's failure says nothing of the GPU's level, so
        // the layout widens by the GPU search's own overflow
        report.level_overflow = if s.traced {
            rerun_overflow
        } else {
            found_overflow
        };
        for n in s.notes {
            note_to(report, opts, n);
        }
        // a rerun that stopped on the same failure has counts that stand for TLC's totals
        // where the verdict carries none (or stopped mid-level on an action property)
        if s.traced
            && (s.verdict.stats().is_none()
                || matches!(s.verdict, Verdict::PropertyViolated { ref kind, .. } if kind == "action"))
        {
            report.stopped_bfs = parsed.stopped_bfs;
        }
        return Ok(s.verdict);
    }
    report.timings.run_s = output.seconds;
    if let Some(stats) = parsed.verdict.stats() {
        report.timings.search_s = stats.search.seconds;
    }
    if let (Some(sim), Some(run)) = (report.simulation.as_mut(), parsed.simulation) {
        report.timings.search_s = run.seconds;
        let completed = run.traces_completed;
        sim.run = Some(run);
        if let Some(prefix) = &sim.plan.file
            && completed > 0
        {
            let (zero_model, code_cache) = match (&ready.exe, &ready.sim_model) {
                (Exe::Zero { model, cache, .. }, _) => (
                    Some(model),
                    cache
                        .as_deref()
                        .and_then(|d| crate::zero_rustc::code_cache::CodeCache::new(d).ok()),
                ),
                (_, Some(model)) => (Some(model), None),
                _ => (None, None),
            };
            let Some(model) = zero_model else {
                return Err(Stop::new(
                    StopKind::Runner,
                    "-simulate file= requires a zero-rustc lowering to decode simulated behaviors",
                ));
            };
            let per_worker = sim.plan.num.map_or(1, |n| n.max(1).unsigned_abs());
            crate::sim_file::write_behaviors(
                prefix,
                &model.model,
                &model.description,
                code_cache.as_ref(),
                sim.plan.rng_seed(),
                sim.plan.depth,
                sim.plan.workers,
                per_worker,
                completed,
            )
            .map_err(|e| Stop::new(StopKind::Runner, format!("write -simulate file: {e:#}")))?;
        }
    }
    effects
        .lock()
        .search_prints(&mut report.prints, parsed.prints)?;
    effects
        .lock()
        .search_prints(&mut report.diagnostic_prints, parsed.stack_prints)?;
    report.runner_log = parsed.log;
    report.runner = parsed.raw;
    report.verification_trace = parsed.verification_trace;
    // the report says how the pass checked the PROPERTIES only once it ran, not when the
    // runner refused the run or stopped before it
    report.diagnostics = Diagnostics::parse(report.runner.as_ref());
    if report.diagnostics.extra.liveness.is_none() {
        report.symmetry_liveness = None;
    }
    report.stopped_dfid = parsed.stopped_dfid;
    report.stopped_bfs = parsed.stopped_bfs;
    if let Some(c) = report.diagnostics.coverage.as_mut() {
        c.list_untaken(&ready.actions);
    }
    crate::report::order_coverage(report);
    Ok(parsed.verdict)
}

/// A check made ready to run: the runner, built or found in the cache, and what the stages
/// before it left for the run
pub(crate) struct Ready {
    pub exe: Exe,
    pub runner: warpspec_trace::gen_meta::RunnerFeatures,
    /// The runner searches on the GPU
    pub gpu: bool,
    /// What a CUDA search found before the CPU runner reconstructs its trace
    pub cuda_found: Option<crate::cuda::Found>,
    pub cache: Cache,
    /// Next's actions in the order TLC's coverage lists them (`Generated::actions`)
    pub actions: Vec<String>,
    /// How the liveness pass decides temporal PROPERTIES under a SYMMETRY, when it meets them
    pub symmetry_liveness: Option<SymmetryRun>,
    /// Lowered zero-rustc model metadata for `-simulate file=PREFIX` when `exe` is `Exe::Built`
    pub sim_model: Option<runner::ZeroModel>,
    /// The generation's scratch space, where a `--no-cache` check keeps the model the runner
    /// reads, which lives until the runner is done
    _files: GenFiles,
}

/// Where preparing a check ends: a runner to run, or a verdict reached before one was needed
pub(crate) enum Prep {
    Ready(Box<Ready>),
    Done(Verdict),
    /// Tier 0's verdict, which its race with the generation reached first: final, as a cold
    /// check's is, never widened or handed to the fallback
    Settled(Verdict),
}

/// Refuses the options no check can honor, before either tier reads the spec: a `--lib`
/// that is no directory, diagnostics that conflict, or two dumps to one file
pub(crate) fn check_options_with_generate(opts: &CheckOptions, generate: bool) -> Result<(), Stop> {
    if let Some(dir) = opts.generator.libs.iter().find(|d| !d.is_dir()) {
        return Err(Stop::new(
            StopKind::Usage,
            format!("--lib {} is not a directory", dir.display()),
        ));
    }
    diagnostics_conflict(opts)?;
    spill_conflict(opts)?;
    let state_dump = opts.diagnostics.dump.as_ref().map(|d| d.path.as_path());
    if let Some(why) = opts.trace_output.collision(state_dump) {
        return Err(Stop::new(StopKind::Usage, why).with_hint("give each dump a file of its own"));
    }
    if opts.simulate.as_ref().is_some_and(|s| s.unbounded_depth) && spec_reads_tlc_config(opts) {
        return Err(Stop::new(
            StopKind::Usage,
            "-depth -1 cannot expose -1 via TLCGet(\"config\").depth; pass a positive depth when the spec reads TLCGet(\"config\")",
        ));
    }
    if generate && spec_reads_tlc_config(opts) {
        return Err(Stop::new(
            StopKind::Usage,
            "-generate cannot yet expose \"generate\" via TLCGet(\"config\").mode; remove TLCGet(\"config\") reads or wait for generator RunMode::Generate support",
        ));
    }
    Ok(())
}

/// Resolves the inputs, generates the model with the check's `generator` and builds (or
/// finds) what runs it, recording what it learns in `report`; `after` as for `run_into`. With
/// a `race`, tier 0 checks the spec again while the CPU's generation runs, and its verdict
/// stands where it reaches one first ([`crate::interp::race`])
pub(crate) fn prepare(
    opts: &CheckOptions,
    check_generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
    race: Option<crate::interp::Race>,
) -> Result<Prep, Stop> {
    prepare_with_generate(opts, check_generator, report, after, race, false)
}

fn prepare_with_generate(
    opts: &CheckOptions,
    check_generator: &mut generator::CheckGenerator,
    report: &mut Draft,
    after: &mut Option<AfterCheck>,
    race: Option<crate::interp::Race>,
    generate: bool,
) -> Result<Prep, Stop> {
    let usage = |m: String| Stop::new(StopKind::Usage, m);
    report.simulation = opts
        .simulate
        .clone()
        .map(|plan| Simulation { plan, run: None });
    let inputs = Inputs::resolve(&opts.spec, opts.cfg.as_deref())?;
    report.spec = Some(inputs.spec.clone());
    report.cfg = Some(inputs.cfg.clone());
    check_options_with_generate(opts, generate)?;
    // one generator for the whole check: its generation and every evaluation after the search
    let generator = check_generator.get()?;
    // --no-cache keeps nothing it builds, and so never trims what earlier checks cached
    let use_ = if opts.no_cache {
        CacheUse::Bypass
    } else {
        CacheUse::Reuse
    };
    let cache = Cache::locate_with(opts.cache_dir.as_deref(), opts.cache_max, use_)
        .map_err(|e| usage(format!("{e:#}")))?;
    let bundled =
        runtime::bundled(&cache).map_err(|e| Stop::new(StopKind::Build, format!("{e:#}")))?;
    let flags = gen_flags(opts);
    *after = Some(AfterCheck {
        spec: inputs.spec.clone(),
        cfg: inputs.cfg.clone(),
        flags: flags.clone(),
        bundled: bundled.clone(),
        cache: cache.clone(),
        assumed_io: None,
        interpreted: None,
        stored_sets: None,
        regs: None,
    });

    report.continue_search = opts.continue_search;
    let plan = GenPlan {
        generator,
        inputs: inputs.clone(),
        flags,
        bundled,
        cache: cache.clone(),
        no_cache: opts.no_cache,
    };
    // the default backend probes for a GPU, and falls back to the CPU on a machine without a
    // usable one; the CPU's generation runs beside the probe, skipping the constants' prints
    // and writes, as the check may not be the CPU's, and is dropped when a GPU is found
    let mut speculative = None;
    let choice = backend_choice(opts, report)?;
    // a race with tier 0 runs the CPU's generation as the probe's does, beside it
    let beside = choice == BackendChoice::Auto || (choice == BackendChoice::Cpu && race.is_some());
    if beside
        && opts.cpu_backend.wants_lowering()
        && matches!(
            check_generator.effects.lock().gate.startup(),
            warpspec_abi::effect_gate::StartupPhase::Pending
        )
    {
        let plan = plan.clone();
        let cancel = crate::proc::Cancel::default();
        let stop = cancel.clone();
        let tier0 = warpspec_interp::Cancel::default();
        let usable = tier0.clone();
        let racing = race.clone();
        let mut ledger = check_generator
            .effects
            .lock()
            .gate
            .speculative_ledger(SpeculativeRun::Generation);
        speculative = Some(Speculative {
            run: Some(std::thread::spawn(move || {
                let outcome = generate_for(&plan, &Backend::Cpu, true, Run::Speculative(&stop));
                if let (Some(race), Err(failure)) = (racing, &outcome)
                    && let Some(reason) = &failure.refusal
                {
                    race.refused(reason);
                }
                let generation = outcome.ok()?;
                for event in generation.generated.effects.events()? {
                    ledger.record(event);
                }
                let proof =
                    can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).ok()?;
                usable.cancel();
                Some(Box::new(Reusable { generation, proof }))
            })),
            cancel,
            tier0,
        });
    }
    let setup = GpuSetup {
        cache_root: &cache.base,
        nvrtc: nvrtc_consent(
            opts,
            std::env::var("WARPSPEC_INSTALL_NVRTC").ok().as_deref(),
            download::interactive(),
        ),
        progress: opts.progress,
        simulate: opts.simulate.is_some(),
        no_compiler: choice == BackendChoice::Auto && opts.cpu_backend.wants_lowering(),
        device: opts.device(),
    };
    let backend = match Backend::resolve(choice, setup) {
        Ok(b) => b,
        Err((gpu, NoGpu::Absent(b))) => {
            eligibility::no_gpu(opts, report, gpu, b)?;
            Backend::Cpu
        }
        Err((gpu, NoGpu::Unusable(b))) => {
            eligibility::off_gpu(opts, report, gpu, vec![b])?;
            Backend::Cpu
        }
    };
    if matches!(backend, Backend::Cpu) && opts.frontier.is_some() {
        // only the auto choice gets here: clap refuses --frontier with --cpu
        let n = "--frontier sizes the GPU frontier; the CPU run ignores it".to_string();
        note_to(report, opts, n);
    }
    describe(report, opts, &backend);
    if opts.dfid.is_some() && matches!(opts.threads, Threads::Fixed(n) if n.get() > 1) {
        note_to(
            report,
            opts,
            "--dfid searches on one thread, as TLC's -dfid does; --threads is ignored".to_string(),
        );
    }

    // a CPU check lowers the model for the zero-rustc backend unless rustc is asked for
    let zero = matches!(backend, Backend::Cpu) && opts.cpu_backend.wants_lowering();
    // the CPU's generation beside the probe is this check's when the probe fell back to it
    // and it skipped nothing; its deferred cache writes publish only now that the CPU path is
    // selected. Otherwise this check's own run prints and writes, once. A GPU check drops the
    // speculative thread without touching the cache
    let outcome = match (speculative.filter(|_| zero), race) {
        (Some(s), Some(race)) => {
            let tier0 =
                |ready| crate::interp::race(race, opts, check_generator, report, after, ready);
            match s.race(tier0) {
                Raced::Tier0(v) => return Ok(Prep::Settled(v)),
                Raced::Generation(outcome) => outcome,
            }
        }
        (Some(s), None) => s.finish(),
        (None, _) => None,
    };
    let generation = if let Some(reusable) = outcome
        && let Some(g) = adopt_speculative(reusable.generation, &plan, &backend, zero)
    {
        check_generator
            .effects
            .lock()
            .adopt_generation(reusable.proof)?;
        Ok(g)
    } else {
        let directive = check_generator.effects.lock().compiled()?;
        let run = match directive {
            StartupDirective::Perform(_) if opts.build_only => Run::Build,
            StartupDirective::Perform(_) => Run::Check,
            StartupDirective::AlreadyCommitted(_) => Run::Replay(check_generator.startup.as_ref()),
        };
        let (run, result) = match generate_for(&plan, &backend, zero, run) {
            Err(f) if matches!(run, Run::Build) && f.withheld => {
                (Run::Check, generate_for(&plan, &backend, zero, Run::Check))
            }
            r => (run, r),
        };
        let (effects, status) = match &result {
            Ok(g) => (&g.generated.effects, StartupStatus::Evaluated),
            Err(f) => (
                &f.effects,
                match f.verdict.as_ref() {
                    Verdict::Error(EvalError::Assumption(_)) => StartupStatus::Failed,
                    Verdict::Error(_) => StartupStatus::Evaluated,
                    _ => StartupStatus::Unresolved,
                },
            ),
        };
        // a dry build reports what a check would do, but performed none of it
        let dry = generator::Effects::Reported(Vec::new());
        let applied = if matches!(run, Run::Build) {
            &dry
        } else {
            effects
        };
        if let Err(stop) = check_generator.effects.lock().generation(applied, status) {
            // a missing startup record closes the owner but does not replace its diagnostic
            if let Err(f) = &result
                && let Verdict::Stopped(original) = f.verdict.as_ref()
            {
                return Err(original.clone());
            }
            return Err(stop);
        }
        result
    };
    let Generation {
        files,
        generated,
        model_src,
        inputs_hit,
        pending: _,
    } = match generation {
        Ok(g) => g,
        // TLC prints what came before the ASSUME it stops on, unless this mode cannot keep
        // TLC's Init check order (e.g. --simulate checks invariants before a CONSTRAINT error)
        Err(f) => {
            refuse_init_cut(opts, f.init_cut)?;
            if f.init_cut.before_first && report.mode == Mode::Exhaustive {
                report.stopped_bfs = Some(StopTotals::Compiled(BfsTotals {
                    depth: 0,
                    generated: 0,
                    distinct: 0,
                    queue: 0,
                    init: None,
                }));
            }
            report.set_startup_prints(
                check_generator
                    .startup
                    .as_ref()
                    .map_or(f.prints, |(_, prints)| prints.clone()),
            );
            return Ok(Prep::Done(*f.verdict));
        }
    };
    report.timings.generate_s = generated.seconds;
    // the evaluations after the check read a printed state as this model reads it
    if let Some(a) = after.as_mut() {
        a.stored_sets = Some(generated.stored_sets.clone());
    }
    // TLC ran the ASSUMEs' processes once, so the evaluations after the check replay what
    // this generation saw them give; a record that cannot be read would run them again
    if let (Some(a), Some(record)) = (after.as_mut(), &generated.io_record) {
        let text = std::fs::read_to_string(record).map_err(|e| {
            Stop::generation_fault(format!(
                "read the generation's I/O record {}: {e}",
                record.display()
            ))
        })?;
        a.assumed_io = Some(serde_json::from_str(&text).map_err(|e| {
            Stop::generation_fault(format!(
                "parse the generation's I/O record {}: {e}",
                record.display()
            ))
        })?);
    }
    if check_generator.startup.is_none()
        && let Some(record) = after.as_ref().and_then(|a| a.assumed_io.as_ref())
    {
        check_generator.startup = Some((record.clone(), generated.prints.clone()));
    }
    // the summary states the cfg's deadlock check, which --no-deadlock overrides at run time
    report.model_summary = generated.summary.as_ref().map(|s| {
        if opts.no_deadlock {
            s.replace(
                "deadlock check true",
                "deadlock check false (--no-deadlock)",
            )
        } else {
            s.clone()
        }
    });
    for n in &generated.notes {
        note_to(report, opts, n.clone());
    }
    // only the breadth-first search records a graph for the liveness pass; the others check the
    // PROPERTIES on concrete behaviors or refuse temporal ones
    let liveness_pass = opts.simulate.is_none()
        && opts.dfid.is_none()
        && opts.checkpoint.is_none()
        && !opts.continue_search;
    // announced once a search runs, so a refused or --build-only check says nothing of it
    let symmetry_liveness = opts
        .symmetry_liveness
        .filter(|_| liveness_pass)
        .and_then(|r| SymmetryRun::resolve(r, generated.under_symmetry.as_ref()));
    // the generator settled where TLC's search of the initial states stops and left out
    // what follows, which TLC's -continue checks too, and which its -dfid and -simulate,
    // computing all of Init first, partly do
    refuse_init_cut(opts, generated.init_cut)?;
    report.set_startup_prints(generated.prints.clone());
    report.overflow_sites = generated.sites.clone();
    report.no_next_action = generated.no_next_action;

    // what keeps the model off its GPU (liveness PROPERTIES, what the lowering refused) sends
    // it to the CPU before anything is built for the GPU
    let backend = match backend.gpu() {
        Some(gpu) => {
            let blockers = generated
                .gpu_blockers
                .clone()
                .expect("a GPU check's generation, run or recorded, holds its blockers");
            // a simulation checks the PROPERTIES on each behavior, on the CPU
            let blockers = match &opts.simulate {
                Some(sim) => crate::gpu_sim::for_simulation(blockers, sim.seed),
                None => blockers,
            };
            if blockers.is_empty() {
                backend
            } else {
                eligibility::off_gpu(opts, report, gpu, blockers)?;
                describe(report, opts, &Backend::Cpu);
                Backend::Cpu
            }
        }
        None => backend,
    };

    // the Metal search, and its counterexample trace, need no runner; the NVRTC search needs
    // the CPU one only to reconstruct the trace of a violation it found, with its verdict in
    // hand
    #[cfg(all(feature = "metal", target_os = "macos"))]
    let pipelines = (!opts.no_cache)
        .then(|| cache.model_cache_dir(&crate::metal::cache_key(&generated.digest)));
    #[cfg(all(feature = "metal", target_os = "macos"))]
    let (backend, metal_found) = match crate::metal::stage(
        opts, &files.msl, &model_src, pipelines, report, backend, &cache,
    )? {
        crate::metal::Stage::Done(v) => return Ok(Prep::Done(v)),
        crate::metal::Stage::Then(b) => (b, None),
        crate::metal::Stage::Trace(f) => (Backend::Cpu, Some(f)),
    };
    #[cfg(not(all(feature = "metal", target_os = "macos")))]
    let metal_found: Option<crate::cuda::Found> = None;
    // a GPU's failure stands through the CPU rerun that traces it, whichever GPU found it
    let (backend, cuda_found) =
        match crate::cuda::stage(opts, &files.cu, &model_src, report, backend, &cache)? {
            crate::cuda::Stage::Done(v) => return Ok(Prep::Done(v)),
            crate::cuda::Stage::Then(b, f) => (b, f.or(metal_found)),
        };

    // cuda-oxide's refusal of the kernels is the GPU's limit, so the CPU runner builds instead
    let mut backend = backend;
    // why a CPU check builds the rustc runner, for the error when there is no cargo
    let why_rustc = match opts.cpu_backend {
        CpuBackendChoice::Rustc => {
            format!(
                "--cpu-backend rustc or {}=rustc asks for it",
                crate::cpu_backend::ENV
            )
        }
        _ => "the model was generated for the GPU, which handed it to the CPU".to_string(),
    };
    let (built, key, model_dir) = loop {
        let arch = runner_arch(&backend).expect("the Metal stage hands over to the CPU");
        let key = runner::cache_key(&arch, &generated.digest, &runtime::shared_host_dir(&cache));
        let model_dir = if opts.no_cache {
            files.scratch.path().to_path_buf()
        } else {
            cache.model_dir(&key)
        };
        if !opts.no_cache
            && let Backend::Gpu(tc) = &backend
            && tc.oxide().is_some()
        {
            cache.protect(&cache.oxide_target_dir(&tc.arch));
        }
        if !opts.no_cache {
            match store_model(&cache, &cache.model_cache_dir(&key), &model_src, &inputs) {
                Ok(wrote) => {
                    cache.protect(&model_dir);
                    if wrote {
                        cache.note_write();
                    }
                }
                Err(stop) => {
                    return without_trace(opts, report, cuda_found.as_ref(), stop, "")
                        .map(Prep::Done);
                }
            }
        }

        // a CUDA violation's trace, from the search's rerun or a simulation's replay, comes
        // from the zero-rustc runner like any CPU check's, so it needs no cargo either; only
        // --cpu-backend rustc builds the rustc runner for the CPU
        if matches!(backend, Backend::Cpu) && opts.cpu_backend.wants_lowering() {
            let stage = if zero {
                zero_rustc_stage(opts, &generated, &files.cpu, &model_dir, &cache)
            } else {
                // a GPU check handed the model to the CPU, so its generation lowered it for
                // the GPU only: lower it for the zero-rustc backend now
                let dir = files.scratch.path().join("zero");
                let zfiles = zero_rustc::ModelFiles::in_dir(&dir);
                match lower_for_cpu(&plan, &zfiles, &generated) {
                    Ok(g) => zero_rustc_stage(opts, &g, &zfiles, &model_dir, &cache),
                    Err(why) => Err(zero_unavailable(opts, why)),
                }
            };
            match stage {
                Ok(p) => break (p, key, model_dir),
                Err(stop) => {
                    return without_trace(opts, report, cuda_found.as_ref(), stop, "")
                        .map(Prep::Done);
                }
            }
        }

        let gpu = match &backend {
            Backend::Gpu(tc) => Some(tc),
            _ => None,
        };
        let built = runner::ensure(&BuildPlan {
            runtime: generated.runner.one_worker.is_some(),
            cache: &cache,
            model_dir: &model_dir,
            gpu,
            progress: opts.progress,
        });
        let cpu = matches!(backend, Backend::Cpu).then_some(CpuBackend::Rustc);
        match (built, &cuda_found) {
            (Ok(b), _) => {
                let p = Prepared {
                    runner: generated.runner,
                    exe: Exe::Built(b.path),
                    cached: b.cached,
                    build_seconds: b.build_seconds,
                    cpu,
                };
                break (p, key, model_dir);
            }
            (Err(BuildError::NoCargo), found) => {
                return without_trace(opts, report, found.as_ref(), no_cargo(&why_rustc), "")
                    .map(Prep::Done);
            }
            (Err(BuildError::Kernels(stop)), _) => {
                let b = Blocker::new(
                    Kind::KernelCompile,
                    format!(
                        "cuda-oxide could not compile the model's kernels: {}",
                        stop.message
                    ),
                    "none in the spec: a spec TLC accepts that stops here is a bug in warpspec's CUDA kernels or toolchain, worth reporting with the spec and this message",
                );
                eligibility::off_gpu(opts, report, Gpu::Cuda, vec![b])?;
                backend = Backend::Cpu;
                describe(report, opts, &backend);
            }
            (Err(BuildError::Other(e)), found) => {
                return without_trace(
                    opts,
                    report,
                    found.as_ref(),
                    e,
                    "the CPU runner that reconstructs it did not build: ",
                )
                .map(Prep::Done);
            }
        }
    };
    let gpu = matches!(backend, Backend::Gpu(_));
    report.cpu_backend = built.cpu;
    report.cache = Some(CacheInfo {
        key: key.clone(),
        inputs_hit,
        hit: built.cached,
        dir: (!opts.no_cache).then(|| model_dir.clone()),
    });
    report.timings.build_s = built.build_seconds;
    let sim_model = if matches!(built.exe, Exe::Built(_))
        && opts.simulate.as_ref().is_some_and(|s| s.file.is_some())
    {
        let dir = files.scratch.path().join("sim_file");
        let zfiles = zero_rustc::ModelFiles::in_dir(&dir);
        lower_for_cpu(&plan, &zfiles, &generated)
            .ok()
            .map(|_| runner::ZeroModel {
                model: zfiles.rust,
                description: zfiles.description,
            })
    } else {
        None
    };
    Ok(Prep::Ready(Box::new(Ready {
        exe: built.exe,
        runner: built.runner,
        gpu,
        cuda_found,
        cache,
        actions: generated.actions.clone(),
        symmetry_liveness,
        sim_model,
        _files: files,
    })))
}

/// The generator flags of a check: every generator run evaluates `TLCGet("config")` as the
/// run reports it
pub(crate) fn gen_flags(opts: &CheckOptions) -> GenFlags {
    GenFlags {
        seed: match (opts.seed, &opts.simulate) {
            (Some(s), _) => RunSeed::Given(s),
            (None, Some(sim)) => RunSeed::Picked(sim.seed.bits()),
            (None, None) => RunSeed::Random,
        },
        simulate: opts.simulate.as_ref().map(|s| SimulateMode {
            num: s.num,
            depth: s.depth,
        }),
        dfid: opts.dfid.is_some(),
        no_deadlock: opts.no_deadlock,
        generate_spec_te: opts.generator.generate_spec_te
            && !opts.continue_search
            && !warpspec_interp::is_te_spec_file(&opts.spec),
        ..opts.generator.clone()
    }
}

/// Refuses `--continue`, `--dfid`, or `--simulate` when `cut` says the model's Init, which
/// stops at TLC's error as the search meets it, leaves out what that mode's Init does
pub(crate) fn refuse_init_cut(
    opts: &CheckOptions,
    cut: warpspec_trace::gen_meta::InitCut,
) -> Result<(), Stop> {
    // TLC's -dfid and -simulate compute all of Init before they check any of its states
    let whole_init = if opts.dfid.is_some() {
        Some("--dfid")
    } else if opts.simulate.is_some() {
        Some("--simulate")
    } else {
        None
    };
    let refused = if opts.simulate.is_some() && cut.constraint_error {
        Some((
            "--simulate",
            "TLC's simulation checks an initial state's invariants before its CONSTRAINT, so a CONSTRAINT error on an initial state can hide an invariant failure that --simulate would report first",
        ))
    } else if cut.later_init {
        let flag = if opts.continue_search {
            Some("--continue")
        } else {
            whole_init
        };
        flag.map(|f| {
            (
                f,
                "the CONSTRAINT raises TLC's error on Init's first state, and TLC's -dfid and -simulate compute all of Init before they check it, as its -continue may go on past it, meeting prints, writes or checks in Init's later branches that the model leaves out",
            )
        })
    } else if cut.whole_init {
        whole_init.map(|f| {
            (
                f,
                "TLC stops computing Init at an error on a later initial state, where TLC's -dfid and -simulate compute all of Init before they check any of its states, meeting prints, writes, checks or errors that the model leaves out or orders after the earlier states' checks",
            )
        })
    } else {
        None
    };
    if let Some((flag, why)) = refused {
        return Err(
            Stop::new(StopKind::Generation, format!("unsupported: {why}"))
                .classified(warpspec_abi::wire::StopDisposition::Unsupported)
                .with_hint(format!("check it without {flag}, or with TLC")),
        );
    }
    Ok(())
}

/// What generating the model reads, owned so that the CPU's generation can run on a thread
/// beside the GPU probe while keeping the bundled modules' shared runtime lock alive
#[derive(Clone)]
struct GenPlan {
    generator: generator::Generator,
    inputs: Inputs,
    flags: GenFlags,
    /// The bundled modules and their shared runtime lock, the generator's last `--lib`
    bundled: runtime::Bundled,
    cache: Cache,
    no_cache: bool,
}

/// One generation's scratch space, removed with it, and the files the generator writes there
struct GenFiles {
    scratch: cache::Scratch,
    out: PathBuf,
    msl: PathBuf,
    cu: PathBuf,
    cpu: zero_rustc::ModelFiles,
    eligible: PathBuf,
}

/// What the generator digest a generation was keyed on still owes the cache once the run is
/// selected
enum PendingDigest {
    /// Nothing: no record is keyed on it, or the check's own run settled it already
    Settled,
    /// Remembered under `digests/`, whose memo the selected run refreshes and protects
    Remembered(CacheHit),
    /// Hashed in memory, which the selected run remembers under `digests/`
    Computed(cache::ComputedDigest),
}

/// Cache writes and hits a speculative generation defers until the CPU path is selected
struct PendingPublish {
    digest: PendingDigest,
    /// Input record key to publish under `inputs/` once selected
    input_record: Option<String>,
    /// The input record a lookup hit, refreshed and protected once selected
    recorded_hit: Option<CacheHit>,
}

/// A model generated for a backend, by the generator or recorded from an earlier check
struct Generation {
    files: GenFiles,
    generated: Generated,
    /// The model the cache stores for each runner it builds: the generator's output, or the
    /// copy a recorded generation found
    model_src: PathBuf,
    /// A recorded generation stood in for the generator
    inputs_hit: bool,
    pending: PendingPublish,
}

struct Reusable {
    generation: Generation,
    proof: SpeculativeReuseProof,
}

/// The CPU's generation running beside the GPU probe, or beside tier 0's race. Dropped
/// unused, it kills the generator and joins the thread, so its scratch space is gone and no
/// generator outlives the choice
struct Speculative {
    run: Option<std::thread::JoinHandle<Option<Box<Reusable>>>>,
    cancel: crate::proc::Cancel,
    /// What gives tier 0's race up once the generation is one the check can adopt
    tier0: warpspec_interp::Cancel,
}

/// Who answered a race between tier 0 and the CPU's generation
enum Raced {
    /// Tier 0 reached a verdict first, and the generation was dropped
    Tier0(Verdict),
    /// Tier 0 handed the spec on, and this is the generation's outcome, as
    /// [`Speculative::finish`] gives it
    Generation(Option<Box<Reusable>>),
}

/// The share of the memory available as a race starts that the generator may hold resident
/// while tier 0 races it, and the most it may hold however much is available: past either
/// the generator is killed and tier 0 checks on alone, as a generator enumerating a large set
/// can grow by gigabytes a second
const RACE_GENERATOR_SHARE: u64 = 4;
const RACE_GENERATOR_MAX: u64 = 2 << 30;
/// How often the race reads what the generator holds
const RACE_WATCH_EVERY: Duration = Duration::from_millis(100);

impl Speculative {
    /// Runs `tier0` on this thread, handing it what gives it up once the generation is ready:
    /// its verdict when it reaches one first, which drops the generation, else the
    /// generation's outcome once it is done. While tier 0 runs, a generator that grows past
    /// [`RACE_GENERATOR_SHARE`] of the memory available, or [`RACE_GENERATOR_MAX`], is killed; should tier 0 hand the
    /// spec on after that, the outcome is none, so the check runs its own generation, as
    /// before the race
    fn race(
        self,
        tier0: impl FnOnce(warpspec_interp::Cancel) -> Result<Option<Verdict>, Stop>,
    ) -> Raced {
        let cap = warpspec_store::memory::available()
            .map(|a| (a / RACE_GENERATOR_SHARE).min(RACE_GENERATOR_MAX));
        let (done, watch) = std::sync::mpsc::channel::<()>();
        let watched = self.cancel.clone();
        let watchdog = cap.map(|cap| {
            std::thread::spawn(move || {
                while let Err(std::sync::mpsc::RecvTimeoutError::Timeout) =
                    watch.recv_timeout(RACE_WATCH_EVERY)
                {
                    if watched.child_resident().is_some_and(|r| r > cap) {
                        watched.cancel();
                        return true;
                    }
                }
                false
            })
        });
        let answer = tier0(self.tier0.clone());
        drop(done);
        let killed = watchdog.is_some_and(|w| w.join().unwrap_or(false));
        match answer {
            Ok(Some(v)) => Raced::Tier0(v),
            Err(s) => Raced::Tier0(Verdict::Stopped(s)),
            Ok(None) if killed => Raced::Generation(None),
            Ok(None) => Raced::Generation(self.finish()),
        }
    }

    /// Its outcome once the generator is done, when that stands for a run that performs the
    /// constants' prints and writes: it had none to skip
    fn finish(mut self) -> Option<Box<Reusable>> {
        self.run.take()?.join().ok()?
    }
}

/// Which run of the generator a check makes
#[derive(Clone, Copy)]
enum Run<'a> {
    /// The CPU's, beside the GPU probe, which `Cancel` stops when a GPU takes the check; it
    /// skips the constants' prints and writes, which the check may not be the one to make
    Speculative(&'a crate::proc::Cancel),
    /// The check's own, which prints and writes them as TLC does
    Check,
    /// A wider layout reads the first generation's record and inherits its output
    Replay(Option<&'a (serde_json::Value, Vec<String>)>),
    /// A `--build-only` check's, which runs no search, so it skips them for the check that
    /// runs the model to make, unless the model cannot be built without them
    Build,
}

impl Drop for Speculative {
    fn drop(&mut self) {
        if let Some(t) = self.run.take() {
            self.cancel.cancel();
            let _ = t.join();
        }
    }
}

/// Settles an accepted speculative generation on the selected CPU path: re-verifies a
/// speculative `inputs/` hit's model and protects it, then publishes the deferred cache writes
/// and refreshes the digest memo and input record the speculative lookup read
fn adopt_speculative(
    mut g: Generation,
    plan: &GenPlan,
    backend: &Backend,
    zero: bool,
) -> Option<Generation> {
    if g.inputs_hit {
        let key = runner::cache_key(
            &recorded_arch(backend, &g.generated)?,
            &g.generated.digest,
            &runtime::shared_host_dir(&plan.cache),
        );
        let dir = plan.cache.model_dir(&key);
        let cache_dir = plan.cache.model_cache_dir(&key);
        // a model missing now, as `cache clean` from before the probe began can leave it, means
        // the speculative hit is discarded and the check generates cleanly
        plan.cache.protect(&dir);
        let lowered = |hash: &str| {
            zero_rustc::ModelFiles::holds_in(&plan.cache.model_zero_cache_dir(&key, hash), hash)
        };
        let usable = crate::cache::has_model_marker(&cache_dir, &key)
            && cache_dir.open_regular("model.rs").is_ok()
            && (!zero
                || g.generated.gpu_blockers.as_ref().is_some_and(|b| {
                    !b.is_empty() || g.generated.lowered.as_deref().is_some_and(lowered)
                }));
        if !usable {
            return None;
        }
    }
    publish_generation_cache(&plan.cache, &g.generated, &mut g.pending);
    Some(g)
}

/// Settles what a selected generation owes `cache`: refreshes and protects the digest memo and
/// input record it read, and writes the digest memo and input record it computed. A record
/// only saves the next check the generator run, so failing to write one fails nothing
fn publish_generation_cache(cache: &Cache, generated: &Generated, pending: &mut PendingPublish) {
    match std::mem::replace(&mut pending.digest, PendingDigest::Settled) {
        PendingDigest::Settled => {}
        PendingDigest::Remembered(hit) => cache.adopt(&hit),
        PendingDigest::Computed(computed) => {
            cache.publish_exe_digest(&computed);
        }
    }
    if let Some(hit) = pending.recorded_hit.take() {
        cache.adopt(&hit);
    }
    if let Some(input_key) = pending.input_record.take() {
        let _ = cache.record(&input_key, generated);
    }
}

/// The model for `backend`, lowered for the zero-rustc backend when `zero`: a recorded
/// generation whose model is still cached stands in for the generator when the inputs are
/// unchanged; otherwise the generator writes into scratch space and the cache is keyed on
/// what came out, which covers every module and flag it read. A generator failure is the
/// check's verdict
fn generate_for(
    plan: &GenPlan,
    backend: &Backend,
    zero: bool,
    run: Run,
) -> Result<Generation, generator::Failed> {
    let speculative = matches!(run, Run::Speculative(_));
    let cache = &plan.cache;
    let modules = plan.bundled.modules_dir();
    let scratch = cache.scratch("gen").map_err(|e| {
        generator::Failed::from(Verdict::from(Stop::new(StopKind::Usage, format!("{e:#}"))))
    })?;
    let files = GenFiles {
        out: scratch.path().join("model.rs"),
        msl: scratch.path().join("model.metal"),
        cu: scratch.path().join("model.cu"),
        cpu: zero_rustc::ModelFiles::in_dir(scratch.path()),
        eligible: scratch.path().join("gpu.json"),
        scratch,
    };
    // a check that lowers the model reads the lowering, which only a generator run writes
    let lowering = match backend {
        _ if backend.is_metal() => Some((Lowering::Msl, files.msl.as_path())),
        Backend::Gpu(tc) if tc.oxide().is_none() => Some((Lowering::Cuda, files.cu.as_path())),
        Backend::Cpu if zero => Some((Lowering::Lir, files.cpu.lir.as_path())),
        _ => None,
    };
    let input_key = || {
        generator::input_key(
            plan.generator.path(),
            &plan.inputs.spec,
            &plan.inputs.cfg,
            &plan.flags,
            &modules,
            zero.then_some(Lowering::Lir),
        )
    };
    // the GPU lowerings are read from scratch space, so only the CPU's is recorded
    let before = (!plan.no_cache && (lowering.is_none() || zero))
        .then(input_key)
        .flatten();
    // the generator's digest names the record: remembered (or hashed now where the platform
    // remembers none), or, the first time this cache meets the generator, hashed in memory on
    // a thread while the generator runs. Lookups have no side effects: the run that is
    // selected refreshes what they read (`publish_generation_cache`)
    let known_digest = before
        .as_ref()
        .and_then(|_| cache.known_exe_digest(plan.generator.path()));
    let digest_task = (before.is_some() && known_digest.is_none()).then(|| {
        let (cache, bin) = (cache.clone(), plan.generator.path().to_path_buf());
        std::thread::spawn(move || cache.compute_exe_digest(&bin))
    });
    let recorded = before
        .as_ref()
        .zip(known_digest.as_ref())
        .and_then(|(k, d)| {
            let (g, hit) = cache.recorded(&k.key(&d.digest))?;
            let key = runner::cache_key(
                &recorded_arch(backend, &g)?,
                &g.digest,
                &runtime::shared_host_dir(cache),
            );
            let dir = cache.model_dir(&key);
            let cache_dir = cache.model_cache_dir(&key);
            if !speculative {
                cache.protect(&dir);
            }
            let model = dir.join("model.rs");
            // a lowering the record says succeeded must be in the model's directory as regular
            // files beneath the cache root (never followed through a symlink)
            let lowered = |hash: &str| {
                zero_rustc::ModelFiles::holds_in(&cache.model_zero_cache_dir(&key, hash), hash)
            };
            let usable = crate::cache::has_model_marker(&cache_dir, &key)
                && cache_dir.open_regular("model.rs").is_ok()
                && (!zero
                    || g.gpu_blockers.as_ref().is_some_and(|b| {
                        !b.is_empty() || g.lowered.as_deref().is_some_and(lowered)
                    }));
            usable.then_some((g, model, hit))
        });
    if let Some((generated, model_src, hit)) = recorded {
        let mut pending = PendingPublish {
            digest: known_digest
                .and_then(|k| k.memo)
                .map_or(PendingDigest::Settled, PendingDigest::Remembered),
            input_record: None,
            recorded_hit: Some(hit),
        };
        if !speculative {
            publish_generation_cache(cache, &generated, &mut pending);
        }
        return Ok(Generation {
            files,
            generated,
            model_src,
            inputs_hit: true,
            pending,
        });
    }
    let (effects, cancel) = match run {
        // the check adopts a speculative run that skipped nothing, so its evaluations after
        // the check replay what it read
        Run::Speculative(c) => (
            EffectMode::Skip {
                replay: None,
                record: Some(files.scratch.path().join("io.json")),
            },
            Some(c),
        ),
        Run::Replay(record) => {
            let replay = if let Some((io, _)) = record {
                let path = files.scratch.path().join("startup.json");
                std::fs::write(&path, io.to_string())
                    .map_err(|e| generator::Failed::from(Verdict::Stopped(refused(e))))?;
                Some(path)
            } else {
                None
            };
            (
                EffectMode::Skip {
                    replay,
                    record: None,
                },
                None,
            )
        }
        Run::Build => (
            EffectMode::Skip {
                replay: None,
                record: None,
            },
            None,
        ),
        // what the constants' files held before this run wrote them stays in the scratch
        // directory, for a second run that lowers the model for the CPU
        Run::Check => (
            EffectMode::Record(files.scratch.path().join("io.json")),
            None,
        ),
    };
    let mut generated = generator::generate(
        &plan.generator,
        &plan.inputs.spec,
        &plan.inputs.cfg,
        &files.out,
        (backend.gpu().is_some() || zero).then_some(files.eligible.as_path()),
        lowering,
        &plan.flags,
        &effects,
        &modules,
        cancel,
    )?;
    if let Run::Replay(Some((_, prints))) = run {
        generated.io_record = Some(files.scratch.path().join("startup.json"));
        generated.prints.clone_from(prints);
    }
    // the record only saves the next check the generator run, so failing to write it fails
    // nothing. Inputs that changed while the generator ran may not be what it read, so the
    // key must still match afterwards
    // a generation that read the environment or a file, printed or wrote one must run again
    // on the next check, as TLC does all of that each time it starts
    let computed_digest = digest_task.and_then(|t| t.join().ok().flatten());
    let digest = known_digest
        .as_ref()
        .map(|k| k.digest.as_str())
        .or_else(|| computed_digest.as_ref().map(|d| d.digest.as_str()));
    let input_record = before
        .as_ref()
        .filter(|_| generated.effects.is_empty())
        .zip(digest)
        .filter(|(k, _)| input_key().as_ref() == Some(*k))
        .map(|(k, d)| k.key(d));
    let digest = match (known_digest.and_then(|k| k.memo), computed_digest) {
        (Some(memo), _) => PendingDigest::Remembered(memo),
        (None, Some(computed)) => PendingDigest::Computed(computed),
        (None, None) => PendingDigest::Settled,
    };
    let mut pending = PendingPublish {
        digest,
        input_record,
        recorded_hit: None,
    };
    if !speculative {
        publish_generation_cache(cache, &generated, &mut pending);
    }
    Ok(Generation {
        model_src: files.out.clone(),
        files,
        generated,
        inputs_hit: false,
        pending,
    })
}

/// What runs the check, and what building it took
struct Prepared {
    runner: warpspec_trace::gen_meta::RunnerFeatures,
    exe: Exe,
    cached: bool,
    build_seconds: f64,
    /// The CPU backend, for a CPU check
    cpu: Option<CpuBackend>,
}

/// The error for a rustc runner that cannot be built for want of cargo, saying why the
/// zero-rustc backend did not run the model
fn no_cargo(why: &str) -> Stop {
    Stop::new(
        StopKind::Build,
        format!(
            "this check needs the rustc runner, and cargo is not on PATH to compile it: {why}"
        ),
    )
    .with_hint(
        "install Rust from https://rustup.rs, or change the spec or flags so the zero-rustc CPU backend can check it (see the reason above)",
    )
}

/// The CPU lowering of a model a GPU check handed to the CPU, from a second generator run into
/// `files`; the generation, or why there is none
fn lower_for_cpu(
    plan: &GenPlan,
    files: &zero_rustc::ModelFiles,
    first: &Generated,
) -> Result<Generated, String> {
    let dir = files.lowering_dir();
    std::fs::create_dir_all(dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    // the first run already wrote and printed what the constants write and print, and this
    // one reads the files as that one found them
    let effects = EffectMode::Skip {
        replay: first.io_record.clone(),
        record: None,
    };
    let modules = plan.bundled.modules_dir();
    let g = generator::generate(
        &plan.generator,
        &plan.inputs.spec,
        &plan.inputs.cfg,
        &files.rust,
        Some(&dir.join("gpu.json")),
        Some((Lowering::Lir, &files.lir)),
        &plan.flags,
        &effects,
        &modules,
        None,
    )
    .map_err(|f| {
        format!(
            "the generator could not lower the model for the CPU: {}",
            crate::report::describe(&f.verdict)
        )
    })?;
    // the lowering must be of the model the cache holds
    if g.digest != first.digest {
        return Err(
            "the generator wrote another model when asked for its CPU lowering".to_string(),
        );
    }
    Ok(g)
}

/// A CPU check the zero-rustc backend cannot take for reason `why`. An explicit
/// `--cpu-backend jit` stops with a build error; `auto` never compiles with rustc, so it
/// stops with a refusal, which hands the spec to the tier-0 interpreter
fn zero_unavailable(opts: &CheckOptions, why: String) -> Stop {
    let kind = match opts.cpu_backend {
        CpuBackendChoice::Jit => StopKind::Build,
        _ => StopKind::Generation,
    };
    Stop::new(kind, why).with_hint(RUSTC_OPT_IN)
}

/// How to check a model the zero-rustc backend cannot run, which only an explicit choice of
/// the rustc runner compiles
const RUSTC_OPT_IN: &str = "--cpu-backend rustc (or WARPSPEC_CPU_BACKEND=rustc) checks it with the rustc runner, which needs a Rust toolchain";

/// The zero-rustc runner for a CPU check whose model the generator lowered for the CPU: the
/// code Cranelift compiles, or the code cache holds, run by the host drivers in this process
/// (or a child). A model it cannot run stops the check, under `auto` with a refusal the
/// tier-0 interpreter takes up, and under an explicit `--cpu-backend jit` with the reason
fn zero_rustc_stage(
    opts: &CheckOptions,
    generated: &Generated,
    lowered: &zero_rustc::ModelFiles,
    model_dir: &Path,
    cache: &Cache,
) -> Result<Prepared, Stop> {
    let explicit = opts.cpu_backend == CpuBackendChoice::Jit;
    let flag = if explicit {
        "--cpu-backend jit"
    } else {
        "--cpu-backend auto"
    };
    let blockers = generated
        .gpu_blockers
        .as_deref()
        .expect("a zero-rustc check's generation, run or recorded, holds its blockers");
    if !blockers.is_empty() {
        let reasons: Vec<String> = blockers.iter().map(|b| b.reason.clone()).collect();
        // per-PROPERTY blockers share one hint
        let mut hints: Vec<&str> = Vec::new();
        for b in blockers {
            if !hints.contains(&b.hint.as_str()) {
                hints.push(&b.hint);
            }
        }
        let why = format!(
            "the zero-rustc CPU backend cannot lower this model: {}",
            reasons.join("; ")
        );
        let kind = if explicit {
            StopKind::Usage
        } else {
            StopKind::Generation
        };
        // a blocker's own hint may already name the rustc runner
        if !hints.iter().any(|h| h.contains("--cpu-backend rustc")) {
            hints.push(RUSTC_OPT_IN);
        }
        return Err(Stop::new(kind, format!("{flag}: {why}"))
            .classified(warpspec_abi::wire::StopDisposition::Unsupported)
            .with_hint(hints.join("; ")));
    }

    let build = |what: String| Stop::new(StopKind::Build, what);
    let Some(hash) = generated.lowered.as_deref() else {
        return Err(zero_unavailable(
            opts,
            "the generator reported no blockers but wrote no CPU lowering".to_string(),
        ));
    };
    let files = zero_rustc::ModelFiles::cached(model_dir, hash);
    let lowering_cache = cache.dir_for(files.lowering_dir());
    // a lowering this run wrote goes under its hash, beside the model, in place of any there
    // that is not that lowering; a recorded one is there already
    if !zero_rustc::ModelFiles::holds_in(&lowering_cache, hash) {
        lowering_cache
            .ensure_dir()
            .map_err(|e| build(format!("create {}: {e}", files.lowering_dir().display())))?;
        // publish the description last so it marks a complete lowering
        lowering_cache
            .copy_atomic(&lowered.lir, "model.lir", MODEL_FILE)
            .map_err(|e| build(format!("copy {}: {e}", files.lir.display())))?;
        lowering_cache
            .copy_atomic(&lowered.description, "model.json", MODEL_FILE)
            .map_err(|e| build(format!("copy {}: {e}", files.description.display())))?;
        cache.note_write();
    }
    let warpspec =
        std::env::current_exe().map_err(|e| build(format!("find the warpspec executable: {e}")))?;

    // --no-cache compiles the model afresh and keeps nothing; Cache::locate_with already
    // parsed the cache budget once at startup
    let code = (!opts.no_cache).then(|| cache.code_cache());
    match zero_rustc::jit::prepare(&files.rust, &files.description, code.as_ref()) {
        Ok((cached, seconds, runner)) => Ok(Prepared {
            runner,
            exe: Exe::Zero {
                warpspec,
                model: runner::ZeroModel {
                    model: files.rust.clone(),
                    description: files.description.clone(),
                },
                cache: code.is_some().then(|| cache.root.clone()),
            },
            cached,
            build_seconds: seconds,
            cpu: Some(CpuBackend::Jit),
        }),
        Err(e) => Err(zero_unavailable(
            opts,
            format!("Cranelift could not compile the model: {e:#}"),
        )),
    }
}

/// `--dump-dot`, `--dump-states`, `--coverage` or a cfg's `_POSSIBLE` with a flag their
/// labeled breadth-first search cannot take;
/// clap refuses the flags' combinations, and a caller building CheckOptions may not
fn diagnostics_conflict(opts: &CheckOptions) -> Result<(), Stop> {
    if !opts.diagnostics.any() {
        return Ok(());
    }
    let flags = opts.diagnostics.dump.is_some() || opts.diagnostics.coverage;
    let feature = if flags {
        SpecFeature::Diagnostics
    } else {
        SpecFeature::Possible
    };
    let mode = if opts.continue_search {
        CheckMode::Continue
    } else if opts.dfid.is_some() {
        CheckMode::Dfid
    } else if opts.simulate.is_some() {
        CheckMode::Simulate
    } else {
        CheckMode::Bfs
    };
    let engine = if opts.backend == BackendChoice::Gpu {
        Gpu::of_build().engine()
    } else {
        Engine::Jit
    };
    let storage = if opts.compact.is_some() {
        StorageMode::Compact
    } else if opts.spill.is_some() {
        StorageMode::Spill
    } else {
        StorageMode::Exact
    };
    let conflicting_flag = if opts.continue_search {
        Some("--continue")
    } else if opts.compact.is_some() {
        Some("--compact")
    } else if opts.spill.is_some() {
        Some("--spill")
    } else if opts.dfid.is_some() {
        Some("--dfid")
    } else if opts.simulate.is_some() {
        Some("--simulate")
    } else if opts.backend == BackendChoice::Gpu {
        Some("--gpu")
    } else {
        None
    };
    if let Some(why) = capability::support(engine, mode, storage, feature).refused() {
        let flag = conflicting_flag.unwrap_or("these flags");
        let hint = if flags {
            format!("drop {flag}")
        } else {
            format!("drop {flag}, or the cfg's _POSSIBLE section")
        };
        let stop = Stop::new(StopKind::Usage, why).with_hint(hint);
        return Err(if flags {
            stop
        } else {
            stop.classified(warpspec_abi::wire::StopDisposition::Unsupported)
        });
    }
    let extra = [
        (
            opts.checkpoint.is_some(),
            "--checkpoint or --recover",
            "no checkpoint saves what they record",
        ),
        (
            opts.slots.is_some(),
            "--slots",
            "their visited set grows as it needs, with no fixed table",
        ),
    ];
    match (extra.into_iter().find(|o| o.0), flags) {
        (Some((_, flag, why)), true) => Err(Stop::new(
            StopKind::Usage,
            format!("--dump-dot, --dump-states and --coverage do not combine with {flag}: {why}"),
        )
        .with_hint(format!("drop {flag}"))),
        // the labeled search counts the _POSSIBLE predicates where one-worker TLC evaluates them
        (Some((_, flag, _)), false) => Err(Stop::new(
            StopKind::Usage,
            format!(
                "the cfg's _POSSIBLE predicates are counted by the CPU's breadth-first search on its own, which does not combine with {flag}"
            ),
        )
        .classified(warpspec_abi::wire::StopDisposition::Unsupported)
        .with_hint(format!("drop {flag}, or the cfg's _POSSIBLE section"))),
        (None, _) => Ok(()),
    }
}

/// Refuses `--spill` without `--compact` where it has no liveness graph to spill, before
/// either tier runs
pub(crate) fn spill_conflict(opts: &CheckOptions) -> Result<(), Stop> {
    let usage = |m: &str, hint: &str| Err(Stop::new(StopKind::Usage, m).with_hint(hint));
    if opts.diagnostics.any() || opts.spill.is_none() || opts.compact.is_some() {
        return Ok(());
    }
    if opts.generator.skip_liveness || opts.continue_search {
        return usage(
            "--spill without --compact spills the liveness pass's state graph, which --skip-liveness and --continue leave out",
            "add --compact to spill the safety search's visited set",
        );
    }
    if opts.backend == BackendChoice::Gpu
        && let Some(why) = capability::support(
            Gpu::of_build().engine(),
            CheckMode::Bfs,
            StorageMode::Spill,
            SpecFeature::Liveness,
        )
        .refused()
    {
        return usage(
            why,
            "drop --gpu, or add --compact to spill the GPU search's visited set",
        );
    }
    Ok(())
}

/// The backend `opts` may run on: `--continue`, `--dump-dot`, `--coverage`, `--fp128`,
/// `--checkpoint`, `--auto-ram`, and `--spill` without `--compact` route through the
/// capability table, and one worker under the cfg's VIEW (`ViewOrder::Queue`) runs on the CPU
fn backend_choice(opts: &CheckOptions, report: &mut Draft) -> Result<BackendChoice, Stop> {
    let usage = |m: &str, hint: &str| Err(Stop::new(StopKind::Usage, m).with_hint(hint));
    let gpu = Gpu::of_build().engine();
    if opts.diagnostics.any() {
        return Ok(BackendChoice::Cpu);
    }
    if opts.fp128 {
        // clap refuses --fp128 with --gpu or --compact; the GPU searches key on 64 bits
        if opts.backend == BackendChoice::Auto
            && let Some(why) =
                capability::support(gpu, CheckMode::Bfs, StorageMode::Fp128, SpecFeature::Plain)
                    .refused()
        {
            note_to(report, opts, format!("checking on the CPU: {why}"));
        }
        return Ok(BackendChoice::Cpu);
    }
    // --spill without --compact spills the CPU liveness pass's graph
    if opts.spill.is_some() && opts.compact.is_none() {
        spill_conflict(opts)?;
        if capability::support(
            gpu,
            CheckMode::Bfs,
            StorageMode::Spill,
            SpecFeature::Liveness,
        )
        .refused()
        .is_some()
        {
            return Ok(BackendChoice::Cpu);
        }
    }
    if opts.view_order == ViewOrder::Queue {
        let why = "one worker under the cfg's VIEW keeps the first state of each view in TLC's queue order, which the GPU searches, expanding a level's states in parallel, do not";
        if opts.backend == BackendChoice::Gpu {
            return usage(
                &format!("--gpu with --threads 1 is not supported: {why}"),
                "drop --gpu to check in one worker's order on the CPU, or drop --threads 1 to accept any order TLC's several workers could take",
            );
        }
        if opts.backend == BackendChoice::Auto {
            note_to(report, opts, format!("checking on one CPU thread: {why}"));
        }
        return Ok(BackendChoice::Cpu);
    }
    if opts.continue_search {
        if opts.backend == BackendChoice::Gpu {
            let b = continue_blocker();
            return Err(eligibility::refuse(opts, report, Gpu::of_build(), vec![b]));
        }
        continue_conflict(opts)?;
        return Ok(BackendChoice::Cpu);
    }
    // checkpoints and --auto-ram size the CPU search, so the capability table refuses them on
    // the GPU and Auto routes them to the CPU
    for (on, feature) in [
        (opts.checkpoint.is_some(), SpecFeature::Checkpoint),
        (opts.auto_ram.is_some(), SpecFeature::AutoRam),
    ] {
        if on
            && let Some(why) =
                capability::support(gpu, CheckMode::Bfs, StorageMode::Exact, feature).refused()
        {
            if opts.backend == BackendChoice::Gpu {
                return usage(why, "drop --gpu to check on the CPU");
            }
            return Ok(BackendChoice::Cpu);
        }
    }
    Ok(opts.backend)
}

/// Refuses `--continue` with `--compact`, whose compact set the search past a failure does not
/// keep its visited states in
pub(crate) fn continue_conflict(opts: &CheckOptions) -> Result<(), Stop> {
    if !opts.continue_search {
        return Ok(());
    }
    let request = Request {
        mode: CheckMode::Continue,
        storage: opts.compact.iter().map(|_| StorageMode::Compact).collect(),
        features: Vec::new(),
    };
    // the search past a failure runs on a compiled CPU engine, whichever the check picks
    let refused = Engine::ALL
        .into_iter()
        .filter(|e| e.compiled_cpu())
        .find_map(|e| request.refusal(e));
    match refused {
        Some(why) => Err(Stop::new(StopKind::Usage, why)
            .with_hint("drop --compact; the table grows and spills to disk as it needs")),
        None => Ok(()),
    }
}

/// What keeps a check whose cfg lists `_POSSIBLE` predicates off the GPU: TLC counts them as
/// its search meets each state and step, which only the CPU's labeled search records, so
/// `backend_choice` sends such a check to the CPU
pub(crate) fn possible_blockers(configured: &crate::postcondition::Configured) -> Vec<Blocker> {
    let why = capability::support(
        Gpu::of_build().engine(),
        CheckMode::Bfs,
        StorageMode::Exact,
        SpecFeature::Possible,
    )
    .refused()
    .expect("GPU refuses _POSSIBLE");
    configured
        .possible
        .iter()
        .map(|name| {
            Blocker::new(
                Kind::Mode,
                format!("the cfg's _POSSIBLE predicate `{name}` is {why}"),
                "remove the cfg's _POSSIBLE entries to check on the GPU",
            )
            .about(SubjectKind::Operator, name)
        })
        .collect()
}

/// The blocker `--fp128` raises against every GPU search
pub(crate) fn fp128_blocker() -> Blocker {
    let why = capability::support(
        Gpu::of_build().engine(),
        CheckMode::Bfs,
        StorageMode::Fp128,
        SpecFeature::Plain,
    )
    .refused()
    .expect("GPU refuses --fp128");
    Blocker::new(
        Kind::Mode,
        why,
        "drop --fp128 to search on the GPU with 64-bit fingerprints",
    )
    .about(SubjectKind::Flag, "--fp128")
}

/// What keeps a `--continue` check off the GPU
pub(crate) fn continue_blocker() -> Blocker {
    let why = capability::support(
        Gpu::of_build().engine(),
        CheckMode::Continue,
        StorageMode::Exact,
        SpecFeature::Plain,
    )
    .refused()
    .expect("GPU refuses --continue");
    Blocker::new(
        Kind::Mode,
        why,
        "drop --continue to stop at the first violation on the GPU",
    )
    .about(SubjectKind::Flag, "--continue")
}

/// What a `--continue` verdict adds: the search's own capacity hint, and a note when a
/// successor it could not build left states unreached
fn continued(report: &mut Draft, opts: &CheckOptions, verdict: &mut Verdict) {
    match verdict {
        Verdict::Stopped(s) if s.kind == StopKind::Capacity => {
            s.hint = Some(
                "raise --slots, or drop it so the fingerprint table grows and spills to disk as it needs".to_string(),
            );
        }
        Verdict::Violations { found, .. }
            if found.all().iter().any(|f| {
                matches!(
                    f.failure,
                    Failure::EncodingOverflow(None) | Failure::Next { .. }
                )
            }) =>
        {
            note_to(
                report,
                opts,
                "a successor overflowed the state encoding or failed to evaluate, so the search skipped it and the states only it leads to; the totals and counts cover the states reached".to_string(),
            );
        }
        _ => {}
    }
}

/// The cache's name for the runner a backend builds; Metal searches without one.
/// Includes the host OS and CPU architecture so a cache shared across architectures
/// (such as Apple silicon and Intel macOS) never reuses a runner built for another target
fn runner_arch(backend: &Backend) -> Option<String> {
    runner_arch_for(backend, std::env::consts::OS, std::env::consts::ARCH)
}

fn runner_arch_for(backend: &Backend, host_os: &str, host_arch: &str) -> Option<String> {
    match backend {
        Backend::Cpu => Some(format!("cpu-{host_os}-{host_arch}")),
        Backend::Gpu(tc) => Some(format!("gpu-{host_os}-{host_arch}-{}", tc.arch)),
        #[cfg(all(feature = "metal", target_os = "macos"))]
        Backend::Metal(_) => None,
    }
}

/// The runner a recorded generation's model is cached for: the backend's, or the CPU's when
/// the recorded blockers keep the model off the GPU. None when the record cannot stand in for
/// this check's generator run: Metal reads the MSL lowering, and a GPU check its blockers
fn recorded_arch(backend: &Backend, g: &Generated) -> Option<String> {
    if backend.gpu().is_none() {
        return runner_arch(backend);
    }
    match &g.gpu_blockers {
        None => None,
        Some(b) if b.is_empty() => runner_arch(backend),
        Some(_) => runner_arch(&Backend::Cpu),
    }
}

/// Keeps the generated model `model_src` in its root-anchored cache directory `model_dir`, with
/// the spec and cfg it came from; returns whether `model.rs` was newly written (cache miss).
/// Every directory creation, read and write is anchored to the cache root without following
/// symlinks, so a symlink planted at `models/`, `models/<key>/`, `model.rs` or `source.txt`
/// never touches or overwrites anything outside the cache. A pre-existing unstamped model
/// directory is refused rather than adopted. `source.txt` is written with a new `model.rs` or
/// when missing; a warm hit only refreshes the one there, keeping its inode and contents and
/// obeying the hourly touch throttle, since it is a note of which spec first made the model
fn store_model(
    cache: &Cache,
    model_dir: &warpspec_cachefile::CacheDir,
    model_src: &Path,
    inputs: &Inputs,
) -> Result<bool, Stop> {
    let build = |what: String| Stop::new(StopKind::Build, what);
    // never adopt a pre-existing unstamped directory; stage and rename atomically when absent
    cache
        .prepare_model_dir(model_dir)
        .map_err(|e| build(format!("create {}: {e}", model_dir.path().display())))?;
    let wrote = match model_dir.open_regular("model.rs") {
        Ok(_) => false,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            model_dir
                .copy_atomic(model_src, "model.rs", MODEL_FILE)
                .map_err(|e| {
                    build(format!(
                        "store {}: {e}",
                        model_dir.path().join("model.rs").display()
                    ))
                })?;
            true
        }
        Err(e) => {
            return Err(build(format!(
                "open {}: {e}",
                model_dir.path().join("model.rs").display()
            )));
        }
    };
    let source = format!("{}\n{}\n", inputs.spec.display(), inputs.cfg.display());
    let write_source = || {
        let _ = model_dir.write_atomic("source.txt", source.as_bytes(), MODEL_FILE);
    };
    match model_dir.open_regular("source.txt") {
        Ok(_) if wrote => write_source(),
        Ok(file) => warpspec_cachefile::touch_if_stale(&file),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => write_source(),
        Err(_) => {}
    }
    Ok(wrote)
}

/// A step of handing a GPU check's model to the CPU that stopped with `stop`: a GPU check's
/// verdict stands without the trace the CPU runner would have given, with a note saying why
/// (after `why`), as the trace is extra; a check with no GPU verdict, or one only the CPU
/// runner settles, stops
pub(crate) fn without_trace(
    opts: &CheckOptions,
    report: &mut Draft,
    found: Option<&crate::cuda::Found>,
    stop: Stop,
    why: &str,
) -> Result<Verdict, Stop> {
    if let Some(unsettled) = found.and_then(|f| f.unsettled(&stop)) {
        return Err(unsettled);
    }
    match found {
        Some(found) => {
            if found.replay.is_some() {
                crate::gpu_sim::adjust_next_overflow_generated(report, &found.verdict);
            }
            note_to(
                report,
                opts,
                format!("no counterexample trace: {why}{}", stop.message),
            );
            report.level_overflow = found.level_overflow;
            Ok(found.verdict.clone())
        }
        None => Err(stop),
    }
}

pub(crate) fn note_to(report: &mut Draft, opts: &CheckOptions, n: String) {
    if opts.progress {
        crate::progress::diagnostic(format!("note: {n}"));
    }
    report.notes.push(n);
}

/// Records the backend, and its device or thread count, in the report
pub(crate) fn describe(report: &mut Draft, opts: &CheckOptions, backend: &Backend) {
    report.backend = Some(backend.name());
    report.threads = None;
    report.device = None;
    match backend {
        Backend::Cpu if opts.dfid.is_some() => report.threads = Some(1),
        Backend::Cpu => report.threads = Some(opts.threads.count()),
        _ => report.device = backend.device(),
    }
}

/// How to run the runner for `opts`, on the GPU driver when `gpu`
pub fn run_plan(opts: &CheckOptions, gpu: bool) -> RunPlan {
    let search = match (&opts.simulate, opts.dfid) {
        (Some(sim), _) => match opts.replay {
            Some(behavior) => Search::Replay {
                sim: sim.clone(),
                behavior,
            },
            None => Search::Simulate(sim.clone()),
        },
        (None, Some(depth)) => Search::Dfid(depth),
        (None, None) => Search::Bfs(Box::new(runner::Bfs {
            slots: opts.slots,
            compact: opts.compact,
            dense: !opts.no_dense_bitmap
                && capability::supports_dense_bitmap(Engine::Jit, CheckMode::Bfs),
            frontier: opts.frontier,
            spill: opts.spill.clone(),
            auto_spill_dir: None,
            auto_ram: opts.auto_ram,
            checkpoint: opts.checkpoint.clone(),
            gpu,
            trace_limit: opts.trace_limit,
            max_set_size: opts.max_set_size,
            continue_search: opts.continue_search,
            diagnostics: opts.diagnostics.clone(),
            symmetry_liveness: SymmetryLiveness::default(),
        })),
    };
    RunPlan {
        threads: opts.threads.count(),
        skip_liveness: opts.generator.skip_liveness,
        no_deadlock: opts.no_deadlock,
        no_trace: opts.no_trace,
        fp128: opts.fp128,
        search,
    }
}

/// `warpspec gen`: the generator alone, with the bundled modules on its search path
pub fn gen_only(
    spec: &Path,
    cfg: &Path,
    out: &Path,
    flags: &GenFlags,
    cache_dir: Option<&Path>,
) -> Result<(), Box<Verdict>> {
    let inputs = Inputs::resolve(spec, Some(cfg))?;
    let generator = generator::Generator::pin()?;
    let cache =
        Cache::locate(cache_dir).map_err(|e| Stop::new(StopKind::Usage, format!("{e:#}")))?;
    let bundled =
        runtime::bundled(&cache).map_err(|e| Stop::new(StopKind::Build, format!("{e:#}")))?;
    let out = std::path::absolute(out)
        .map_err(|e| Stop::new(StopKind::Usage, format!("{}: {e}", out.display())))?;
    let g = generator::generate(
        &generator,
        &inputs.spec,
        &inputs.cfg,
        &out,
        None,
        None,
        flags,
        &EffectMode::Perform,
        &bundled.modules_dir(),
        None,
    );
    // TLC prints these before it checks the ASSUMEs' outcome
    let prints = match &g {
        Ok(g) => &g.prints,
        Err(f) => &f.prints,
    };
    for line in prints {
        eprintln!("{line}");
    }
    let g = g.map_err(|f| f.verdict)?;
    eprintln!(
        "{}: {}",
        out.display(),
        g.summary.as_deref().unwrap_or("written")
    );
    for n in &g.notes {
        eprintln!("note: {n}");
    }
    Ok(())
}

/// Consent to download NVRTC: `--install-nvrtc` or `WARPSPEC_INSTALL_NVRTC` (`env`) grant
/// it, and only a run with progress on a terminal asks; `--json` turns progress off, so a JSON
/// check never prompts, even at a terminal
pub fn nvrtc_consent(
    opts: &CheckOptions,
    env: Option<&str>,
    interactive: bool,
) -> download::Consent {
    nvrtc_install::consent(opts.install_nvrtc, env, opts.progress && interactive)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A model directory a file blocks fails to store the model, and a CUDA check that found
    /// a violation keeps it with a note rather than stopping on the cache
    #[test]
    fn a_cache_that_cannot_store_the_model_keeps_the_gpu_verdict() {
        use clap::Parser;
        let dir = tempfile::tempdir().expect("temp dir");
        let blocker = dir.path().join("models");
        std::fs::write(&blocker, "a file where the cache's directory goes").unwrap();
        let src = dir.path().join("model.rs");
        std::fs::write(&src, "// the model").unwrap();
        let inputs = Inputs {
            spec: "S.tla".into(),
            cfg: "S.cfg".into(),
        };
        let blocked_cache = Cache::for_test(dir.path().to_path_buf());
        let stop = store_model(
            &blocked_cache,
            &blocked_cache.model_cache_dir(&"a".repeat(20)),
            &src,
            &inputs,
        )
        .expect_err("a file blocks it");
        assert_eq!(stop.kind, StopKind::Build);
        assert!(stop.message.contains("create"), "{}", stop.message);
        let ok_cache = Cache::for_test(dir.path().join("ok"));
        let ok_key = "0".repeat(20);
        let ok_dir = ok_cache.model_cache_dir(&ok_key);
        store_model(&ok_cache, &ok_dir, &src, &inputs).expect("a writable directory");
        assert!(ok_dir.path().join("model.rs").is_file());
        assert!(ok_dir.path().join(crate::cache::MODEL_MARKER).is_file());

        let cli = crate::Cli::try_parse_from(["warpspec", "check", "S.tla", "--simulate"])
            .expect("the arguments parse");
        let crate::Cmd::Check(args) = cli.cmd else {
            panic!("a check")
        };
        let opts = crate::check_options(*args, CpuBackendChoice::Auto);
        let found = crate::cuda::Found {
            gpu: crate::eligibility::Gpu::Cuda,
            verdict: Verdict::Violated {
                property: "Inv".into(),
            },
            level: Vec::new(),
            replay: Some(0),
            view: false,
            level_overflow: false,
            settles: crate::cuda::Settles::Proven,
        };
        let mut report = Draft::new(None);
        let v =
            without_trace(&opts, &mut report, Some(&found), stop, "").expect("the verdict stands");
        assert!(matches!(v, Verdict::Violated { ref property } if property == "Inv"));
        assert!(
            report.notes[0].starts_with("no counterexample trace: create "),
            "{:?}",
            report.notes
        );
    }

    fn recorded(gpu_blockers: Option<Vec<Blocker>>) -> Generated {
        Generated {
            runner: Default::default(),
            digest: "d".into(),
            notes: Vec::new(),
            summary: None,
            gpu_blockers,
            lowered: None,
            prints: Vec::new(),
            effects: Default::default(),
            under_symmetry: None,
            init_cut: Default::default(),
            sites: Vec::new(),
            no_next_action: false,
            stored_sets: Default::default(),
            seconds: 0.0,
            io_record: None,
            actions: Vec::new(),
        }
    }

    /// A recorded generation stands in for a cuda-oxide check's generator run only when that run
    /// wrote the GPU blockers, and its model is cached where the check will look for it
    #[test]
    fn a_recorded_generation_serves_a_gpu_check_only_with_its_blockers() {
        let cuda = Backend::Gpu(crate::backend::GpuToolchain {
            device: "test".into(),
            arch: "sm_120".into(),
            build: crate::backend::CudaBuild::Oxide(crate::backend::Oxide {
                cargo_home: None,
                llc: PathBuf::new(),
                cuda_home: PathBuf::new(),
            }),
        });
        let blocker = Blocker::new(Kind::Mode, "a mode the GPU lacks", "drop it");

        let host = format!("{}-{}", std::env::consts::OS, std::env::consts::ARCH);
        assert_eq!(
            recorded_arch(&Backend::Cpu, &recorded(None)).as_deref(),
            Some(format!("cpu-{host}").as_str())
        );
        assert_eq!(recorded_arch(&cuda, &recorded(None)), None);
        assert_eq!(
            recorded_arch(&cuda, &recorded(Some(Vec::new()))).as_deref(),
            Some(format!("gpu-{host}-sm_120").as_str())
        );
        assert_eq!(
            recorded_arch(&cuda, &recorded(Some(vec![blocker]))).as_deref(),
            Some(format!("cpu-{host}").as_str())
        );
    }

    #[test]
    fn runner_cache_key_separates_host_architectures() {
        let arm = runner_arch_for(&Backend::Cpu, "macos", "aarch64").unwrap();
        let x64 = runner_arch_for(&Backend::Cpu, "macos", "x86_64").unwrap();
        assert_ne!(arm, x64);
        let host_dir = Path::new("host");
        assert_ne!(
            runner::cache_key(&arm, "digest", host_dir),
            runner::cache_key(&x64, "digest", host_dir)
        );
    }

    #[test]
    fn unknown_trace_rebuild_refuses_stop() {
        let mut draft = Draft::new(None);
        draft.mode = Mode::Exhaustive;
        draft.trace = Some(serde_json::json!([{"state": 1}]));
        draft.trace_text = Some("State 1: <Initial predicate>\nx = 0\n".into());
        draft.rebuild = Some(crate::report::Rebuild::of(
            crate::outcome::TraceRebuild::Unknown,
        ));
        let mut verdict = Verdict::Violated {
            property: "Inv".into(),
        };
        resolve_unknown_stop(&mut draft, &mut verdict);
        assert!(
            matches!(
                verdict,
                Verdict::Stopped(ref s)
                    if s.kind == StopKind::Runner
                        && s.message.contains("rebuilding the counterexample's last step is not known")
            ),
            "{verdict:?}"
        );
        assert!(draft.trace.is_none());
        assert!(draft.trace_text.is_none());
        assert!(draft.rebuild.is_none());
    }

    #[test]
    fn settle_dump_publishes_atomically_without_leaving_staging_files() {
        let dir = tempfile::tempdir().expect("temp dir");
        let stage = dir.path().join("stage.dump");
        let target = dir.path().join("out.dump");
        std::fs::write(&stage, "State 1:\nx = 0\n").expect("write stage");
        let dump = runner::StateDump {
            path: target.clone(),
            format: runner::DumpFormat::States,
        };
        let mut draft = Draft::new(None);
        settle_dump(&stage, &dump, &mut draft).expect("settle dump");
        assert!(!stage.exists());
        assert_eq!(
            std::fs::read_to_string(&target).expect("read target"),
            "State 1:\nx = 0\n"
        );
        let mut names: Vec<String> = std::fs::read_dir(dir.path())
            .expect("read dir")
            .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
            .collect();
        names.sort();
        assert_eq!(names, ["out.dump"]);
    }
}
