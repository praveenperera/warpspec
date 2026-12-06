//! The CUDA backend: warpspec-ptx writes the model's kernels as PTX from the generator's Rust
//! model, the driver compiles them, and warpspec-cuda searches with them on the GPU, so a
//! check needs neither rustc, NVRTC nor cuda-oxide. For a model the PTX emitter refuses, or
//! PTX the driver cannot load, NVRTC compiles the generator's CUDA C++ lowering
//! (`--emit-cuda`) of the same kernels in this process instead; `WARPSPEC_CUDA_BACKEND=nvrtc`
//! or `ptx` uses only that compiler. `WARPSPEC_CUDA_BACKEND=oxide` skips this stage for the
//! per-spec runner built with cuda-oxide
//!
//! The search reports through the runner's own formats (its JSON summary, and a
//! `checker error:` message on a stop), so `outcome::parse_runner` ranks its result exactly
//! as it ranks the runner's. A violation is traced on the GPU by the search module's trace
//! kernels (`warpspec_cuda::trace`), down to a successor that overflowed or a state the
//! CONSTRAINT pruned; the CPU runner traces it only when the GPU cannot.
//! `--simulate` writes the simulation's kernels (cu/sim.cuh, or warpspec-ptx's) in place of
//! the search's and walks random behaviors on the GPU; the CPU runner walks a failing
//! behavior again alone (`--replay`) for its trace, as the trace kernels are the search's

use std::path::Path;

use serde_json::{Value, json};
use warpspec_cuda::live::LiveKernels;
use warpspec_cuda::search::{Options, SearchError, Searched, SpillConfig};
use warpspec_cuda::sim::{CHUNK, Options as SimOptions, Simulator};
use warpspec_cuda::trace::Tracer;
use warpspec_cuda::{CompileError, Model, ModelMeta, Program};
use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};
use warpspec_trace::{DEFAULT_LIMIT, Failure};

use crate::backend::{Backend, CudaBuild, DirectPtx, GpuToolchain, NvrtcFallback};
use crate::cache::Cache;
use crate::check::{CheckOptions, describe, note_to};
use crate::cuda_live;
use crate::eligibility::{Gpu, off_gpu};
use crate::gpu_sim::{self, Ended, Walked};
use crate::gpu_trace::{self, NoTrace, TraceLayout, take_layout};
use crate::outcome::{
    EvalError, OverflowSite, RunnerOutcome, Stop, StopKind, Verdict, level_failures, parse_runner,
};
use crate::report::{CacheInfo, Draft};
use crate::runner::Simulate;

/// The level table a `--compact` search uses when `--slots` leaves it out, as the runner's
/// default
const DEFAULT_SLOTS: u64 = 1 << 27;
/// The frontier and candidate buffers a `--compact` search uses when `--frontier` leaves
/// them out, as the runner's default
const DEFAULT_FRONTIER: u64 = 1 << 24;
/// The table the plain search starts with when `--slots` leaves it out, 32 MiB, which grows
/// whenever it is half full, so a small model never allocates or clears more than it needs
const START_SLOTS: u64 = 1 << 22;
/// The frontiers the plain search starts with when `--frontier` leaves them out, which grow
/// once a level fills a quarter of one
const START_FRONTIER: u64 = 1 << 20;
/// The most states a growing frontier holds; device memory usually stops it first
const MAX_FRONTIER: u64 = 1 << 32;

/// What the NVRTC search leaves for the rest of a check
pub enum Stage {
    /// The final verdict
    Done(Verdict),
    /// Go on with this backend, the CPU after a search; with what the search found when it
    /// stopped on a violation whose counterexample trace the CPU runner reconstructs
    Then(Backend, Option<Found>),
}

/// The failure a GPU search stopped on, which the CPU runner traces; Metal hands one over too
pub struct Found {
    /// The GPU that found it
    pub gpu: Gpu,
    /// The search's verdict
    pub verdict: Verdict,
    /// Every failure the search's last level raised (`outcome::level_failures`), its verdict
    /// among them: the CPU, in TLC's order, may meet another of them first
    pub level: Vec<Verdict>,
    /// The behavior a simulation found failing, which the CPU runner walks again alone
    /// (`--replay`) rather than searching
    pub replay: Option<u64>,
}

/// Who settles the verdict of a GPU search handed to the CPU runner
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Settles {
    /// The GPU search: the CPU runner reruns only for the trace, so the verdict stands
    /// without it
    Gpu,
    /// The CPU runner: the search's last level failed an invariant and also overflowed or
    /// errored computing a successor, and only a search in TLC's order tells which of them
    /// TLC meets first, so the GPU's invariant is no verdict until the CPU names it
    Cpu,
}

impl Found {
    /// Who settles the verdict: the CPU runner when a search's last level failed an
    /// invariant, which the GPU folds to its lowest code and hands over only where its trace
    /// kernels could not name the failing state TLC meets first, or beside a failure in Next,
    /// and when it deadlocked beside another failure. A simulation's behavior fails at one
    /// state, which folds nothing
    pub fn settles(&self) -> Settles {
        if self.replay.is_none() && (gpu_trace::folds(&self.verdict) || mixes_deadlock(&self.level))
        {
            Settles::Cpu
        } else {
            Settles::Gpu
        }
    }

    /// The stop a check ends on when the CPU runner stopped with `stop` before it settled a
    /// level only it settles, or None when the GPU's verdict stands without the CPU
    pub fn unsettled(&self, stop: &Stop) -> Option<Stop> {
        (self.settles() == Settles::Cpu).then(|| Stop {
            kind: stop.kind,
            message: format!(
                "the {} search's last level failed more than one way or failed an invariant, and the CPU runner, which tells which failure TLC meets first there, stopped before it did: {}",
                self.gpu.name(),
                stop.message
            ),
            hint: stop.hint.clone(),
        })
    }

    /// The check's verdict once the CPU runner, rerun for the trace, reported `cpu`, with the
    /// notes that say where the verdict and its trace came from. Both searches are exact, so
    /// the CPU stops on the GPU's failure or, when the GPU's last level failed more than one
    /// way, on whichever of them TLC's order meets first; anything else is a disagreement
    pub fn settle(self, cpu: &RunnerOutcome) -> Result<(Verdict, Vec<String>), Stop> {
        let gpu = self.gpu.name();
        let run = if self.replay.is_some() {
            "simulation"
        } else {
            "search"
        };
        // the trace is extra: a rerun that stopped before a verdict of the model, out of memory
        // or on a limit of its own, leaves the GPU's verdict standing, unless only the CPU
        // settles it
        if let Verdict::Stopped(stop) = &cpu.verdict {
            if let Some(unsettled) = self.unsettled(stop) {
                return Err(unsettled);
            }
            return Ok((
                self.verdict,
                vec![format!(
                    "the {gpu} {run} found the violation; no counterexample trace: the CPU runner, rerun for it, stopped first: {}",
                    stop.message
                )],
            ));
        }
        let same = |v: &Verdict| same_failure(v, &cpu.verdict);
        // a GPU level carries only its lowest failed invariant code, so the CPU settles it in
        // TLC's order and may meet another invariant, or another state's error, first
        let settled_inv = self.settles() == Settles::Cpu && gpu_trace::folds(&cpu.verdict);
        let (verdict, found) = if same(&self.verdict) {
            // the CPU's, which names the action of an overflow in Next and carries the lasso
            // it printed, with the GPU search's counts and timings
            (
                cpu.verdict.clone().with_stats_of(&self.verdict),
                format!("the {gpu} {run} found the violation"),
            )
        } else if self.level.iter().any(same) || settled_inv {
            (
                cpu.verdict.clone().with_stats_of(&self.verdict),
                format!(
                    "the {gpu} search's last level failed more than one way; the CPU runner, in TLC's order, met this failure first"
                ),
            )
        } else {
            return Err(Stop::new(
                StopKind::Runner,
                format!(
                    "the {gpu} and CPU {run}s disagree: {gpu} found {:?}, the CPU {:?}",
                    self.verdict, cpu.verdict
                ),
            ));
        };
        let mut notes = Vec::new();
        if cpu.trace.is_some() || cpu.lasso_trace.is_some() {
            notes.push(format!("{found}; the CPU runner reconstructed its trace"));
        } else {
            // the runner's own reason, such as a --trace-limit too low, which the check's
            // runner log (the GPU search's) would otherwise lose
            notes.push(format!(
                "{found}; the CPU runner, rerun for its trace, made none"
            ));
            notes.extend(
                cpu.log
                    .iter()
                    .filter(|l| l.starts_with("no counterexample trace:"))
                    .cloned(),
            );
        }
        Ok((verdict, notes))
    }
}

/// Whether a level that deadlocked also failed another way. The search sets each failure's
/// bit for the whole level and the result parser ranks a deadlock first, but TLC stops at
/// whichever failure its order meets first, so only the CPU runner settles such a level
pub fn mixes_deadlock(level: &[Verdict]) -> bool {
    level.iter().any(|v| matches!(v, Verdict::Deadlock))
        && level.iter().any(|v| !matches!(v, Verdict::Deadlock))
}

/// Whether only the CPU runner, searching in TLC's order, settles the stop of a GPU search
/// whose verdict is `verdict` and whose last level raised `level`: an invariant beside an
/// overflow or error in Next (`level_overflow`), which may be an error TLC raises first, or
/// a deadlock beside another failure. CUDA, NVRTC and Metal hand such a level over with or
/// without `--no-trace`
pub fn cpu_orders(verdict: &Verdict, level: &[Verdict], level_overflow: bool) -> bool {
    crate::widen::Cause::of(verdict, &[], level_overflow) == Some(crate::widen::Cause::SameLevel)
        || mixes_deadlock(level)
}

/// Whether `v` is an overflow or evaluation error computing a successor in Next
fn is_next_failure(v: &Verdict) -> bool {
    matches!(
        v,
        Verdict::Error(
            EvalError::EncodingOverflow(OverflowSite::Next { .. }) | EvalError::Next { .. }
        )
    )
}

/// Whether the CPU runner's verdict `cpu` is the failure `gpu` the search reported: the same,
/// but for the action of an overflow in Next, which only the CPU runner's trace names, and
/// the counts and lasso a PROPERTY's violation carries, which are each run's own
fn same_failure(gpu: &Verdict, cpu: &Verdict) -> bool {
    // the GPU reports any error computing a successor as an overflow, which the CPU's trace
    // tells apart from a false Assert or another error TLC raises
    match (gpu, cpu) {
        (
            Verdict::LivenessViolated { property: a, .. },
            Verdict::LivenessViolated { property: b, .. },
        ) => a == b,
        (
            Verdict::PropertyViolated {
                kind: ka,
                property: a,
                ..
            },
            Verdict::PropertyViolated {
                kind: kb,
                property: b,
                ..
            },
        ) => (ka, a) == (kb, b),
        _ => {
            (is_next_failure(gpu) && is_next_failure(cpu))
                || format!("{gpu:?}") == format!("{cpu:?}")
        }
    }
}

/// The lowered model the generator wrote to `cu`, with its metadata beside it as .json and
/// how its states decode for a counterexample; the generator writes them only for a model its
/// GPU eligibility leaves on CUDA
fn load(cu: &Path) -> Result<(Model, TraceLayout), Stop> {
    let read = |p: &Path| {
        std::fs::read_to_string(p).map_err(|e| {
            Stop::new(
                StopKind::Generation,
                format!("read the CUDA C++ model {}: {e}", p.display()),
            )
        })
    };
    let bad_meta = |why: String| {
        Stop::new(
            StopKind::Generation,
            format!("the CUDA C++ model's metadata: {why}"),
        )
    };
    let mut json: Value = serde_json::from_str(&read(&cu.with_extension("json"))?)
        .map_err(|e| bad_meta(e.to_string()))?;
    let words = json["words"].as_u64().unwrap_or(0) as usize;
    let layout = take_layout(&mut json, words).map_err(bad_meta)?;
    // through `parse`, which reads an older generator's metadata too
    let meta = ModelMeta::parse(json).map_err(|e| bad_meta(e.to_string()))?;
    Ok((
        Model {
            meta,
            cu: read(cu)?,
        },
        layout,
    ))
}

/// Goes on with the CPU after a blocker the auto choice falls back on
fn to_cpu(opts: &CheckOptions, report: &mut Draft, blockers: Vec<Blocker>) -> Result<Stage, Stop> {
    off_gpu(opts, report, Gpu::Cuda, blockers)?;
    describe(report, opts, &Backend::Cpu);
    Ok(Stage::Then(Backend::Cpu, None))
}

/// A simulation the GPU cannot run, `e`: the device, its driver or its memory goes to the
/// CPU under the auto choice with a blocker saying which, and `--gpu` refuses it; a run that
/// stopped otherwise stops the check
fn sim_off_gpu(opts: &CheckOptions, report: &mut Draft, e: SearchError) -> Result<Stage, Stop> {
    let blocker = match e {
        SearchError::Device(e) => Blocker::new(
            Kind::Device,
            format!("the CUDA driver cannot run the simulation: {e}"),
            "install or update the NVIDIA driver so `nvidia-smi` lists the GPU",
        ),
        SearchError::Load(e) => Blocker::new(
            Kind::KernelCompile,
            format!("the CUDA driver could not load the model's simulation kernels: {e}"),
            "set WARPSPEC_ARCH to this GPU's architecture, or update the NVIDIA driver to one that supports NVRTC's PTX",
        )
        .about(SubjectKind::Env, "WARPSPEC_ARCH"),
        SearchError::Capacity(e) => Blocker::new(
            Kind::Capacity,
            format!("the simulation's walks do not fit on the GPU: {e}"),
            "lower --num-traces, which bounds the walks the GPU holds at once, or check on the CPU",
        )
        .about(SubjectKind::Flag, "--num-traces"),
        SearchError::Stopped(m) => {
            return Err(Stop::new(
                StopKind::Runner,
                format!("the CUDA simulation: {m}"),
            ));
        }
    };
    to_cpu(opts, report, vec![blocker])
}

/// The blocker for kernels the CUDA driver could not load, which the default backend retries
/// with NVRTC
fn unloadable(e: &str, kernels: &warpspec_cuda::Kernels) -> Blocker {
    Blocker::new(
        Kind::KernelCompile,
        format!("the CUDA driver could not load the model's kernels: {e}"),
        format!(
            "set WARPSPEC_ARCH to this GPU's architecture if it is not {}, or update the NVIDIA driver to one that supports {}'s PTX",
            kernels.arch(),
            kernels.compiler()
        ),
    )
    .about(SubjectKind::Env, "WARPSPEC_ARCH")
}

/// Runs the CUDA search of a check on `backend`, from the generator's lowering at `cu` and,
/// for the direct PTX emitter, its Rust model at `rs`, which the check's GPU eligibility
/// already cleared. Kernels the compiler refuses, a machine whose driver or device the search
/// cannot use, and tables too large for the GPU go to the CPU under the auto choice; `--gpu`
/// refuses them
pub fn stage(
    opts: &CheckOptions,
    cu: &Path,
    rs: &Path,
    report: &mut Draft,
    backend: Backend,
    cache: &Cache,
) -> Result<Stage, Stop> {
    let tc = match &backend {
        Backend::Gpu(tc) => match &tc.build {
            CudaBuild::Nvrtc(_) | CudaBuild::Ptx(_) => tc.clone(),
            CudaBuild::Oxide(_) => return Ok(Stage::Then(backend, None)),
        },
        _ => return Ok(Stage::Then(backend, None)),
    };
    let (model, layout) = load(cu)?;
    let traces = Traces { layout, rs };
    // only the direct PTX build runs the liveness pass the cfg's PROPERTIES need
    let nvrtc = matches!(tc.build, CudaBuild::Nvrtc(_));
    if let Some(b) = cuda_live::refusal(opts, &model.meta, nvrtc)? {
        return to_cpu(opts, report, vec![b]);
    }

    let compiled = match &tc.build {
        CudaBuild::Nvrtc(nvrtc) => match compile_nvrtc(opts, &tc, nvrtc, &model, cache)? {
            Ok(c) => c,
            Err(b) => return to_cpu(opts, report, vec![b]),
        },
        CudaBuild::Ptx(why) => match compile_ptx(opts, &tc, rs, &model, cache)? {
            Ok(c) => c,
            Err(refused) => {
                return match why {
                    DirectPtx::Chosen => to_cpu(opts, report, vec![refused]),
                    DirectPtx::Default(fallback) => {
                        nvrtc_instead(opts, report, &tc, fallback, &model, &traces, cache, refused)
                    }
                };
            }
        },
        CudaBuild::Oxide(_) => unreachable!("cuda-oxide builds return above"),
    };
    match run(opts, report, &tc, &model, &traces, &compiled)? {
        Ok(stage) => Ok(stage),
        Err(unloadable) => match &tc.build {
            CudaBuild::Ptx(DirectPtx::Default(fallback)) => nvrtc_instead(
                opts, report, &tc, fallback, &model, &traces, cache, unloadable,
            ),
            _ => to_cpu(opts, report, vec![unloadable]),
        },
    }
}

/// What a counterexample trace on the GPU decodes with: the layout the generator wrote beside
/// the model, and the generated Rust model, whose decoders give a pruned state a trace ends in
struct Traces<'a> {
    layout: TraceLayout,
    rs: &'a Path,
}

/// Kernels in hand: what compiled them, and where they are cached
struct Compiled {
    kernels: warpspec_cuda::Kernels,
    /// The liveness pass's kernels, when the cfg's PROPERTIES need it
    live: Option<LiveKernels>,
    cache_dir: Option<std::path::PathBuf>,
    /// The NVRTC library, for the build note, as ` (path, source)`
    library: String,
}

impl Compiled {
    /// Whether every kernel the check runs came from the cache
    fn hit(&self) -> bool {
        self.kernels.cached() && self.live.as_ref().is_none_or(|l| l.cached)
    }

    /// Seconds spent compiling or loading every kernel the check runs
    fn build_s(&self) -> f64 {
        self.kernels.compile_s() + self.live.as_ref().map_or(0.0, |l| l.compile_s)
    }
}

/// Records `c` in the report and, unless the check only builds, searches with its kernels; or
/// the blocker of a driver that cannot load them
fn run(
    opts: &CheckOptions,
    report: &mut Draft,
    tc: &GpuToolchain,
    model: &Model,
    traces: &Traces,
    c: &Compiled,
) -> Result<Result<Stage, Blocker>, Stop> {
    report.cache = Some(CacheInfo {
        key: c.kernels.key().to_string(),
        // a check with a lowering always runs the generator, which writes it
        inputs_hit: false,
        hit: c.hit(),
        dir: c.cache_dir.clone(),
    });
    report.timings.build_s = c.build_s();
    if opts.build_only {
        note_to(
            report,
            opts,
            format!(
                "compiled the model's kernels{} for {} with {}{}{}",
                if c.live.is_some() {
                    " and its liveness kernels"
                } else {
                    ""
                },
                tc.arch,
                c.kernels.compiler(),
                c.library,
                match &c.cache_dir {
                    Some(d) => format!(", cached in {}", d.display()),
                    None => String::new(),
                }
            ),
        );
        return Ok(Ok(Stage::Done(Verdict::Built)));
    }
    if let Some(plan) = &opts.simulate {
        // the CPU runner checks the PROPERTIES on each behavior, the kernels do not
        let props = gpu_sim::property_blockers(opts, &model.meta);
        if !props.is_empty() {
            return to_cpu(opts, report, props).map(Ok);
        }
        let sim = match Simulator::open(&c.kernels, opts.device()) {
            Ok(s) => s,
            Err(SearchError::Load(e)) => return Ok(Err(unloadable(&e, &c.kernels))),
            Err(e) => return sim_off_gpu(opts, report, e).map(Ok),
        };
        return simulate(opts, plan, model, &c.kernels, &sim, report).map(Ok);
    }
    search(opts, report, tc, model, traces, &c.kernels, c.live.as_ref())
}

/// The default backend's way past the direct PTX emitter: NVRTC compiles the model, for the
/// reason `why` (the emitter's refusal, or the driver's of its PTX), and the check searches
/// with that; without NVRTC, or with its kernels refused too, the check goes to the CPU with
/// every reason, the missing NVRTC first so the hint to install it leads
#[allow(clippy::too_many_arguments)]
fn nvrtc_instead(
    opts: &CheckOptions,
    report: &mut Draft,
    tc: &GpuToolchain,
    fallback: &NvrtcFallback,
    model: &Model,
    traces: &Traces,
    cache: &Cache,
    why: Blocker,
) -> Result<Stage, Stop> {
    if cuda_live::needed(opts, &model.meta) {
        return to_cpu(opts, report, vec![why, cuda_live::no_nvrtc_pass()]);
    }
    let nvrtc = match fallback.find(&tc.arch) {
        Ok(n) => n,
        Err(missing) => return to_cpu(opts, report, vec![missing, why]),
    };
    if opts.progress {
        eprintln!(
            "warpspec: the direct PTX backend cannot run this model ({}); compiling with NVRTC",
            why.reason
        );
    }
    let tc = GpuToolchain {
        build: CudaBuild::Nvrtc(nvrtc.clone()),
        ..tc.clone()
    };
    let compiled = match compile_nvrtc(opts, &tc, &nvrtc, model, cache)? {
        Ok(c) => c,
        Err(b) => return to_cpu(opts, report, vec![why, b]),
    };
    // only kernels NVRTC compiled are worth the note; a refusal says why in its blockers
    note_to(
        report,
        opts,
        format!(
            "compiled with NVRTC: the direct PTX backend cannot run this model ({})",
            why.reason
        ),
    );
    match run(opts, report, &tc, model, traces, &compiled)? {
        Ok(stage) => Ok(stage),
        Err(b) => to_cpu(opts, report, vec![why, b]),
    }
}

/// The kernels a check needs: the simulation's for `--simulate`, else the search's
fn program(opts: &CheckOptions) -> Program {
    match opts.simulate {
        Some(_) => Program::Simulate,
        None => Program::Search,
    }
}

/// The stack the direct PTX emitter runs on
const PTX_STACK: usize = 256 << 20;

/// The model's kernels written as PTX by warpspec-ptx from the generator's Rust model at
/// `rs`, the search's or with `--simulate` the simulation's, cached under `ptx/`, apart from
/// NVRTC's; or the blocker that sends the check to the CPU
fn compile_ptx(
    opts: &CheckOptions,
    tc: &GpuToolchain,
    rs: &Path,
    model: &Model,
    cache: &Cache,
) -> Result<Result<Compiled, Blocker>, Stop> {
    let cache_dir = (!opts.no_cache).then(|| cache.ptx_cache_dir());
    if opts.progress {
        eprintln!(
            "warpspec: writing the model's kernels for {} as PTX",
            tc.arch
        );
    }
    let src = std::fs::read_to_string(rs).map_err(|e| {
        Stop::new(
            StopKind::Generation,
            format!("read the generated model {}: {e}", rs.display()),
        )
    })?;
    // lowering and emitting recurse as deeply as the model's expressions nest, which a large
    // model takes past a main thread's stack (1 MiB on Windows)
    let compiled = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(PTX_STACK)
            .spawn_scoped(s, || {
                let kernels = warpspec_cuda::compile_direct_program(
                    model,
                    &src,
                    program(opts),
                    &tc.arch,
                    cache_dir.as_ref(),
                )?;
                let live = cuda_live::needed(opts, &model.meta)
                    .then(|| cuda_live::compile(model, &src, tc, cache_dir.as_ref()));
                Ok((kernels, live))
            })
            .map(|h| h.join())
    });
    match compiled {
        Ok(Ok(Ok((kernels, live)))) => {
            // protect and note any file actually written before returning a liveness refusal
            // or compile error, so a search PTX write still counts toward the session's trim
            if let Some(dir) = &cache_dir {
                cache.protect(&dir.path().join(format!("{}.ptx", kernels.key())));
            }
            let live_written = match &live {
                Some(Ok(Ok(l))) => {
                    if let Some(dir) = &cache_dir {
                        cache.protect(&dir.path().join(format!("{}.ptx", l.key)));
                    }
                    l.cache_written
                }
                _ => false,
            };
            if cache_dir.is_some() && (kernels.cache_written() || live_written) {
                cache.note_write();
            }
            // the liveness kernels go with the search's, refused as one
            let live = match live.transpose()?.transpose() {
                Ok(live) => live,
                Err(refused) => return Ok(Err(refused)),
            };
            Ok(Ok(Compiled {
                kernels,
                live,
                cache_dir: cache_dir.map(|d| d.path()),
                library: String::new(),
            }))
        }
        Ok(Ok(Err(CompileError::Direct(b)))) => Ok(Err(b)),
        Ok(Ok(Err(e))) => Err(Stop::new(StopKind::Build, e.to_string())),
        Ok(Err(_)) => Err(Stop::new(
            StopKind::Build,
            "the direct PTX emitter panicked",
        )),
        Err(e) => Err(Stop::new(
            StopKind::Build,
            format!("start the direct PTX emitter's thread: {e}"),
        )),
    }
}

/// The model's kernels compiled by `nvrtc`, cached under `cuda/`; or the blocker that sends
/// the check to the CPU
fn compile_nvrtc(
    opts: &CheckOptions,
    tc: &GpuToolchain,
    nvrtc: &warpspec_cuda::nvrtc::Nvrtc,
    model: &Model,
    cache: &Cache,
) -> Result<Result<Compiled, Blocker>, Stop> {
    let cache_dir = (!opts.no_cache).then(|| cache.cuda_cache_dir());
    if opts.progress {
        eprintln!("warpspec: compiling the model for {} with NVRTC", tc.arch);
    }
    let library = format!("{}, {}", nvrtc.path, nvrtc.source.name());
    let kernels = match warpspec_cuda::compile_program(
        nvrtc,
        model,
        program(opts),
        &tc.arch,
        cache_dir.as_ref(),
    ) {
        Ok(k) => k,
        Err(e @ CompileError::UnsupportedArch { .. }) => {
            // the download is worth naming only when a pinned release compiles for the GPU
            let download = crate::nvrtc_install::capability(&tc.arch)
                .is_some_and(crate::nvrtc_install::offers)
                && std::env::var_os("WARPSPEC_NVRTC").is_none_or(|v| v.is_empty());
            let b = Blocker::new(
                Kind::Device,
                format!("{e} ({library})"),
                format!(
                    "set WARPSPEC_ARCH to a target this NVRTC supports if the GPU is not {}, {}or install a CUDA toolkit whose NVRTC supports it and point CUDA_HOME or WARPSPEC_NVRTC at it",
                    tc.arch,
                    if download {
                        "pass --install-nvrtc (or run `warpspec install-nvrtc`) to download an NVRTC that does, "
                    } else {
                        ""
                    }
                ),
            )
            .about(SubjectKind::Env, "WARPSPEC_ARCH");
            return Ok(Err(b));
        }
        Err(e @ CompileError::WideInteger { bits, limit }) => {
            let b = Blocker::new(
                Kind::WideInteger { bits, limit },
                format!("{e} ({library})"),
                "unset WARPSPEC_CUDA_BACKEND to write the kernels as PTX, which holds 128-bit integers as pairs of 64-bit registers on sm_70 and newer",
            );
            return Ok(Err(b));
        }
        Err(CompileError::Compile { log }) => {
            let b = Blocker::new(
                Kind::KernelCompile,
                format!(
                    "NVRTC could not compile the model's CUDA C++: {}",
                    first_error(&log)
                ),
                "none in the spec: a spec TLC accepts that stops here is a bug in warpspec's CUDA lowering, worth reporting with the spec and this message",
            );
            return Ok(Err(b));
        }
        Err(e) => return Err(Stop::new(StopKind::Build, e.to_string())),
    };
    if let Some(dir) = &cache_dir {
        let path = dir.path();
        cache.protect(&path.join(format!("{}.cubin", kernels.key())));
        cache.protect(&path.join(format!("{}.ptx", kernels.key())));
        if kernels.cache_written() {
            cache.note_write();
        }
    }
    Ok(Ok(Compiled {
        kernels,
        live: None,
        cache_dir: cache_dir.map(|d| d.path()),
        library: format!(" ({library})"),
    }))
}

/// Searches with `kernels`, and traces a violation on the GPU with their trace kernels,
/// handing it to the CPU runner only where the GPU cannot trace it; or the blocker of a driver
/// that cannot load them, which the caller may answer with other kernels
fn search(
    opts: &CheckOptions,
    report: &mut Draft,
    tc: &GpuToolchain,
    model: &Model,
    traces: &Traces,
    kernels: &warpspec_cuda::Kernels,
    live: Option<&LiveKernels>,
) -> Result<Result<Stage, Blocker>, Stop> {
    let search_opts = options(opts, &model.meta)?;
    if live.is_some()
        && let Some(b) = cuda_live::frontier_too_small(&model.meta, &search_opts)
    {
        return to_cpu(opts, report, vec![b]).map(Ok);
    }
    crate::progress::search_starts(report);
    let ran = match warpspec_cuda::search::run(kernels, &search_opts) {
        Ok(s) => match live {
            Some(lk) => match cuda_live::run(&model.meta, lk, tc, &search_opts, s)? {
                cuda_live::Live::Ran(r) => r,
                cuda_live::Live::Cpu(b) => return to_cpu(opts, report, vec![b]).map(Ok),
            },
            None => Ran::of(&model.meta, &tc.arch, &search_opts, s),
        },
        Err(SearchError::Device(e)) => {
            let b = Blocker::new(
                Kind::Device,
                format!("the CUDA driver cannot run the search: {e}"),
                "install or update the NVIDIA driver so `nvidia-smi` lists the GPU",
            );
            return to_cpu(opts, report, vec![b]).map(Ok);
        }
        Err(SearchError::Load(e)) => return Ok(Err(unloadable(&e, kernels))),
        Err(SearchError::Capacity(e)) => {
            let b = Blocker::new(
                Kind::Capacity,
                e,
                "lower --slots or --frontier, or add --compact to keep the visited set in less memory",
            );
            return to_cpu(opts, report, vec![b]).map(Ok);
        }
        Err(SearchError::Stopped(msg)) => Ran {
            success: false,
            stdout: String::new(),
            stderr: format!("Error: {msg}"),
            seconds: 0.0,
            stopped: None,
            stop: None,
        },
    };
    report.timings.run_s = ran.seconds;
    let parsed = parse_runner(ran.success, &ran.stdout, &ran.stderr);
    if let Some(stats) = parsed.verdict.stats() {
        report.timings.search_s = stats.search.seconds;
    }
    report.runner_log = parsed.log;
    report.runner = parsed.raw.or(ran.stopped);
    let violation = matches!(
        parsed.verdict,
        Verdict::Violated { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::PropertyViolated { .. }
            | Verdict::Deadlock
            | Verdict::Error(
                EvalError::Invariant(_)
                    | EvalError::InitInvariant(_)
                    | EvalError::EncodingOverflow(_)
            )
    );
    // a verdict the CPU runner does not settle takes the overflow beside the invariant its
    // level failed from the search's own stop, so the check widens past it as it does after
    // the CPU runner's settling run
    let level_overflow = crate::outcome::level_overflowed(&ran.stderr);
    let overflow = matches!(
        parsed.verdict,
        Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { .. }))
    );
    let to_cpu_trace = |verdict: Verdict| {
        Stage::Then(
            Backend::Cpu,
            Some(Found {
                gpu: Gpu::Cuda,
                level: level_failures(&ran.stderr),
                verdict,
                replay: None,
            }),
        )
    };
    // an overflow beside the invariant its level failed may be an error TLC raises, which
    // every layout raises, rather than a value a wider layout holds, and a deadlock beside
    // another failure may come after it in TLC's order; the CPU runner tells them apart, so
    // it settles the level before the check widens or reports it
    if cpu_orders(
        &parsed.verdict,
        &level_failures(&ran.stderr),
        level_overflow,
    ) {
        return Ok(Ok(to_cpu_trace(parsed.verdict)));
    }
    // the search folds the level it stopped in to its lowest invariant code, so the trace
    // kernels name the failing state TLC meets first, with or without its trace; where they
    // cannot, the CPU runner, in TLC's order, settles it
    if gpu_trace::folds(&parsed.verdict) {
        let start = std::time::Instant::now();
        let limit = opts.trace_limit.unwrap_or(DEFAULT_LIMIT);
        let first = Tracer::open(kernels, opts.device())
            .map_err(gpu_trace::kernels)
            .and_then(|mut tracer| gpu_trace::first(&mut tracer, &model.meta, limit));
        report.timings.run_s += start.elapsed().as_secs_f64();
        let Ok((verdict, path, failure)) = first else {
            return Ok(Ok(to_cpu_trace(parsed.verdict)));
        };
        if !opts.traces(false) {
            report.level_overflow = level_overflow;
            return Ok(Ok(Stage::Done(verdict)));
        }
        let start = std::time::Instant::now();
        let rendered = gpu_trace::ready(&traces.layout)
            .and_then(|layout| gpu_trace::finish(layout, &path, &failure, traces.rs));
        report.timings.run_s += start.elapsed().as_secs_f64();
        return Ok(Ok(match rendered {
            Ok(r) => {
                report.trace = r.json.get("trace").cloned();
                report.trace_text = Some(r.text.trim_end().to_string());
                report.level_overflow = level_overflow;
                Stage::Done(verdict)
            }
            Err(NoTrace::Final(note)) => {
                note_to(report, opts, note);
                report.level_overflow = level_overflow;
                Stage::Done(verdict)
            }
            Err(NoTrace::Gpu(why)) => {
                note_to(
                    report,
                    opts,
                    format!(
                        "the GPU could not trace the violation ({why}); the CPU runner traces it"
                    ),
                );
                to_cpu_trace(verdict)
            }
        }));
    }
    if !violation || !opts.traces(overflow) {
        report.level_overflow = level_overflow;
        return Ok(Ok(Stage::Done(parsed.verdict)));
    }
    let mut verdict = parsed.verdict;
    let failure = ran
        .stop
        .as_ref()
        .and_then(|stop| gpu_trace::failure(&model.meta, &verdict, stop));
    let Some(failure) = failure else {
        return Ok(Ok(to_cpu_trace(verdict)));
    };
    // --tlc-ints tells TLC's integer overflow from the trace of a successor that overflowed,
    // which only the CPU runner's trace does
    if failure == Failure::Overflow && opts.generator.ints == crate::generator::Ints::Tlc {
        return Ok(Ok(to_cpu_trace(verdict)));
    }
    let start = std::time::Instant::now();
    let traced = gpu_trace::ready(&traces.layout).and_then(|layout| {
        let mut tracer = Tracer::open(kernels, opts.device()).map_err(gpu_trace::kernels)?;
        let limit = opts.trace_limit.unwrap_or(DEFAULT_LIMIT);
        gpu_trace::search(&mut tracer, layout, &failure, limit, traces.rs)
    });
    report.timings.run_s += start.elapsed().as_secs_f64();
    let stage = match traced {
        Ok(r) => {
            // the trace is extra: the search's verdict stands with or without it
            gpu_trace::name_overflow(&mut verdict, &r);
            report.trace = r.json.get("trace").cloned();
            report.trace_text = Some(r.text.trim_end().to_string());
            Stage::Done(verdict)
        }
        Err(NoTrace::Final(note)) => {
            note_to(report, opts, note);
            Stage::Done(verdict)
        }
        Err(NoTrace::Gpu(why)) => {
            note_to(
                report,
                opts,
                format!("the GPU could not trace the violation ({why}); the CPU runner traces it"),
            );
            to_cpu_trace(verdict)
        }
    };
    if matches!(stage, Stage::Done(_)) {
        report.level_overflow = level_overflow;
    }
    Ok(Ok(stage))
}

/// A `--simulate` check on CUDA: the random walks of cu/sim.cuh or warpspec-ptx's, whose
/// verdict and counts the check reports; a failing behavior goes to the CPU runner, which
/// walks it again alone for its counterexample. A device or driver the walks cannot use goes
/// to the CPU under the auto choice, as for the search; `sim` holds the loaded kernels, which
/// `run` opens so that kernels the driver cannot load are retried with NVRTC
fn simulate(
    opts: &CheckOptions,
    plan: &Simulate,
    model: &Model,
    kernels: &warpspec_cuda::Kernels,
    sim: &Simulator,
    report: &mut Draft,
) -> Result<Stage, Stop> {
    let start = std::time::Instant::now();
    let o = SimOptions {
        traces: plan.traces,
        depth: plan.depth,
        seed: plan.seed,
        deadlock: gpu_sim::deadlock(opts, &model.meta),
        chunk: CHUNK,
    };
    // TLC checks every initial state before it walks from any, the CONSTRAINT's pruned ones
    // included, so one that fails stops the run even when Init keeps no state
    let codes = match model.meta.init_states() {
        0 => Vec::new(),
        _ => match sim.init_codes() {
            Ok(c) => c,
            Err(e) => return sim_off_gpu(opts, report, e),
        },
    };
    let init_failure = gpu_sim::init_failure(&codes, &model.meta);
    // the runner's own words, which parse to the same stop
    if init_failure.is_none() && model.meta.init_states() == 0 {
        let msg = "Error: no initial state satisfies Init and the CONSTRAINT, so --simulate has no behavior to walk";
        return Ok(Stage::Done(parse_runner(false, "", msg).verdict));
    }
    let device = format!("{} ({})", sim.device(), kernels.arch());
    let (walked, ended, seconds, extra) = match init_failure {
        Some(e) => (
            Walked::default(),
            e,
            start.elapsed().as_secs_f64(),
            json!({"device": device}),
        ),
        None => {
            // the walks' buffers, allocated per run, may not fit beside the model's
            let out = match sim.run(&o) {
                Ok(out) => out,
                Err(e) => return sim_off_gpu(opts, report, e),
            };
            let t = out.totals;
            let ended = match out.failed {
                None => Ended::Passed,
                Some(f) => Ended::Failed {
                    id: f.id,
                    steps: f.steps,
                    err: f.err,
                    code: f.code,
                },
            };
            let walked = Walked {
                completed: t.completed,
                steps: t.steps,
                generated: t.generated,
                max_depth: t.max_depth,
            };
            let extra = json!({
                "device": device, "walks_at_once": o.chunk.min(plan.traces),
                "setup_s": out.setup_s, "chunks": out.chunks,
            });
            (walked, ended, out.seconds, extra)
        }
    };
    let ran = gpu_sim::ran(&model.meta, plan, &walked, ended, seconds, extra);
    report.timings.run_s = start.elapsed().as_secs_f64() + sim.setup_s;
    let parsed = parse_runner(ran.success, &ran.stdout, &ran.stderr);
    report.runner_log = parsed.log;
    report.runner = parsed.raw;
    if let (Some(s), Some(run)) = (report.simulation.as_mut(), parsed.simulation) {
        report.timings.search_s = run.seconds;
        s.run = Some(run);
    }
    let behavior = match ended {
        Ended::Passed => None,
        // the CPU runner checks Init's states first whichever behavior it walks
        Ended::Init { .. } => Some(0),
        Ended::Failed { id, .. } => Some(id),
    };
    // only a failure the run reports has a trace to replay
    Ok(
        match behavior.filter(|_| {
            ran.cause
                .is_some_and(|c| opts.traces(c == gpu_sim::Cause::Overflow))
        }) {
            Some(b) => Stage::Then(
                Backend::Cpu,
                Some(Found {
                    gpu: Gpu::Cuda,
                    level: vec![parsed.verdict.clone()],
                    verdict: parsed.verdict,
                    replay: Some(b),
                }),
            ),
            None => Stage::Done(parsed.verdict),
        },
    )
}

/// The search's options from the check's flags and the model's cfg. Without `--slots` or
/// `--frontier` the plain search starts small and grows them; `--compact` and `--spill`
/// keep the runner's fixed defaults
fn options(opts: &CheckOptions, meta: &ModelMeta) -> Result<Options, Stop> {
    let spill = match &opts.spill {
        None => None,
        Some(s) => Some(SpillConfig {
            dir: s.dir.clone(),
            ram: match s.ram {
                Some(r) => r,
                None => warpspec_cuda::memory::available()
                    .map(|a| a / 2)
                    .ok_or_else(|| {
                        Stop::new(
                            StopKind::Usage,
                            "cannot read the memory available on this system",
                        )
                        .with_hint("pass --spill-ram")
                    })?,
            },
        }),
    };
    let grows = opts.compact.is_none();
    let (slots, max_slots) = match opts.slots {
        Some(s) => (s, s),
        None if grows => (START_SLOTS, warpspec_cuda::search::MAX_SLOTS),
        None => (DEFAULT_SLOTS, DEFAULT_SLOTS),
    };
    let (frontier, max_frontier) = match opts.frontier {
        Some(f) => (f, f),
        None if grows => (START_FRONTIER, MAX_FRONTIER),
        None => (DEFAULT_FRONTIER, DEFAULT_FRONTIER),
    };
    Ok(Options {
        device: opts.device(),
        slots,
        max_slots,
        frontier,
        max_frontier,
        batch: warpspec_cuda::search::BATCH,
        deadlock: gpu_sim::deadlock(opts, meta),
        compact: opts.compact,
        spill,
        threads: opts.threads.count(),
        levels: false,
        progress: crate::progress::gpu_hook(),
    })
}

/// NVRTC's first error line, which names the construct; the whole log is long
fn first_error(log: &str) -> &str {
    log.lines()
        .find(|l| l.contains("error"))
        .or_else(|| log.lines().find(|l| !l.trim().is_empty()))
        .unwrap_or("no log")
        .trim()
}

/// A finished search, in the runner's output formats
pub struct Ran {
    pub success: bool,
    /// The JSON summary line, when the search finished
    pub stdout: String,
    /// `Error: checker error: ...` when it stopped
    pub stderr: String,
    pub seconds: f64,
    /// The report of a search that stopped, `{"extra": ...}`, so that `--json`'s `runner`
    /// keeps how far its table and frontiers grew
    pub stopped: Option<Value>,
    /// Why the kernels stopped the search, when they did
    pub stop: Option<warpspec_cuda::Stop>,
}

impl Ran {
    fn of(meta: &ModelMeta, arch: &str, o: &Options, s: Searched) -> Self {
        let seconds = s.setup_s + s.seconds;
        let mut extra = s.extra;
        extra["device"] = json!(format!("{} ({arch})", s.device));
        // the plain search reports the sizes its table and frontiers grew to
        if extra.get("slots").is_none() {
            extra["slots"] = json!(o.slots);
        }
        if extra.get("frontier").is_none() {
            extra["frontier"] = json!(o.frontier);
        }
        extra["setup_s"] = json!(s.setup_s);
        if let Some(stop) = s.stop {
            return Self {
                success: false,
                stdout: String::new(),
                stderr: format!("Error: {}", meta.stop_message(&stop)),
                seconds,
                stopped: Some(json!({ "extra": extra })),
                stop: Some(stop),
            };
        }
        let t = s.totals;
        let secs = s.seconds.max(1e-9);
        let summary = json!({
            "spec": meta.name, "mode": "gpu", "generated_model": true,
            "state_bytes": meta.words * 8, "init": meta.init_states(), "distinct": t.distinct,
            "generated_all": t.gen_all, "generated_in_model": t.gen_in,
            "depth": t.depth, "widest_level": t.widest, "seconds": s.seconds,
            "distinct_per_s": t.distinct as f64 / secs, "generated_per_s": t.gen_all as f64 / secs,
            "extra": extra,
        });
        Self {
            success: true,
            stdout: summary.to_string(),
            stderr: String::new(),
            seconds,
            stopped: None,
            stop: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VIOLATED: &str =
        "Error: \n   0: \u{1b}[91mchecker error: invariant violated: Inv\u{1b}[0m\n";

    fn found() -> Found {
        let verdict = Verdict::Violated {
            property: "Inv".into(),
        };
        Found {
            gpu: Gpu::Cuda,
            level: vec![verdict.clone()],
            verdict,
            replay: None,
        }
    }

    fn check(extra: &[&str]) -> CheckOptions {
        use clap::Parser;
        let cli = crate::Cli::try_parse_from([&["warpspec", "check", "S.tla"], extra].concat())
            .expect("the arguments parse");
        let crate::Cmd::Check(args) = cli.cmd else {
            panic!("a check")
        };
        crate::check_options(*args, crate::cpu_backend::CpuBackendChoice::Auto)
    }

    fn meta(check_deadlock: bool) -> ModelMeta {
        ModelMeta::parse(json!({
            "name": "M", "words": 1, "init": [0], "init_generated": 1,
            "check_deadlock": check_deadlock, "invariant_names": [],
            "inv_eval_error": 1u32 << 31, "inv_overflow": 1u32 << 30, "liveness": null,
            "symmetry": false,
        }))
        .expect("metadata")
    }

    /// A search that grew its table and then stopped on a full one keeps its growth in
    /// `--json`'s `runner.extra`, beside the stop
    #[test]
    fn a_stopped_search_keeps_how_far_it_grew() {
        let grows = json!([[1u64 << 22, 1u64 << 24, 1.5, false]]);
        let searched = |stop| Searched {
            totals: Default::default(),
            stop,
            device: "GPU".into(),
            setup_s: 0.25,
            seconds: 1.0,
            extra: json!({ "slots": 1u64 << 24, "frontier": 1u64 << 20, "table_grows": grows }),
        };
        let o = options(&check(&[]), &meta(true)).expect("options");
        let full = warpspec_cuda::Stop {
            err: warpspec_cuda::search::ERR_TABLE_FULL,
            inv: 0,
        };
        let ran = Ran::of(&meta(true), "sm_90", &o, searched(Some(full)));
        assert!(!ran.success);
        assert!(ran.stderr.contains("table"), "{}", ran.stderr);
        let extra = &ran.stopped.expect("the stopped search's report")["extra"];
        assert_eq!(extra["table_grows"], grows);
        assert_eq!(extra["slots"], json!(1u64 << 24));
        assert_eq!(extra["device"], json!("GPU (sm_90)"));

        let ran = Ran::of(&meta(true), "sm_90", &o, searched(None));
        assert!(ran.success && ran.stopped.is_none());
        let summary: Value = serde_json::from_str(&ran.stdout).expect("a JSON summary");
        assert_eq!(summary["extra"]["table_grows"], grows);
    }

    /// `--no-deadlock` reaches the GPU kernels as their runtime flag, the cfg's
    /// CHECK_DEADLOCK otherwise, and `--gpu-device` picks the device
    #[test]
    fn search_options_carry_deadlock_and_the_device() {
        let o = options(&check(&[]), &meta(true)).expect("options");
        assert!(o.deadlock);
        assert_eq!(o.device, 0);
        let o = options(&check(&["--no-deadlock"]), &meta(true)).expect("options");
        assert!(!o.deadlock);
        let o = options(&check(&[]), &meta(false)).expect("options");
        assert!(!o.deadlock);
        let o = options(&check(&["--gpu-device", "3"]), &meta(true)).expect("options");
        assert_eq!(o.device, 3);
    }

    /// Unsized, the plain search starts small and may grow to the largest table and
    /// frontier; `--slots` and `--frontier` fix theirs, and `--compact` keeps the runner's
    /// fixed sizes
    #[test]
    fn unsized_searches_grow_and_sized_ones_stay() {
        let o = options(&check(&[]), &meta(true)).expect("options");
        assert_eq!((o.slots, o.max_slots), (START_SLOTS, 1 << 32));
        assert_eq!((o.frontier, o.max_frontier), (START_FRONTIER, MAX_FRONTIER));
        let o = options(
            &check(&["--slots", "2^20", "--frontier", "1000"]),
            &meta(true),
        )
        .expect("options");
        assert_eq!((o.slots, o.max_slots), (1 << 20, 1 << 20));
        assert_eq!((o.frontier, o.max_frontier), (1000, 1000));
        let o = options(&check(&["--compact", "2^20"]), &meta(true)).expect("options");
        assert_eq!((o.slots, o.max_slots), (DEFAULT_SLOTS, DEFAULT_SLOTS));
        assert_eq!(
            (o.frontier, o.max_frontier),
            (DEFAULT_FRONTIER, DEFAULT_FRONTIER)
        );
    }

    /// Walks whose buffers do not fit on the GPU go to the CPU with a capacity blocker under
    /// the auto choice, and `--gpu` refuses them with it; a run that stopped otherwise stops
    #[test]
    fn a_simulation_past_the_gpu_s_memory_goes_to_the_cpu() {
        let oom = || SearchError::Capacity("out of memory".into());
        let mut report = Draft::new(None);
        let stage = sim_off_gpu(&check(&["--simulate"]), &mut report, oom()).expect("to the CPU");
        assert!(matches!(stage, Stage::Then(Backend::Cpu, None)));
        let off = report.gpu_ineligible.expect("a blocker");
        assert_eq!(off.blockers[0].kind, Kind::Capacity);
        assert_eq!(
            off.blockers[0].subject.as_ref().map(|s| s.name.as_str()),
            Some("--num-traces")
        );

        let mut report = Draft::new(None);
        assert!(sim_off_gpu(&check(&["--simulate", "--gpu"]), &mut report, oom()).is_err());
        let refused = report.gpu_ineligible.expect("the blocker it refused with");
        assert_eq!(refused.blockers[0].kind, Kind::Capacity);

        let stop = sim_off_gpu(
            &check(&["--simulate"]),
            &mut Draft::new(None),
            SearchError::Stopped("CUDA: launch failed".into()),
        )
        .err()
        .expect("a stopped run stops the check");
        assert!(stop.message.contains("launch failed"), "{}", stop.message);
    }

    #[test]
    fn a_traced_violation_keeps_the_gpu_verdict() {
        let cpu = parse_runner(false, r#"{"trace":[{"x":0},{"x":1}]}"#, VIOLATED);
        assert!(cpu.trace.is_some());
        let (v, notes) = found().settle(&cpu).expect("the searches agree");
        assert!(matches!(v, Verdict::Violated { ref property } if property == "Inv"));
        assert_eq!(
            notes,
            ["the CUDA search found the violation; the CPU runner reconstructed its trace"]
        );
    }

    #[test]
    fn a_trace_past_the_limit_keeps_the_runner_s_reason() {
        let limit = "no counterexample trace: the trace search passed --trace-limit (2 states)";
        let cpu = parse_runner(false, "", &format!("{limit}\n{VIOLATED}"));
        assert!(cpu.trace.is_none());
        let (v, notes) = found().settle(&cpu).expect("the searches agree");
        assert!(matches!(v, Verdict::Violated { ref property } if property == "Inv"));
        assert_eq!(
            notes,
            [
                "the CUDA search found the violation; the CPU runner, rerun for its trace, made none",
                limit
            ]
        );
    }

    #[test]
    fn another_failure_of_the_level_is_the_cpu_s_and_a_stranger_is_a_disagreement() {
        let mut f = found();
        f.level.push(Verdict::Deadlock);
        let cpu = parse_runner(false, "", "Error: \n   0: checker error: deadlock\n");
        let (v, notes) = f.settle(&cpu).expect("the deadlock is in the level");
        assert!(matches!(v, Verdict::Deadlock));
        assert!(
            notes[0].contains("met this failure first; the CPU runner, rerun"),
            "{notes:?}"
        );

        let err = found().settle(&cpu).expect_err("the level had no deadlock");
        assert!(err.message.contains("disagree"), "{}", err.message);
    }

    #[test]
    fn a_mixed_level_gpu_handoff_accepts_the_first_invariant_the_cpu_settled() {
        let gpu_stderr = "Error: \n   0: checker error: invariant violated: A, encoding overflow\n";
        let cpu = parse_runner(
            false,
            r#"{"trace":[{"x":0},{"x":1}]}"#,
            "Error: \n   0: checker error: invariant violated: B\n",
        );
        for gpu in [Gpu::Cuda, Gpu::Metal] {
            let mixed = Found {
                gpu,
                verdict: Verdict::Violated {
                    property: "A".into(),
                },
                level: level_failures(gpu_stderr),
                replay: None,
            };
            let (v, notes) = mixed.settle(&cpu).expect("CPU settled the first invariant");
            assert!(
                matches!(v, Verdict::Violated { ref property } if property == "B"),
                "{gpu:?}: {v:?}"
            );
            assert!(
                notes[0].contains("met this failure first"),
                "{gpu:?}: {notes:?}"
            );
        }

        // a plain level folds to its lowest invariant code too, so where the trace kernels
        // could not name the first failure, the CPU's invariant is the verdict
        let plain = Found {
            gpu: Gpu::Cuda,
            verdict: Verdict::Violated {
                property: "A".into(),
            },
            level: vec![Verdict::Violated {
                property: "A".into(),
            }],
            replay: None,
        };
        assert_eq!(plain.settles(), Settles::Cpu);
        let (v, _) = plain.settle(&cpu).expect("the CPU settles the plain level");
        assert!(
            matches!(v, Verdict::Violated { ref property } if property == "B"),
            "{v:?}"
        );
    }

    /// A deadlock, which the GPU settles alone
    fn deadlocked() -> Found {
        Found {
            gpu: Gpu::Cuda,
            level: vec![Verdict::Deadlock],
            verdict: Verdict::Deadlock,
            replay: None,
        }
    }

    /// A last level that failed an invariant beside a failure in Next, as each GPU hands it
    /// to the CPU runner: an encoding overflow, or an Assert TLC may raise first
    fn mixed_levels(gpu: Gpu) -> [Found; 2] {
        let inv = Verdict::Violated {
            property: "Inv".into(),
        };
        let overflowed = level_failures(
            "Error: \n   0: checker error: invariant violated: Inv, encoding overflow\n",
        );
        assert_eq!(overflowed.len(), 2, "{overflowed:?}");
        let asserted = vec![
            inv.clone(),
            Verdict::Error(EvalError::Next {
                action: Some("Crash".into()),
                raised: crate::outcome::Raised::Assert,
            }),
        ];
        [overflowed, asserted].map(|level| Found {
            gpu,
            verdict: inv.clone(),
            level,
            replay: None,
        })
    }

    #[test]
    fn a_mixed_level_stays_unsettled_when_the_cpu_stops_first() {
        // the CPU runner fills its table before it reaches the level
        let cpu = parse_runner(false, "", "Error: \n   0: checker error: table full\n");
        let Verdict::Stopped(stop) = &cpu.verdict else {
            panic!("a capacity stop: {:?}", cpu.verdict)
        };
        let stop_kind = stop.kind;
        for gpu in [Gpu::Cuda, Gpu::Metal] {
            for found in mixed_levels(gpu) {
                assert_eq!(found.settles(), Settles::Cpu);
                let err = found
                    .settle(&cpu)
                    .expect_err("the GPU's invariant is no verdict until the CPU names it");
                assert_eq!(err.kind, stop_kind);
                assert!(
                    err.message.contains(gpu.name())
                        && err.message.contains("stopped before it did")
                        && err.message.contains("table full"),
                    "{gpu:?}: {}",
                    err.message
                );
            }
        }
        // a verdict the GPU settled alone keeps standing without its trace
        let (v, _) = deadlocked().settle(&cpu).expect("the GPU's verdict stands");
        assert!(matches!(v, Verdict::Deadlock), "{v:?}");
        // a failed invariant the GPU handed over is no verdict until the CPU names it
        assert!(found().settle(&cpu).is_err());
    }

    #[test]
    fn a_mixed_level_stays_unsettled_when_the_cpu_runner_never_runs() {
        let opts = check(&[]);
        for gpu in [Gpu::Cuda, Gpu::Metal] {
            for found in mixed_levels(gpu) {
                let mut report = crate::report::Draft::new(None);
                let stop = Stop::new(StopKind::Build, "cargo build failed".to_string());
                let err = crate::check::without_trace(&opts, &mut report, Some(&found), stop, "")
                    .expect_err("only the CPU settles the level");
                assert_eq!(err.kind, StopKind::Build);
                assert!(
                    err.message.contains("cargo build failed"),
                    "{gpu:?}: {}",
                    err.message
                );
                assert!(report.notes.is_empty(), "{:?}", report.notes);
            }
        }
        let mut report = crate::report::Draft::new(None);
        let stop = Stop::new(StopKind::Build, "cargo build failed".to_string());
        let v = crate::check::without_trace(&opts, &mut report, Some(&deadlocked()), stop, "")
            .expect("the GPU's verdict stands without its trace");
        assert!(matches!(v, Verdict::Deadlock), "{v:?}");
    }

    #[test]
    fn a_rerun_that_stops_first_keeps_the_gpu_verdict() {
        let overflow = Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
            action: None,
            site: None,
        }));
        let gpu = Found {
            gpu: Gpu::Cuda,
            level: vec![overflow.clone()],
            verdict: overflow,
            replay: None,
        };
        // the CPU runner, out of memory, dies before it reaches the failure
        let cpu = parse_runner(false, "", "memory allocation of 68719476736 bytes failed\n");
        assert!(
            matches!(cpu.verdict, Verdict::Stopped(_)),
            "{:?}",
            cpu.verdict
        );
        let (v, notes) = gpu.settle(&cpu).expect("the GPU's verdict stands");
        assert!(
            matches!(
                v,
                Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
                    action: None,
                    site: None
                }))
            ),
            "{v:?}"
        );
        assert_eq!(v.exit_code(crate::report::Mode::Exhaustive), 75);
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert!(
            notes[0]
                .contains("no counterexample trace: the CPU runner, rerun for it, stopped first: ")
                && notes[0].contains("memory allocation"),
            "{notes:?}"
        );
    }

    #[test]
    fn metal_s_failure_stands_through_the_cpu_rerun() {
        // Metal hands an overflow in Next to the CPU for the trace --tlc-ints reads; a rerun
        // that stops first never turns the failure into a stop (exit 1)
        let overflow = Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
            action: None,
            site: None,
        }));
        let gpu = Found {
            gpu: Gpu::Metal,
            level: vec![overflow.clone()],
            verdict: overflow,
            replay: None,
        };
        let cpu = parse_runner(false, "", "memory allocation of 68719476736 bytes failed\n");
        let (v, notes) = gpu.settle(&cpu).expect("Metal's verdict stands");
        assert_eq!(v.exit_code(crate::report::Mode::Exhaustive), 75, "{v:?}");
        assert!(
            notes[0].starts_with("the Metal search found the violation"),
            "{notes:?}"
        );
    }

    #[test]
    fn a_level_that_deadlocked_beside_a_failed_invariant_is_the_cpu_s_to_order() {
        // MixedInvDeadlock: Init is x \in 0..1, x = 0 steps to x = 2, which fails Inv, and
        // x = 1 deadlocks. The direct PTX, NVRTC and Metal searches set both bits in the
        // level (err 17), which the parser ranks as a deadlock, while TLC exits 12 on Inv
        let gpu_stderr = "Error: \n   0: checker error: invariant violated: Inv, deadlock\n";
        let gpu = parse_runner(false, "", gpu_stderr).verdict;
        assert!(matches!(gpu, Verdict::Deadlock), "{gpu:?}");
        let level = level_failures(gpu_stderr);
        assert!(mixes_deadlock(&level), "{level:?}");
        assert!(cpu_orders(&gpu, &level, false));
        // a plain deadlock, or a plain invariant, needs no CPU order
        let lone = level_failures("Error: \n   0: checker error: deadlock\n");
        assert!(!cpu_orders(&Verdict::Deadlock, &lone, false));
        let inv = Verdict::Violated {
            property: "Inv".into(),
        };
        assert!(!cpu_orders(&inv, std::slice::from_ref(&inv), false));

        let cpu = parse_runner(
            false,
            r#"{"trace":[{"x":0},{"x":2}]}"#,
            "Error: \n   0: checker error: invariant violated: Inv\n",
        );
        let stopped = parse_runner(false, "", "Error: \n   0: checker error: table full\n");
        for g in [Gpu::Cuda, Gpu::Metal] {
            let found = || Found {
                gpu: g,
                verdict: gpu.clone(),
                level: level.clone(),
                replay: None,
            };
            assert_eq!(found().settles(), Settles::Cpu, "{g:?}");
            let (v, notes) = found().settle(&cpu).expect("the CPU met Inv first");
            assert!(
                matches!(v, Verdict::Violated { ref property } if property == "Inv"),
                "{g:?}: {v:?}"
            );
            assert!(notes[0].contains("met this failure first"), "{notes:?}");
            assert_eq!(v.exit_code(crate::report::Mode::Exhaustive), 12);
            // the deadlock is no verdict until the CPU orders the level
            assert!(found().settle(&stopped).is_err(), "{g:?}");
        }
    }

    #[test]
    fn a_search_stop_names_an_overflow_beside_its_failed_invariant() {
        // the stop a verdict the CPU runner does not settle takes the overflow from
        let stderr = "Error: \n   0: checker error: invariant violated: B, encoding overflow\n";
        let verdict = parse_runner(false, "", stderr).verdict;
        assert!(matches!(verdict, Verdict::Violated { .. }), "{verdict:?}");
        let level_overflow = crate::outcome::level_overflowed(stderr);
        assert!(level_overflow);
        // the widening reads it as a same-level overflow, as it does after the CPU runner's
        // settling run
        assert_eq!(
            crate::widen::Cause::of(&verdict, &[], level_overflow),
            Some(crate::widen::Cause::SameLevel)
        );
    }

    #[test]
    fn an_overflow_in_next_takes_the_action_the_cpu_trace_names() {
        let overflow = |action: Option<&str>| {
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
                action: action.map(String::from),
                site: None,
            }))
        };
        let gpu = Found {
            gpu: Gpu::Cuda,
            level: level_failures("Error: \n   0: checker error: encoding overflow\n"),
            verdict: overflow(None),
            replay: None,
        };
        assert_eq!(
            format!("{:?}", gpu.level),
            format!("{:?}", [overflow(None)])
        );
        let cpu = parse_runner(
            false,
            r#"{"violation":{"kind":"encoding overflow","name":"Div"},"trace":[{"state":1,"action":"Initial predicate","vars":{"x":0}}]}"#,
            "Error: \n   0: checker error: encoding overflow\n",
        );
        let (v, notes) = gpu.settle(&cpu).expect("the searches agree");
        assert_eq!(format!("{v:?}"), format!("{:?}", overflow(Some("Div"))));
        assert_eq!(
            notes,
            ["the CUDA search found the violation; the CPU runner reconstructed its trace"]
        );
    }
    /// A fixed --frontier smaller than Init stops the safety search that sizes the liveness
    /// pass before it starts, so the default backend checks the model on the CPU, which
    /// ignores --frontier, and --gpu refuses it, naming the flag
    #[test]
    fn a_frontier_smaller_than_init_keeps_liveness_off_the_gpu() {
        let two = ModelMeta::parse(json!({
            "name": "M", "words": 1, "init": [0, 1], "init_generated": 2,
            "check_deadlock": true, "invariant_names": [],
            "inv_eval_error": 1u32 << 31, "inv_overflow": 1u32 << 30, "liveness": null,
            "symmetry": false,
        }))
        .expect("metadata");
        let sized = |args: &[&str]| {
            let o = options(&check(args), &two).expect("options");
            cuda_live::frontier_too_small(&two, &o)
        };
        assert!(sized(&[]).is_none());
        assert!(sized(&["--frontier", "2"]).is_none());
        let b = sized(&["--frontier", "1"]).expect("a blocker");
        assert_eq!(b.kind, Kind::Capacity);
        assert!(b.reason.contains("Init has 2 states"), "{}", b.reason);
        assert_eq!(
            b.subject.as_ref().map(|s| s.name.as_str()),
            Some("--frontier")
        );

        let mut report = Draft::new(None);
        let stage = to_cpu(&check(&["--frontier", "1"]), &mut report, vec![b.clone()]);
        assert!(matches!(stage, Ok(Stage::Then(Backend::Cpu, None))));
        assert_eq!(
            report.gpu_ineligible.expect("the fallback").blockers,
            std::slice::from_ref(&b)
        );
        let refused = to_cpu(
            &check(&["--frontier", "1", "--gpu"]),
            &mut Draft::new(None),
            vec![b],
        );
        assert!(refused.is_err());
    }

    /// A liveness violation the GPU found and the CPU runner retraced reports the GPU
    /// search's counts and seconds, as the check's timings do, with the CPU's lasso
    #[test]
    fn a_retraced_liveness_violation_keeps_the_gpu_search_stats() {
        let gpu = parse_runner(
            false,
            r#"{"init":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":0.25,"status":"liveness_violated","kind":"temporal","property":"StaysLow","lasso":{"stem":2,"cycle":2},"mode":"cuda-liveness"}"#,
            "",
        );
        let cpu = parse_runner(
            false,
            r#"{"init":1,"distinct":4,"generated_all":5,"depth":3,"widest_level":1,"seconds":7.5,"status":"liveness_violated","kind":"temporal","property":"StaysLow","lasso":{"stem":0,"cycle":4},"counterexample":{"stem":[],"cycle":[{"state":1,"action":"Initial predicate","vars":{"x":0},"tla":{"x":"0"}}],"back_to":{"state":1,"action":"Reset","slot":1}}}"#,
            "Error: Temporal property StaysLow was violated.\n",
        );
        let found = Found {
            gpu: Gpu::Cuda,
            level: vec![gpu.verdict.clone()],
            verdict: gpu.verdict.clone(),
            replay: None,
        };
        let (v, _) = found.settle(&cpu).expect("the searches agree");
        let Verdict::LivenessViolated {
            property,
            lasso,
            stats,
        } = v
        else {
            panic!("not a liveness violation: {v:?}")
        };
        assert_eq!(property, "StaysLow");
        assert_eq!(lasso, Some(crate::outcome::Lasso { stem: 0, cycle: 4 }));
        assert_eq!(stats.expect("the counts").search.seconds, 0.25);
    }

    /// A check whose search kernels came from the cache but whose liveness kernels did not
    /// is no cache hit, and its build time counts both
    #[test]
    fn the_cache_hit_and_build_time_cover_the_liveness_kernels() {
        let src = std::fs::read_to_string(
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../model/gen/live_weak.rs"),
        )
        .expect("the model");
        let low = warpspec_lir::lower_model(&src, "live_weak", warpspec_lir::Dialect::Cuda)
            .expect("the lowering");
        let model = Model {
            meta: low.meta,
            cu: low.code,
        };
        let dir = tempfile::tempdir().expect("a cache");
        let cache = warpspec_cachefile::CacheDir::root(dir.path());
        let compiled = || Compiled {
            kernels: warpspec_cuda::compile_direct(&model, &src, "sm_89", Some(&cache))
                .expect("the search's kernels"),
            live: Some(
                warpspec_cuda::live::compile_direct_live(&model, &src, "sm_89", Some(&cache))
                    .expect("the liveness kernels"),
            ),
            cache_dir: Some(dir.path().to_path_buf()),
            library: String::new(),
        };
        assert!(!compiled().hit());
        let warm = compiled();
        assert!(warm.hit());
        let live = warm.live.as_ref().expect("liveness kernels");
        std::fs::remove_file(dir.path().join(format!("{}.ptx", live.key))).expect("drop it");
        let partial = compiled();
        assert!(partial.kernels.cached());
        assert!(!partial.hit());
        let live_s = partial.live.as_ref().expect("liveness kernels").compile_s;
        assert!(live_s > 0.0);
        assert_eq!(partial.build_s(), partial.kernels.compile_s() + live_s);
    }
}
