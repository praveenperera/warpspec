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
//! as it ranks the runner's, and a violation goes to the CPU runner only for its trace.
//! `--simulate` compiles cu/sim.cuh in place of the search's kernels and walks random behaviors
//! on the GPU; the CPU runner walks a failing behavior again alone (`--replay`) for its trace

use std::path::Path;

use serde_json::json;
use warpspec_cuda::search::{Options, SearchError, Searched, SpillConfig};
use warpspec_cuda::sim::{CHUNK, Options as SimOptions, Simulator};
use warpspec_cuda::{CompileError, Model, ModelMeta, Program};
use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};

use crate::backend::{Backend, CudaBuild, DirectPtx, GpuToolchain, NvrtcFallback};
use crate::cache::Cache;
use crate::check::{CheckOptions, describe, note_to};
use crate::eligibility::{Gpu, off_gpu};
use crate::gpu_sim::{self, Ended, Walked};
use crate::outcome::{
    EvalError, OverflowSite, RunnerOutcome, Stop, StopKind, Verdict, level_failures, parse_runner,
};
use crate::report::{CacheInfo, Draft};
use crate::runner::Simulate;

/// The table a search uses when `--slots` leaves it out, as the runner's default
const DEFAULT_SLOTS: u64 = 1 << 27;
/// The frontier a search uses when `--frontier` leaves it out, as the runner's default
const DEFAULT_FRONTIER: u64 = 1 << 24;

/// What the NVRTC search leaves for the rest of a check
pub enum Stage {
    /// The final verdict
    Done(Verdict),
    /// Go on with this backend, the CPU after a search; with what the search found when it
    /// stopped on a violation whose counterexample trace the CPU runner reconstructs
    Then(Backend, Option<Found>),
}

/// The failure the search stopped on, which the CPU runner traces
pub struct Found {
    /// The search's verdict
    pub verdict: Verdict,
    /// Every failure the search's last level raised (`outcome::level_failures`), its verdict
    /// among them: the CPU, in TLC's order, may meet another of them first
    pub level: Vec<Verdict>,
    /// The behavior a simulation found failing, which the CPU runner walks again alone
    /// (`--replay`) rather than searching
    pub replay: Option<u64>,
}

impl Found {
    /// The check's verdict once the CPU runner, rerun for the trace, reported `cpu`, with the
    /// notes that say where the verdict and its trace came from. Both searches are exact, so
    /// the CPU stops on the GPU's failure or, when the GPU's last level failed more than one
    /// way, on whichever of them TLC's order meets first; anything else is a disagreement
    pub fn settle(self, cpu: &RunnerOutcome) -> Result<(Verdict, Vec<String>), Stop> {
        let gpu = Gpu::Cuda.name();
        let run = if self.replay.is_some() {
            "simulation"
        } else {
            "search"
        };
        // the trace is extra: a rerun that stopped before a verdict of the model, out of memory
        // or on a limit of its own, leaves the GPU's verdict standing
        if let Verdict::Stopped(stop) = &cpu.verdict {
            return Ok((
                self.verdict,
                vec![format!(
                    "the {gpu} {run} found the violation; no counterexample trace: the CPU runner, rerun for it, stopped first: {}",
                    stop.message
                )],
            ));
        }
        let same = |v: &Verdict| same_failure(v, &cpu.verdict);
        let (verdict, found) = if same(&self.verdict) {
            // the CPU's, which names the action of an overflow in Next
            (
                cpu.verdict.clone(),
                format!("the {gpu} {run} found the violation"),
            )
        } else if self.level.iter().any(same) {
            (
                cpu.verdict.clone(),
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

/// Whether the CPU runner's verdict `cpu` is the failure `gpu` the search reported: the same,
/// but for the action of an overflow in Next, which only the CPU runner's trace names
fn same_failure(gpu: &Verdict, cpu: &Verdict) -> bool {
    let next = |v: &Verdict| {
        matches!(
            v,
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { .. }))
        )
    };
    (next(gpu) && next(cpu)) || format!("{gpu:?}") == format!("{cpu:?}")
}

/// The lowered model the generator wrote to `cu`, with its metadata beside it as .json; the
/// generator writes them only for a model its GPU eligibility leaves on CUDA
fn load(cu: &Path) -> Result<Model, Stop> {
    let read = |p: &Path| {
        std::fs::read_to_string(p).map_err(|e| {
            Stop::new(
                StopKind::Generation,
                format!("read the CUDA C++ model {}: {e}", p.display()),
            )
        })
    };
    // through `parse`, which reads an older generator's metadata too
    let meta = serde_json::from_str(&read(&cu.with_extension("json"))?)
        .and_then(ModelMeta::parse)
        .map_err(|e| {
            Stop::new(
                StopKind::Generation,
                format!("the CUDA C++ model's metadata: {e}"),
            )
        })?;
    Ok(Model {
        meta,
        cu: read(cu)?,
    })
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
    let model = load(cu)?;
    // the hook for GPU liveness: a model whose PROPERTIES need the liveness pass never gets
    // here (the generator's eligibility sends it to the CPU), so a GPU liveness pass would
    // lift that blocker for CUDA and run after the safety search below
    debug_assert!(!model.meta.live() || opts.generator.skip_liveness);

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
                        nvrtc_instead(opts, report, &tc, fallback, &model, cache, refused)
                    }
                };
            }
        },
        CudaBuild::Oxide(_) => unreachable!("cuda-oxide builds return above"),
    };
    match run(opts, report, &tc, &model, &compiled)? {
        Ok(stage) => Ok(stage),
        Err(unloadable) => match &tc.build {
            CudaBuild::Ptx(DirectPtx::Default(fallback)) => {
                nvrtc_instead(opts, report, &tc, fallback, &model, cache, unloadable)
            }
            _ => to_cpu(opts, report, vec![unloadable]),
        },
    }
}

/// Kernels in hand: what compiled them, and where they are cached
struct Compiled {
    kernels: warpspec_cuda::Kernels,
    cache_dir: Option<std::path::PathBuf>,
    /// The NVRTC library, for the build note, as ` (path, source)`
    library: String,
}

/// Records `c` in the report and, unless the check only builds, searches with its kernels; or
/// the blocker of a driver that cannot load them
fn run(
    opts: &CheckOptions,
    report: &mut Draft,
    tc: &GpuToolchain,
    model: &Model,
    c: &Compiled,
) -> Result<Result<Stage, Blocker>, Stop> {
    report.cache = Some(CacheInfo {
        key: c.kernels.key().to_string(),
        // a check with a lowering always runs the generator, which writes it
        inputs_hit: false,
        hit: c.kernels.cached(),
        dir: c.cache_dir.clone(),
    });
    report.timings.build_s = c.kernels.compile_s();
    if opts.build_only {
        note_to(
            report,
            opts,
            format!(
                "compiled the model's kernels for {} with {}{}{}",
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
        return simulate(opts, plan, model, &c.kernels, report).map(Ok);
    }
    search(opts, report, tc, model, &c.kernels)
}

/// The default backend's way past the direct PTX emitter: NVRTC compiles the model, for the
/// reason `why` (the emitter's refusal, or the driver's of its PTX), and the check searches
/// with that; without NVRTC, or with its kernels refused too, the check goes to the CPU with
/// every reason, the missing NVRTC first so the hint to install it leads
fn nvrtc_instead(
    opts: &CheckOptions,
    report: &mut Draft,
    tc: &GpuToolchain,
    fallback: &NvrtcFallback,
    model: &Model,
    cache: &Cache,
    why: Blocker,
) -> Result<Stage, Stop> {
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
    match run(opts, report, &tc, model, &compiled)? {
        Ok(stage) => Ok(stage),
        Err(b) => to_cpu(opts, report, vec![why, b]),
    }
}

/// The stack the direct PTX emitter runs on
const PTX_STACK: usize = 256 << 20;

/// The model's kernels written as PTX by warpspec-ptx from the generator's Rust model at
/// `rs`, cached under `ptx/`, apart from NVRTC's; or the blocker that sends the check to the
/// CPU
fn compile_ptx(
    opts: &CheckOptions,
    tc: &GpuToolchain,
    rs: &Path,
    model: &Model,
    cache: &Cache,
) -> Result<Result<Compiled, Blocker>, Stop> {
    let cache_dir = (!opts.no_cache).then(|| cache.root.join("ptx"));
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
                warpspec_cuda::compile_direct(model, &src, &tc.arch, cache_dir.as_deref())
            })
            .map(|h| h.join())
    });
    match compiled {
        Ok(Ok(Ok(kernels))) => Ok(Ok(Compiled {
            kernels,
            cache_dir,
            library: String::new(),
        })),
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
    let cache_dir = (!opts.no_cache).then(|| cache.root.join("cuda"));
    if opts.progress {
        eprintln!("warpspec: compiling the model for {} with NVRTC", tc.arch);
    }
    let library = format!("{}, {}", nvrtc.path, nvrtc.source.name());
    let program = match opts.simulate {
        Some(_) => Program::Simulate,
        None => Program::Search,
    };
    let kernels = match warpspec_cuda::compile_program(
        nvrtc,
        model,
        program,
        &tc.arch,
        cache_dir.as_deref(),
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
            // only the search has kernels the direct PTX emitter writes
            let hint = if opts.simulate.is_some() {
                "simulate on the CPU (--cpu), or on Linux, whose NVRTC has 128-bit integers"
            } else {
                "unset WARPSPEC_CUDA_BACKEND to write the kernels as PTX, which holds 128-bit integers as pairs of 64-bit registers on sm_70 and newer"
            };
            let b = Blocker::new(
                Kind::WideInteger { bits, limit },
                format!("{e} ({library})"),
                hint,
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
    Ok(Ok(Compiled {
        kernels,
        cache_dir,
        library: format!(" ({library})"),
    }))
}

/// Searches with `kernels`, and hands a violation to the CPU runner for its trace; or the
/// blocker of a driver that cannot load them, which the caller may answer with other kernels
fn search(
    opts: &CheckOptions,
    report: &mut Draft,
    tc: &GpuToolchain,
    model: &Model,
    kernels: &warpspec_cuda::Kernels,
) -> Result<Result<Stage, Blocker>, Stop> {
    let search_opts = options(opts)?;
    let ran = match warpspec_cuda::search::run(kernels, &search_opts) {
        Ok(s) => Ran::of(&model.meta, tc, &search_opts, s),
        Err(SearchError::Device(e)) => {
            let b = Blocker::new(
                Kind::Device,
                format!("the CUDA driver cannot run the search: {e}"),
                "install or update the NVIDIA driver so `nvidia-smi` lists the GPU",
            );
            return to_cpu(opts, report, vec![b]).map(Ok);
        }
        Err(SearchError::Load(e)) => {
            let b = Blocker::new(
                Kind::KernelCompile,
                format!("the CUDA driver could not load the model's kernels: {e}"),
                format!(
                    "set WARPSPEC_ARCH to this GPU's architecture if it is not {}, or update the NVIDIA driver to one that supports {}'s PTX",
                    tc.arch,
                    kernels.compiler()
                ),
            )
            .about(SubjectKind::Env, "WARPSPEC_ARCH");
            return Ok(Err(b));
        }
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
        },
    };
    report.timings.run_s = ran.seconds;
    let parsed = parse_runner(ran.success, &ran.stdout, &ran.stderr);
    if let Some(stats) = parsed.verdict.stats() {
        report.timings.search_s = stats.search.seconds;
    }
    report.runner_log = parsed.log;
    report.runner = parsed.raw;
    let violation = matches!(
        parsed.verdict,
        Verdict::Violated { .. }
            | Verdict::Deadlock
            | Verdict::Error(EvalError::Invariant(_) | EvalError::EncodingOverflow(_))
    );
    Ok(Ok(if violation && !opts.no_trace {
        Stage::Then(
            Backend::Cpu,
            Some(Found {
                level: level_failures(&ran.stderr),
                verdict: parsed.verdict,
                replay: None,
            }),
        )
    } else {
        Stage::Done(parsed.verdict)
    }))
}

/// A `--simulate` check on CUDA: the random walks of cu/sim.cuh, whose verdict and counts the
/// check reports; a failing behavior goes to the CPU runner, which walks it again alone for its
/// counterexample. A device or driver the walks cannot use goes to the CPU under the auto
/// choice, as for the search
fn simulate(
    opts: &CheckOptions,
    plan: &Simulate,
    model: &Model,
    kernels: &warpspec_cuda::Kernels,
    report: &mut Draft,
) -> Result<Stage, Stop> {
    if let Some(b) = gpu_sim::liveness(opts, &model.meta) {
        return to_cpu(opts, report, vec![b]);
    }
    let sim = match Simulator::open(kernels) {
        Ok(s) => s,
        Err(e) => return sim_off_gpu(opts, report, e),
    };
    // the runner's own words, which parse to the same stop
    if model.meta.init_states() == 0 {
        let msg = "Error: no initial state satisfies Init and the CONSTRAINT, so --simulate has no behavior to walk";
        return Ok(Stage::Done(parse_runner(false, "", msg).verdict));
    }
    let start = std::time::Instant::now();
    let o = SimOptions {
        traces: plan.traces,
        depth: plan.depth,
        seed: plan.seed,
        deadlock: gpu_sim::deadlock(opts, &model.meta),
        chunk: CHUNK,
    };
    // TLC checks every initial state before it walks from any
    let codes = match sim.init_codes() {
        Ok(c) => c,
        Err(e) => return sim_off_gpu(opts, report, e),
    };
    let device = format!("{} ({})", sim.device(), kernels.arch());
    let (walked, ended, seconds, extra) = match gpu_sim::init_failure(&codes) {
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
        match behavior.filter(|_| ran.cause.is_some() && !opts.no_trace) {
            Some(b) => Stage::Then(
                Backend::Cpu,
                Some(Found {
                    level: vec![parsed.verdict.clone()],
                    verdict: parsed.verdict,
                    replay: Some(b),
                }),
            ),
            None => Stage::Done(parsed.verdict),
        },
    )
}

/// The search's options from the check's flags, with the runner's defaults
fn options(opts: &CheckOptions) -> Result<Options, Stop> {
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
    Ok(Options {
        slots: opts.slots.unwrap_or(DEFAULT_SLOTS),
        frontier: opts.frontier.unwrap_or(DEFAULT_FRONTIER),
        compact: opts.compact,
        spill,
        threads: opts.threads.count(),
        levels: false,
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
struct Ran {
    success: bool,
    /// The JSON summary line, when the search finished
    stdout: String,
    /// `Error: checker error: ...` when it stopped
    stderr: String,
    seconds: f64,
}

impl Ran {
    fn of(meta: &ModelMeta, tc: &GpuToolchain, o: &Options, s: Searched) -> Self {
        let seconds = s.setup_s + s.seconds;
        if let Some(stop) = s.stop {
            return Self {
                success: false,
                stdout: String::new(),
                stderr: format!("Error: {}", meta.stop_message(&stop)),
                seconds,
            };
        }
        let t = s.totals;
        let secs = s.seconds.max(1e-9);
        let mut extra = s.extra;
        extra["device"] = json!(format!("{} ({})", s.device, tc.arch));
        extra["slots"] = json!(o.slots);
        extra["frontier"] = json!(o.frontier);
        extra["setup_s"] = json!(s.setup_s);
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
    fn a_rerun_that_stops_first_keeps_the_gpu_verdict() {
        let overflow = Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
            action: None,
        }));
        let gpu = Found {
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
                    action: None
                }))
            ),
            "{v:?}"
        );
        assert_eq!(v.exit_code(), 75);
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert!(
            notes[0]
                .contains("no counterexample trace: the CPU runner, rerun for it, stopped first: ")
                && notes[0].contains("memory allocation"),
            "{notes:?}"
        );
    }

    #[test]
    fn an_overflow_in_next_takes_the_action_the_cpu_trace_names() {
        let overflow = |action: Option<&str>| {
            Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next {
                action: action.map(String::from),
            }))
        };
        let gpu = Found {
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
}
