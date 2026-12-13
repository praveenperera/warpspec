//! `warpspec check`: generate, compile (cached) and run, collecting everything into a report

use std::num::{NonZeroU32, NonZeroUsize};
use std::path::{Path, PathBuf};
use std::time::Instant;

use warpspec_lir::Dialect;
use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};

use crate::alias::AliasRun;
use crate::backend::{Backend, BackendChoice, GpuSetup};
use crate::cache::{self, Cache};
use crate::cpu_backend::{CpuBackend, CpuBackendChoice};
use crate::download;
use crate::eligibility::{self, Gpu};
use crate::generator::{self, GenFlags, Generated};
use crate::nvrtc_install;
use crate::outcome::{Diagnostics, Failure, Stop, StopKind, Verdict, parse_runner};
use crate::postcondition::PostRun;
use crate::report::{CacheInfo, Draft, Mode, Report, Simulation};
use crate::runner::{self, BuildError, BuildPlan, Exe, RunPlan, Search, Simulate};
use crate::runtime;
use crate::zero_rustc;

/// `--threads`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Threads {
    Auto,
    Fixed(NonZeroUsize),
}

impl Threads {
    pub fn count(self) -> usize {
        match self {
            Self::Fixed(n) => n.get(),
            Self::Auto => std::thread::available_parallelism().map_or(1, NonZeroUsize::get),
        }
    }
}

pub fn parse_threads(s: &str) -> Result<Threads, String> {
    if s == "auto" {
        return Ok(Threads::Auto);
    }
    s.parse::<NonZeroUsize>()
        .map(Threads::Fixed)
        .map_err(|_| format!("expected a positive thread count or `auto`, not {s:?}"))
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

/// `--simulate`'s optional value, TLC's `-simulate` arguments: `num=N` behaviors
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SimulateArg {
    pub num: Option<u64>,
}

/// `--simulate[=num=N]`: TLC's comma-separated `-simulate` arguments, of which warpspec takes
/// `num`; TLC's `file`, `stats` and `sched` write traces or pick actions in ways it does not
pub fn parse_simulate(s: &str) -> Result<SimulateArg, String> {
    let mut arg = SimulateArg::default();
    for part in s.split(',').filter(|p| !p.is_empty()) {
        match part.split_once('=') {
            Some(("num", n)) => arg.num = Some(parse_count(n)?),
            Some((k @ ("file" | "stats" | "sched"), _)) => {
                return Err(format!(
                    "TLC's -simulate {k}= is not supported; warpspec takes num=N (or --num-traces N)"
                ));
            }
            _ => {
                return Err(format!(
                    "expected num=N, as TLC's -simulate num=N, not {part:?}"
                ));
            }
        }
    }
    Ok(arg)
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
    pub threads: Threads,
    pub slots: Option<u64>,
    pub compact: Option<u64>,
    /// GPU frontier buffer capacity in states; the runner's default when `None`
    pub frontier: Option<u64>,
    /// `--spill`, which needs `compact`
    pub spill: Option<runner::Spill>,
    /// `--checkpoint` and `--recover`, which run on the CPU
    pub checkpoint: Option<runner::Checkpoint>,
    pub generator: GenFlags,
    /// `--dfid`: search depth first to behaviors of at most this many states
    pub dfid: Option<NonZeroU32>,
    /// Report no deadlock whatever the cfg says, a runner flag that keeps the cache key
    pub no_deadlock: bool,
    pub no_trace: bool,
    pub trace_limit: Option<u64>,
    /// `--continue`: search on past every failure and report them all
    pub continue_search: bool,
    pub cache_dir: Option<PathBuf>,
    pub no_cache: bool,
    /// Compile and cache the runner without running it
    pub build_only: bool,
    /// `--install-nvrtc`: download NVRTC from NVIDIA, when none is found, without asking
    pub install_nvrtc: bool,
    /// Progress lines on stderr
    pub progress: bool,
    pub diagnostics: runner::Diagnostics,
}

/// The spec and cfg, absolute and checked to exist
#[derive(Clone, Debug)]
pub struct Inputs {
    pub spec: PathBuf,
    pub cfg: PathBuf,
}

impl Inputs {
    /// `cfg`, or the .cfg named like the spec beside it
    pub fn resolve(spec: &Path, cfg: Option<&Path>) -> Result<Self, Stop> {
        let usage = |m: String| Stop::new(StopKind::Usage, m);
        if !spec.is_file() {
            return Err(usage(format!("spec {} not found", spec.display())));
        }
        if spec.extension().is_none_or(|e| e != "tla") {
            return Err(usage(format!("spec {} is not a .tla file", spec.display())));
        }
        let spec =
            std::path::absolute(spec).map_err(|e| usage(format!("{}: {e}", spec.display())))?;
        let cfg = match cfg {
            Some(c) if c.is_file() => c.to_path_buf(),
            Some(c) => return Err(usage(format!("config {} not found", c.display()))),
            None => {
                let c = spec.with_extension("cfg");
                if !c.is_file() {
                    return Err(usage(format!(
                        "no config given and {} does not exist",
                        c.display()
                    ))
                    .with_hint("pass the .cfg as the second argument"));
                }
                c
            }
        };
        let cfg =
            std::path::absolute(&cfg).map_err(|e| usage(format!("{}: {e}", cfg.display())))?;
        Ok(Self { spec, cfg })
    }
}

/// Runs a whole check; every failure ends up as the report's verdict
pub fn run(opts: CheckOptions) -> Report {
    let start = Instant::now();
    let mut draft = Draft::new(Some(&opts.spec));
    draft.mode = match (opts.simulate, opts.dfid) {
        (Some(_), _) => Mode::Simulate,
        (None, Some(_)) => Mode::Dfid,
        (None, None) => Mode::Exhaustive,
    };
    let mut after = AfterRun::default();
    let mut verdict = run_into(&opts, &mut draft, &mut after).unwrap_or_else(Verdict::Stopped);
    // every backend's run is in the draft by now, so one pass evaluates the POSTCONDITIONs,
    // over the counterexample's variables before the ALIAS rewrites them
    if let Some(p) = &after.post {
        crate::postcondition::apply(p, &mut draft, &mut verdict);
    }
    if let Some(a) = &after.alias {
        crate::alias::apply(a, &mut draft, &mut verdict);
    }
    draft.timings.total_s = start.elapsed().as_secs_f64();
    Report { draft, verdict }
}

/// What evaluates the cfg's ALIAS and POSTCONDITIONs once a check ended, whatever ran it
#[derive(Default)]
struct AfterRun {
    alias: Option<AliasRun>,
    post: Option<PostRun>,
}

/// Runs the check into `report`, setting `after` from what the cfg names to evaluate after it
fn run_into(
    opts: &CheckOptions,
    report: &mut Draft,
    after: &mut AfterRun,
) -> Result<Verdict, Stop> {
    let usage = |m: String| Stop::new(StopKind::Usage, m);
    report.simulation = opts.simulate.map(|plan| Simulation { plan, run: None });
    let inputs = Inputs::resolve(&opts.spec, opts.cfg.as_deref())?;
    report.spec = Some(inputs.spec.clone());
    report.cfg = Some(inputs.cfg.clone());
    if let Some(dir) = opts.generator.libs.iter().find(|d| !d.is_dir()) {
        return Err(usage(format!("--lib {} is not a directory", dir.display())));
    }
    let gen_bin = generator::locate()?;
    let cache = Cache::locate(opts.cache_dir.as_deref()).map_err(|e| usage(format!("{e:#}")))?;
    let bundled =
        runtime::bundled(&cache).map_err(|e| Stop::new(StopKind::Build, format!("{e:#}")))?;
    after.alias = crate::alias::configured(&inputs.cfg).map(|name| AliasRun {
        name,
        gen_bin: gen_bin.clone(),
        spec: inputs.spec.clone(),
        cfg: inputs.cfg.clone(),
        flags: opts.generator.clone(),
        bundled: bundled.modules_dir(),
        cache: cache.clone(),
    });
    after.post = crate::postcondition::configured(&inputs.cfg).then(|| PostRun {
        gen_bin: gen_bin.clone(),
        spec: inputs.spec.clone(),
        cfg: inputs.cfg.clone(),
        flags: opts.generator.clone(),
        bundled: bundled.modules_dir(),
        cache: cache.clone(),
        no_deadlock: opts.no_deadlock,
    });

    report.continue_search = opts.continue_search;
    diagnostics_conflict(opts)?;
    let plan = GenPlan {
        gen_bin,
        inputs: inputs.clone(),
        flags: opts.generator.clone(),
        modules: bundled.modules_dir(),
        cache: cache.clone(),
        no_cache: opts.no_cache,
    };
    // the default backend probes for a GPU, and falls back to the CPU on a machine without a
    // usable one; the CPU's generation runs beside the probe, and is dropped when a GPU is
    // found
    let mut speculative = None;
    // checkpoints save the CPU search, so the default backend is the CPU's
    let choice = match (backend_choice(opts, report)?, &opts.checkpoint) {
        (BackendChoice::Auto, Some(_)) => BackendChoice::Cpu,
        (b, _) => b,
    };
    if choice == BackendChoice::Auto && opts.cpu_backend.wants_lowering() {
        let plan = plan.clone();
        let cancel = crate::proc::Cancel::default();
        let stop = cancel.clone();
        speculative = Some(Speculative {
            run: Some(std::thread::spawn(move || {
                generate_for(&plan, &Backend::Cpu, true, Some(&stop))
            })),
            cancel,
        });
    }
    let setup = GpuSetup {
        cache_root: &cache.root,
        nvrtc: nvrtc_consent(
            opts,
            std::env::var("WARPSPEC_INSTALL_NVRTC").ok().as_deref(),
            download::interactive(),
        ),
        progress: opts.progress,
        simulate: opts.simulate.is_some(),
    };
    let backend = match Backend::resolve(choice, setup) {
        Ok(b) => b,
        Err((gpu, missing)) => {
            eligibility::off_gpu(opts, report, gpu, vec![missing])?;
            Backend::Cpu
        }
    };
    let backend = eligibility::unless_unsupported(opts, report, backend)?;
    if matches!(backend, Backend::Cpu) && opts.frontier.is_some() {
        // only the auto choice gets here: clap refuses --frontier with --cpu
        let n = "--frontier sizes the GPU frontier; the CPU run ignores it".to_string();
        if opts.progress {
            eprintln!("warpspec: note: {n}");
        }
        report.notes.push(n);
    }
    describe(report, opts, &backend);
    if opts.dfid.is_some() && matches!(opts.threads, Threads::Fixed(n) if n.get() > 1) {
        note_to(
            report,
            opts,
            "--dfid searches on one thread, as TLC's -dfid does; --threads is ignored".to_string(),
        );
    }

    // a CPU check lowers the model for the zero-rustc backends unless rustc is asked for
    let zero = matches!(backend, Backend::Cpu) && opts.cpu_backend.wants_lowering();
    // the CPU's generation beside the probe is this check's when the probe fell back to it
    let mut ready = None;
    // one a GPU check stops, if it had already finished
    let mut earlier = None;
    if let Some(s) = speculative.as_mut()
        && let Some(t) = s.run.take()
    {
        if zero {
            ready = Some(t);
        } else {
            // a GPU check stops the CPU's generator now rather than waiting out its run
            let finished = t.is_finished();
            s.cancel.cancel();
            let run = t.join();
            if finished {
                earlier = run.ok().and_then(Result::ok);
            }
        }
    }
    drop(speculative);
    // a finished run already printed and wrote what the constants print and write, so this
    // check's run does neither again and reads the files as that one found them; the earlier
    // run's scratch space, which holds that record, lives until the check ends
    let replayed = earlier
        .as_ref()
        .filter(|e: &&Generation| !e.generated.effects.is_empty());
    let earlier_prints = replayed.map(|e| e.generated.prints.clone());
    let plan = match replayed {
        Some(e) => GenPlan {
            flags: GenFlags {
                no_effects: true,
                io_replay: e.generated.io_record.clone(),
                ..plan.flags.clone()
            },
            ..plan
        },
        None => plan,
    };
    let generation = match ready {
        Some(t) => t
            .join()
            .unwrap_or_else(|_| generate_for(&plan, &backend, zero, None)),
        None => generate_for(&plan, &backend, zero, None),
    };
    let Generation {
        files,
        generated,
        model_src,
        inputs_hit,
    } = match generation {
        Ok(g) => g,
        // TLC prints what came before the ASSUME it stops on
        Err(f) => {
            report.prints = earlier_prints.unwrap_or(f.prints);
            return Ok(*f.verdict);
        }
    };
    report.timings.generate_s = generated.seconds;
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
        if opts.progress {
            eprintln!("warpspec: note: {n}");
        }
        report.notes.push(n.clone());
    }
    report.prints = earlier_prints.unwrap_or_else(|| generated.prints.clone());
    for a in &generated.unchecked_assumptions {
        if opts.progress {
            eprintln!("warpspec: note: {a}");
        }
    }
    report.unchecked_assumptions = generated.unchecked_assumptions.clone();

    // what keeps the model off its GPU (liveness PROPERTIES, what the lowering refused) sends
    // it to the CPU before anything is built for the GPU
    let backend = match backend.gpu() {
        Some(gpu) => {
            let blockers = generated
                .gpu_blockers
                .clone()
                .expect("a GPU check's generation, run or recorded, holds its blockers");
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
    let backend = match crate::metal::stage(opts, &files.msl, report, backend)? {
        crate::metal::Stage::Done(v) => return Ok(v),
        crate::metal::Stage::Then(b) => b,
    };
    let (backend, cuda_found) =
        match crate::cuda::stage(opts, &files.cu, &model_src, report, backend, &cache)? {
            crate::cuda::Stage::Done(v) => return Ok(v),
            crate::cuda::Stage::Then(b, f) => (b, f),
        };

    // cuda-oxide's refusal of the kernels is the GPU's limit, so the CPU runner builds instead
    let mut backend = backend;
    // why a CPU check builds the rustc runner, for the error when there is no cargo
    let mut why_rustc = match opts.cpu_backend {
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
        let key = model_key(&arch, &generated.digest);
        let model_dir = if opts.no_cache {
            files.scratch.path().to_path_buf()
        } else {
            cache.model_dir(&key)
        };
        if !opts.no_cache
            && let Err(stop) = store_model(&model_dir, &model_src, &inputs)
        {
            return without_trace(opts, report, cuda_found.as_ref(), stop, "");
        }

        // a GPU simulation's replay runs one behavior with the drivers any CPU runner holds,
        // so it needs no cargo either
        if matches!(backend, Backend::Cpu)
            && opts.cpu_backend.wants_lowering()
            && cuda_found.as_ref().is_none_or(|f| f.replay.is_some())
        {
            let stage = if zero {
                zero_rustc_stage(opts, report, &cache, &generated, &files.c_lib, &model_dir)
            } else {
                // a GPU check handed the model to the CPU, so its generation lowered it for
                // the GPU only: lower it for the zero-rustc backends now
                let dir = files.scratch.path().join("zero");
                let zfiles = zero_rustc::ModelFiles::in_dir(&dir);
                match lower_for_cpu(&plan, &zfiles, &generated) {
                    Ok(g) => zero_rustc_stage(opts, report, &cache, &g, &zfiles, &model_dir),
                    Err(why) => zero_unavailable(opts, report, why),
                }
            };
            let stage = match stage {
                Ok(s) => s,
                Err(stop) => {
                    return without_trace(opts, report, cuda_found.as_ref(), stop, "");
                }
            };
            match stage {
                ZeroStage::Run(p) => break (p, key, model_dir),
                ZeroStage::Rustc(why) => why_rustc = why,
            }
        }

        let gpu = match &backend {
            Backend::Gpu(tc) => Some(tc),
            _ => None,
        };
        let built = runner::ensure(&BuildPlan {
            cache: &cache,
            model_dir: &model_dir,
            gpu,
            progress: opts.progress,
        });
        let cpu = matches!(backend, Backend::Cpu).then_some(CpuBackend::Rustc);
        match (built, &cuda_found) {
            (Ok(b), _) => {
                let p = Prepared {
                    exe: Exe::Built(b.path),
                    cached: b.cached,
                    build_seconds: b.build_seconds,
                    cpu,
                };
                break (p, key, model_dir);
            }
            (Err(BuildError::NoCargo), found) => {
                return without_trace(opts, report, found.as_ref(), no_cargo(&why_rustc), "");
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
                );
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

    if opts.build_only {
        return Ok(Verdict::Built);
    }

    let mut plan = run_plan(opts, gpu);
    // the cache is on a disk the user chose for builds, where /tmp may be memory
    if let Search::Bfs(b) = &mut plan.search {
        b.auto_spill_dir = Some(cache.root.join("spill"));
    }
    // a GPU simulation's failing behavior, walked again alone for its trace
    if let (Search::Simulate(sim), Some(behavior)) =
        (&plan.search, cuda_found.as_ref().and_then(|f| f.replay))
    {
        plan.search = Search::Replay {
            sim: *sim,
            behavior,
        };
        plan.threads = 1;
    }
    let output = match runner::run(&built.exe, &plan) {
        Ok(o) => o,
        Err(e) => {
            return without_trace(
                opts,
                report,
                cuda_found.as_ref(),
                e,
                "the CPU runner that reconstructs it did not run: ",
            );
        }
    };
    let mut parsed = parse_runner(output.success, &output.stdout, &output.stderr);
    if opts.continue_search {
        continued(report, opts, &mut parsed.verdict);
    }
    // a CUDA check reran the CPU runner for the trace, and keeps the GPU search's log
    let settled = cuda_found.map(|f| f.settle(&parsed)).transpose()?;
    report.trace = parsed.trace;
    report.lasso_trace = parsed.lasso_trace;
    report.trace_text = parsed.trace_text;
    if let Some((verdict, notes)) = settled {
        for n in notes {
            note_to(report, opts, n);
        }
        return Ok(verdict);
    }
    report.timings.run_s = output.seconds;
    if let Some(stats) = parsed.verdict.stats() {
        report.timings.search_s = stats.search.seconds;
    }
    if let (Some(sim), Some(run)) = (report.simulation.as_mut(), parsed.simulation) {
        report.timings.search_s = run.seconds;
        sim.run = Some(run);
    }
    report.runner_log = parsed.log;
    report.runner = parsed.raw;
    report.diagnostics = Diagnostics::parse(report.runner.as_ref());
    Ok(parsed.verdict)
}

/// What generating the model reads, owned so that the CPU's generation can run on a thread
/// beside the GPU probe
#[derive(Clone)]
struct GenPlan {
    gen_bin: PathBuf,
    inputs: Inputs,
    flags: GenFlags,
    /// The bundled modules, the generator's last `--lib`
    modules: PathBuf,
    cache: Cache,
    no_cache: bool,
}

/// One generation's scratch space, removed with it, and the files the generator writes there
struct GenFiles {
    scratch: cache::Scratch,
    out: PathBuf,
    msl: PathBuf,
    cu: PathBuf,
    c_lib: zero_rustc::ModelFiles,
    eligible: PathBuf,
}

/// A model generated for a backend, by the generator or recorded from an earlier run
struct Generation {
    files: GenFiles,
    generated: Generated,
    /// The model the cache stores for each runner it builds: the generator's output, or the
    /// copy a recorded generation found
    model_src: PathBuf,
    /// A recorded generation stood in for the generator
    inputs_hit: bool,
}

/// The CPU's generation running beside the GPU probe. Dropped unused, it kills the generator
/// and joins the thread, so its scratch space is gone and no generator outlives the choice
struct Speculative {
    run: Option<std::thread::JoinHandle<Result<Generation, generator::Failed>>>,
    cancel: crate::proc::Cancel,
}

impl Drop for Speculative {
    fn drop(&mut self) {
        if let Some(t) = self.run.take() {
            self.cancel.cancel();
            let _ = t.join();
        }
    }
}

/// The model for `backend`, lowered for the zero-rustc backends when `zero`: a recorded
/// generation whose model is still cached stands in for the generator when the inputs are
/// unchanged; otherwise the generator writes into scratch space and the cache is keyed on
/// what came out, which covers every module and flag it read. A generator failure is the
/// check's verdict
fn generate_for(
    plan: &GenPlan,
    backend: &Backend,
    zero: bool,
    cancel: Option<&crate::proc::Cancel>,
) -> Result<Generation, generator::Failed> {
    let cache = &plan.cache;
    let scratch = cache.scratch("gen").map_err(|e| {
        generator::Failed::from(Verdict::from(Stop::new(StopKind::Usage, format!("{e:#}"))))
    })?;
    let files = GenFiles {
        out: scratch.path().join("model.rs"),
        msl: scratch.path().join("model.metal"),
        cu: scratch.path().join("model.cu"),
        c_lib: zero_rustc::ModelFiles::in_dir(scratch.path()),
        eligible: scratch.path().join("gpu.json"),
        scratch,
    };
    // a check that lowers the model reads the lowering, which only a generator run writes
    let lowering = match backend {
        _ if backend.is_metal() => Some((Dialect::Msl, files.msl.as_path())),
        Backend::Gpu(tc) if tc.oxide().is_none() => Some((Dialect::Cuda, files.cu.as_path())),
        Backend::Cpu if zero => Some((Dialect::C, files.c_lib.c.as_path())),
        _ => None,
    };
    let input_key = || {
        generator::input_key(
            &plan.gen_bin,
            &plan.inputs.spec,
            &plan.inputs.cfg,
            &plan.flags,
            &plan.modules,
            zero.then_some(Dialect::C),
        )
    };
    // the GPU lowerings are read from scratch space, so only the CPU's is recorded
    let before = (!plan.no_cache && (lowering.is_none() || zero))
        .then(input_key)
        .flatten();
    // the generator's digest names the record: remembered (or hashed now where the platform
    // remembers none), or, the first time this cache meets the generator, hashed on a thread
    // while the generator runs, since nothing can be recorded under a digest not yet known
    let known_digest = before
        .as_ref()
        .and_then(|_| cache.known_exe_digest(&plan.gen_bin));
    let digest_task = (before.is_some() && known_digest.is_none()).then(|| {
        let (cache, bin) = (cache.clone(), plan.gen_bin.clone());
        std::thread::spawn(move || cache.exe_digest(&bin))
    });
    let recorded = before
        .as_ref()
        .zip(known_digest.as_deref())
        .and_then(|(k, d)| cache.recorded(&k.key(d)))
        .and_then(|g| {
            let dir = cache.model_dir(&model_key(&recorded_arch(backend, &g)?, &g.digest));
            let model = dir.join("model.rs");
            // a lowering the record says succeeded must be in the model's directory
            let lowered = |hash: &str| zero_rustc::ModelFiles::cached(&dir, hash).holds(hash);
            let usable = model.is_file()
                && (!zero
                    || g.gpu_blockers.as_ref().is_some_and(|b| {
                        !b.is_empty() || g.lowered.as_deref().is_some_and(lowered)
                    }));
            usable.then_some((g, model))
        });
    if let Some((generated, model_src)) = recorded {
        return Ok(Generation {
            files,
            generated,
            model_src,
            inputs_hit: true,
        });
    }
    // what the constants' files held before this run wrote them stays in the scratch
    // directory, for a second run that lowers the model for the CPU
    let flags = GenFlags {
        io_record: Some(files.scratch.path().join("io.json")),
        ..plan.flags.clone()
    };
    let generated = generator::generate(
        &plan.gen_bin,
        &plan.inputs.spec,
        &plan.inputs.cfg,
        &files.out,
        (backend.gpu().is_some() || zero).then_some(files.eligible.as_path()),
        lowering,
        &flags,
        &plan.modules,
        cancel,
    )?;
    // the record only saves the next check the generator run, so failing to write it fails
    // nothing. Inputs that changed while the generator ran may not be what it read, so the
    // key must still match afterwards
    // a generation that read the environment or a file, printed or wrote one must run again
    // on the next check, as TLC does all of that each time it starts
    if let Some(k) = &before
        && generated.effects.is_empty()
        && let Some(digest) = known_digest.or_else(|| digest_task?.join().ok().flatten())
        && input_key().as_ref() == Some(k)
    {
        let _ = cache.record(&k.key(&digest), &generated);
    }
    Ok(Generation {
        model_src: files.out.clone(),
        files,
        generated,
        inputs_hit: false,
    })
}

/// What runs the check, and what building it took
struct Prepared {
    exe: Exe,
    cached: bool,
    build_seconds: f64,
    /// The CPU backend, for a CPU check
    cpu: Option<CpuBackend>,
}

/// Where a CPU check that lowered its model for the zero-rustc backends goes
enum ZeroStage {
    Run(Prepared),
    /// To the rustc runner, for this reason
    Rustc(String),
}

/// The error for a rustc runner that cannot be built for want of cargo, saying why the
/// zero-rustc backends did not run the model
fn no_cargo(why: &str) -> Stop {
    Stop::new(
        StopKind::Build,
        format!(
            "this check needs the rustc runner, and cargo is not on PATH to compile it: {why}"
        ),
    )
    .with_hint(
        "install Rust from https://rustup.rs, or change the spec or flags so the zero-rustc CPU backends can check it (see the reason above)",
    )
}

/// The C lowering of a model a GPU check handed to the CPU, from a second generator run into
/// `files`; the generation, or why there is none
fn lower_for_cpu(
    plan: &GenPlan,
    files: &zero_rustc::ModelFiles,
    first: &Generated,
) -> Result<Generated, String> {
    let dir = files.lowering_dir();
    std::fs::create_dir_all(dir).map_err(|e| format!("create {}: {e}", dir.display()))?;
    // the first run already wrote and printed what the constants write and print, and this
    // one reads the files as that one, or the one it replayed, found them
    let flags = GenFlags {
        no_effects: true,
        io_replay: first
            .io_record
            .clone()
            .or_else(|| plan.flags.io_replay.clone()),
        ..plan.flags.clone()
    };
    let g = generator::generate(
        &plan.gen_bin,
        &plan.inputs.spec,
        &plan.inputs.cfg,
        &files.rust,
        Some(&dir.join("gpu.json")),
        Some((Dialect::C, &files.c)),
        &flags,
        &plan.modules,
        None,
    )
    .map_err(|f| {
        format!(
            "the generator could not lower the model to C: {}",
            crate::report::describe(&f.verdict)
        )
    })?;
    // the lowering must be of the model the cache holds
    if g.digest != first.digest {
        return Err("the generator wrote another model when asked for its C lowering".to_string());
    }
    Ok(g)
}

/// A CPU check the zero-rustc backends cannot take for reason `why`: an explicit
/// `--cpu-backend jit` or `c` stops, `auto` goes to the rustc runner with a note
fn zero_unavailable(
    opts: &CheckOptions,
    report: &mut Draft,
    why: String,
) -> Result<ZeroStage, Stop> {
    match opts.cpu_backend {
        CpuBackendChoice::Jit | CpuBackendChoice::C => Err(Stop::new(StopKind::Build, why)
            .with_hint("--cpu-backend rustc checks it with the rustc runner")),
        _ => {
            note_to(
                report,
                opts,
                format!("{why}; checking it with the rustc runner"),
            );
            Ok(ZeroStage::Rustc(why))
        }
    }
}

/// The zero-rustc runner for a CPU check whose model the generator lowered to C: Cranelift
/// in the runner process, else a C compiler's model library. A model they cannot run goes to
/// the rustc runner under `auto`, and stops the check under an explicit `--cpu-backend`
fn zero_rustc_stage(
    opts: &CheckOptions,
    report: &mut Draft,
    cache: &Cache,
    generated: &Generated,
    lowered: &zero_rustc::ModelFiles,
    model_dir: &Path,
) -> Result<ZeroStage, Stop> {
    let choice = opts.cpu_backend;
    let explicit = matches!(choice, CpuBackendChoice::Jit | CpuBackendChoice::C);
    let flag = |c: CpuBackendChoice| match c {
        CpuBackendChoice::Jit => "--cpu-backend jit",
        CpuBackendChoice::C => "--cpu-backend c",
        _ => "--cpu-backend auto",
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
            "the zero-rustc CPU backends cannot lower this model: {}",
            reasons.join("; ")
        );
        if explicit {
            return Err(
                Stop::new(StopKind::Usage, format!("{}: {why}", flag(choice))).with_hint(format!(
                    "{}; or drop {} to check it with the rustc runner",
                    hints.join("; "),
                    flag(choice)
                )),
            );
        }
        note_to(
            report,
            opts,
            format!(
                "{why}; checking it with the rustc runner (--cpu-backend rustc skips this note)"
            ),
        );
        return Ok(ZeroStage::Rustc(format!("{why} ({})", hints.join("; "))));
    }

    let build = |what: String| Stop::new(StopKind::Build, what);
    let Some(hash) = generated.lowered.as_deref() else {
        return zero_unavailable(
            opts,
            report,
            "the generator reported no blockers but wrote no C lowering".to_string(),
        );
    };
    let files = zero_rustc::ModelFiles::cached(model_dir, hash);
    // a lowering this run wrote goes under its hash, beside the model, in place of any pair
    // there that is not that lowering; a recorded one is there already
    if !files.holds(hash) {
        std::fs::create_dir_all(files.lowering_dir())
            .map_err(|e| build(format!("create {}: {e}", files.lowering_dir().display())))?;
        // the IR, which the lowering's hash covers when the generator wrote one, goes first:
        // the C and its description in place say the lowering is whole
        if lowered.lir.is_file() {
            cache::copy_atomic(&lowered.lir, &files.lir).map_err(|e| build(format!("{e:#}")))?;
        } else {
            // a lowering without IR leaves none of an earlier one's for the JIT to read
            match std::fs::remove_file(&files.lir) {
                Err(e) if e.kind() != std::io::ErrorKind::NotFound => {
                    return Err(build(format!("remove {}: {e}", files.lir.display())));
                }
                _ => {}
            }
        }
        for (from, to) in [
            (&lowered.c, &files.c),
            (&lowered.description, &files.description),
        ] {
            cache::copy_atomic(from, to).map_err(|e| build(format!("{e:#}")))?;
        }
    }
    let warpspec = match std::env::current_exe() {
        Ok(p) => p,
        Err(e) if !explicit => {
            let why = format!("warpspec cannot find its own executable to run the model in: {e}");
            note_to(
                report,
                opts,
                format!("{why}; checking it with the rustc runner"),
            );
            return Ok(ZeroStage::Rustc(why));
        }
        Err(e) => return Err(build(format!("find the warpspec executable: {e}"))),
    };

    let mut tried = Vec::new();
    if choice != CpuBackendChoice::C {
        match zero_rustc::jit::verify(files.lowering_dir(), &files) {
            Ok(v) => {
                return Ok(ZeroStage::Run(Prepared {
                    exe: Exe::Zero {
                        warpspec,
                        model: runner::ZeroModel::Jit {
                            model: files.rust.clone(),
                            description: files.description.clone(),
                        },
                    },
                    cached: v.cached,
                    build_seconds: v.seconds,
                    cpu: Some(CpuBackend::Jit),
                }));
            }
            Err(e) if explicit => {
                return Err(build(format!("Cranelift could not compile the model: {e:#}"))
                    .with_hint("--cpu-backend c compiles it with a C compiler, and --cpu-backend rustc with rustc"));
            }
            Err(e) => tried.push(format!("Cranelift could not compile the model: {e:#}")),
        }
    }

    match zero_rustc::clib::ensure(cache, files.lowering_dir(), &files.c, opts.progress) {
        Ok(lib) => Ok(ZeroStage::Run(Prepared {
            exe: Exe::Zero {
                warpspec,
                model: runner::ZeroModel::Library {
                    model: files.rust.clone(),
                    library: lib.path,
                },
            },
            cached: lib.cached,
            build_seconds: lib.seconds,
            cpu: Some(CpuBackend::C),
        })),
        Err(e) if explicit => {
            let hint = match &e {
                zero_rustc::clib::Error::NoCompiler(u) => format!(
                    "{}; or --cpu-backend jit needs no C compiler",
                    u.hint
                ),
                zero_rustc::clib::Error::Build(_) => {
                    "--cpu-backend jit compiles it with Cranelift, and --cpu-backend rustc with rustc".to_string()
                }
            };
            Err(build(format!("--cpu-backend c: {e}")).with_hint(hint))
        }
        Err(e) => {
            tried.push(format!("no C model library: {e}"));
            let why = tried.join("; ");
            note_to(
                report,
                opts,
                format!("{why}; checking it with the rustc runner"),
            );
            Ok(ZeroStage::Rustc(why))
        }
    }
}

/// `--dump-dot` and `--coverage` with a flag their labeled breadth-first search cannot take;
/// clap refuses these combinations, and a caller building CheckOptions may not
fn diagnostics_conflict(opts: &CheckOptions) -> Result<(), Stop> {
    if !opts.diagnostics.any() {
        return Ok(());
    }
    let other = [
        (
            opts.continue_search,
            "--continue",
            "they stop at the first violation",
        ),
        (
            opts.compact.is_some(),
            "--compact",
            "they keep their own visited set",
        ),
        (opts.dfid.is_some(), "--dfid", "they search breadth first"),
        (
            opts.simulate.is_some(),
            "--simulate",
            "they search every reachable state",
        ),
        (
            opts.checkpoint.is_some(),
            "--checkpoint or --recover",
            "no checkpoint saves what they record",
        ),
        (
            opts.backend == BackendChoice::Gpu,
            "--gpu",
            "they run on the CPU",
        ),
        (
            opts.slots.is_some(),
            "--slots",
            "their visited set grows as it needs, with no fixed table",
        ),
    ];
    match other.into_iter().find(|o| o.0) {
        Some((_, flag, why)) => Err(Stop::new(
            StopKind::Usage,
            format!("--dump-dot and --coverage do not combine with {flag}: {why}"),
        )
        .with_hint(format!("drop {flag}"))),
        None => Ok(()),
    }
}

/// The backend `opts` may run on: `--continue`, `--dump-dot` and `--coverage` search on the
/// CPU alone, as the GPU searches neither continue past a failure nor label transitions
fn backend_choice(opts: &CheckOptions, report: &mut Draft) -> Result<BackendChoice, Stop> {
    let usage = |m: &str, hint: &str| Err(Stop::new(StopKind::Usage, m).with_hint(hint));
    if opts.diagnostics.any() {
        return Ok(BackendChoice::Cpu);
    }
    if !opts.continue_search {
        return Ok(opts.backend);
    }
    if opts.backend == BackendChoice::Gpu {
        let b = Blocker::new(
            Kind::Mode,
            "--continue searches on the CPU; the GPU searches stop at the first violation",
            "drop --continue to stop at the first violation on the GPU",
        )
        .about(SubjectKind::Flag, "--continue");
        return Err(eligibility::refuse(opts, report, Gpu::of_build(), vec![b]));
    }
    if opts.compact.is_some() {
        return usage(
            "--continue keeps the visited set in the fingerprint table, not the compact set",
            "drop --compact and size the table with --slots",
        );
    }
    Ok(BackendChoice::Cpu)
}

/// What a `--continue` verdict adds: the search's own capacity hint, and a note when a
/// successor it could not build left states unreached
fn continued(report: &mut Draft, opts: &CheckOptions, verdict: &mut Verdict) {
    match verdict {
        Verdict::Stopped(s) if s.kind == StopKind::Capacity => {
            s.hint = Some(
                "raise --slots; --continue keeps every state in the fingerprint table".to_string(),
            );
        }
        Verdict::Violations { found, .. }
            if found
                .all()
                .iter()
                .any(|f| f.failure == Failure::EncodingOverflow(None)) =>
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

/// The cache entry for a model's runner on `arch`, keyed on the model's digest
fn model_key(arch: &str, digest: &str) -> String {
    cache::hash_parts([
        runtime::hash().as_bytes(),
        arch.as_bytes(),
        runner::MODEL_NAME.as_bytes(),
        digest.as_bytes(),
    ])[..20]
        .to_string()
}

/// Keeps the generated model `model_src` in its cache directory `model_dir`, with the spec
/// and cfg it came from
fn store_model(model_dir: &Path, model_src: &Path, inputs: &Inputs) -> Result<(), Stop> {
    let build = |what: String| Stop::new(StopKind::Build, what);
    std::fs::create_dir_all(model_dir)
        .map_err(|e| build(format!("create {}: {e}", model_dir.display())))?;
    let stored = model_dir.join("model.rs");
    if !stored.is_file() {
        cache::copy_atomic(model_src, &stored).map_err(|e| build(format!("{e:#}")))?;
    }
    let _ = std::fs::write(
        model_dir.join("source.txt"),
        format!("{}\n{}\n", inputs.spec.display(), inputs.cfg.display()),
    );
    Ok(())
}

/// A step of handing a GPU check's model to the CPU that stopped with `stop`: a GPU check's
/// verdict stands without the trace the CPU runner would have given, with a note saying why
/// (after `why`), as the trace is extra; a check with no GPU verdict stops
pub(crate) fn without_trace(
    opts: &CheckOptions,
    report: &mut Draft,
    found: Option<&crate::cuda::Found>,
    stop: Stop,
    why: &str,
) -> Result<Verdict, Stop> {
    match found {
        Some(found) => {
            note_to(
                report,
                opts,
                format!("no counterexample trace: {why}{}", stop.message),
            );
            Ok(found.verdict.clone())
        }
        None => Err(stop),
    }
}

pub(crate) fn note_to(report: &mut Draft, opts: &CheckOptions, n: String) {
    if opts.progress {
        eprintln!("warpspec: note: {n}");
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
        Backend::Gpu(tc) => report.device = Some(format!("{} ({})", tc.device, tc.arch)),
        #[cfg(all(feature = "metal", target_os = "macos"))]
        Backend::Metal(dev) => report.device = Some(format!("{dev} (Metal)")),
    }
}

/// How to run the runner for `opts`, on the GPU driver when `gpu`
pub fn run_plan(opts: &CheckOptions, gpu: bool) -> RunPlan {
    let search = match (opts.simulate, opts.dfid) {
        (Some(sim), _) => Search::Simulate(sim),
        (None, Some(depth)) => Search::Dfid(depth),
        (None, None) => Search::Bfs(Box::new(runner::Bfs {
            slots: opts.slots,
            compact: opts.compact,
            frontier: opts.frontier,
            spill: opts.spill.clone(),
            auto_spill_dir: None,
            checkpoint: opts.checkpoint.clone(),
            gpu,
            trace_limit: opts.trace_limit,
            continue_search: opts.continue_search,
            diagnostics: opts.diagnostics.clone(),
        })),
    };
    RunPlan {
        threads: opts.threads.count(),
        skip_liveness: opts.generator.skip_liveness,
        no_deadlock: opts.no_deadlock,
        no_trace: opts.no_trace,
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
) -> Result<(), Verdict> {
    let inputs = Inputs::resolve(spec, Some(cfg))?;
    let gen_bin = generator::locate()?;
    let cache =
        Cache::locate(cache_dir).map_err(|e| Stop::new(StopKind::Usage, format!("{e:#}")))?;
    let bundled =
        runtime::bundled(&cache).map_err(|e| Stop::new(StopKind::Build, format!("{e:#}")))?;
    let out = std::path::absolute(out)
        .map_err(|e| Stop::new(StopKind::Usage, format!("{}: {e}", out.display())))?;
    let g = generator::generate(
        &gen_bin,
        &inputs.spec,
        &inputs.cfg,
        &out,
        None,
        None,
        flags,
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
    let g = g.map_err(|f| *f.verdict)?;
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
        let stop = store_model(&blocker.join("key"), &src, &inputs).expect_err("a file blocks it");
        assert_eq!(stop.kind, StopKind::Build);
        assert!(stop.message.contains("create"), "{}", stop.message);
        store_model(&dir.path().join("ok"), &src, &inputs).expect("a writable directory");
        assert!(dir.path().join("ok/model.rs").is_file());

        let cli = crate::Cli::try_parse_from(["warpspec", "check", "S.tla", "--simulate"])
            .expect("the arguments parse");
        let crate::Cmd::Check(args) = cli.cmd else {
            panic!("a check")
        };
        let opts = crate::check_options(*args, CpuBackendChoice::Auto);
        let found = crate::cuda::Found {
            verdict: Verdict::Violated {
                property: "Inv".into(),
            },
            level: Vec::new(),
            replay: Some(0),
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
            digest: "d".into(),
            notes: Vec::new(),
            unchecked_assumptions: Vec::new(),
            summary: None,
            gpu_blockers,
            lowered: None,
            prints: Vec::new(),
            effects: Vec::new(),
            seconds: 0.0,
            io_record: None,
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
        assert_ne!(model_key(&arm, "digest"), model_key(&x64, "digest"));
    }
}
