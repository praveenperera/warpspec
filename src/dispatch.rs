//! Decide which search can run before it can produce any effects
use crate::{
    progress, report,
    request::{Backend, Cpu, CpuChoice, Features, Mode, Request, Table},
    runner::{
        TakeLine, dfid,
        jit::{JitError, JitRun},
        rustc,
        storage::{self, Memory, Storage, Table as Keys},
    },
    tlc::tool::UserOutput,
};
use std::{
    num::{NonZeroU32, NonZeroU64, NonZeroUsize},
    process::ExitCode,
    time::Instant,
};
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::claim::{
    BfsExit, Check, DfidExit, Discovery, ExitClaim, ExpansionExit, ExpansionFault, ExpansionStop,
    InitExit, InitFault, InitialCheck, Predicate, Request as ClaimRequest, SearchExit,
    Stop as ClaimStop, SuccessorCheck,
};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledPackage, DeclineReason,
    EffectGrant,
    control::{ControlledError, Halt},
    lower::LowerError,
    types::{GenerationLimit, LimitSource},
};
use warpspec_host::{HostExit, Registers, SeenStates};
use warpspec_interp::{
    self as interp, CompiledRegisters, CompiledSeenStates, InitCount, LiveEffects, PackedModel,
    ReadyRun, RunConfig, StartupOutcome, Stats, Stop,
};
use warpspec_lir::ir::InitReplay;
use warpspec_value::canon::MadeStrings;

mod build;
mod effects;
mod gpu_report;
mod simulate;
mod warm;
pub(crate) use effects::CheckEffects;

enum Refusal {
    Storage(String),
    Feature(&'static str),
}

impl Refusal {
    fn stop(self, tlc: bool) -> Stop {
        let flag = match self {
            Self::Storage(why) => return Stop::Unsupported(why),
            Self::Feature(f) => f,
        };
        let flag = if tlc { tlc_flag(flag) } else { flag };
        Stop::Unsupported(format!("option {flag} is not supported"))
    }
}

/// How `warpspec tlc` spells `check`'s option `flag`
fn tlc_flag(flag: &'static str) -> &'static str {
    match flag {
        "--checkpoint-interval" => "-checkpoint",
        "--dump-dot" | "--dump-states" => "-dump",
        "--dump-trace-json" | "--dump-trace-tla" => "-dumpTrace",
        "--diff-trace" => "-difftrace",
        _ => flag.strip_prefix('-').unwrap_or(flag),
    }
}

#[derive(Default)]
struct Plan {
    storage: Storage,
    depth: Option<NonZeroU32>,
    live_spill_ram: Option<u64>,
    /// Whether the check builds a temporal graph under `live_spill_ram`, known once it loads
    spills_graph: bool,
    /// Every option given that only a CPU search has
    cpu_only: Vec<CpuOnly>,
    /// The option that reads the whole state graph
    graph: Option<&'static str>,
    /// Whether the check writes its state graph as Graphviz DOT, whose nodes TLC labels
    draws_graph: bool,
}

/// An option only a CPU search has, which keeps a check off the GPU
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CpuOnly {
    Continue,
    /// The dump or coverage flag that reads the whole state graph
    Graph(&'static str),
    Dfid,
    AutoRam,
    Spill,
    Compact,
    Fp128,
    NoDenseBitmap,
    Frontier,
    Slots,
    Threads,
}

impl CpuOnly {
    fn flag(self) -> &'static str {
        match self {
            Self::Continue => "--continue",
            Self::Graph(flag) => flag,
            Self::Dfid => "--dfid",
            Self::AutoRam => "--auto-ram",
            Self::Spill => "--spill",
            Self::Compact => "--compact",
            Self::Fp128 => "--fp128",
            Self::NoDenseBitmap => "--no-dense-bitmap",
            Self::Frontier => "--frontier",
            Self::Slots => "--slots",
            Self::Threads => "--threads",
        }
    }
}

impl Plan {
    /// Why the interpreter cannot search for this check whatever the spec, if anything
    fn needs_compiled(&self) -> Option<&'static str> {
        if self.storage.checkpoint.active() {
            Some("checkpoint recovery requires a compiled CPU search")
        } else if matches!(self.storage.table, Keys::Compact(_))
            || self.storage.spill.is_some()
            || self.storage.frontier.is_some()
        {
            Some("compact tables, spill budgets and fixed frontiers require a compiled CPU search")
        } else if self.spills_graph {
            Some("WARPSPEC_LIVE_SPILL_RAM requires a compiled CPU search, whose graph can spill")
        } else {
            None
        }
    }

    /// Why no engine can check `ready`'s spec under these options, if anything
    fn refuses(&self, ready: &ReadyRun<'_, LiveEffects>) -> Option<String> {
        if matches!(self.storage.table, Keys::Compact(_)) && ready.has_view() {
            return Some(warpspec_lir::meta::ViewMode::Compact.why().into());
        }
        (self.draws_graph && ready.has_alias()).then(|| {
            "a DOT state graph under the cfg's ALIAS is not supported: TLC labels each node with \
             the ALIAS's value, evaluating it once more for each state, and this graph holds the \
             variables"
                .into()
        })
    }

    /// Whether an effect-free run of the interpreter beside this check can answer in its
    /// place: a breadth-first search with no file of the command's own to write, on storage
    /// the interpreter has, and with no user-requested compile budget that must stop the check
    fn probed(&self, r: &Request) -> bool {
        matches!(r.mode, Mode::Bfs)
            && self.graph.is_none()
            && r.dumps.traces().next().is_none()
            && self.needs_compiled().is_none()
            && !matches!(r.compile.max_temps, Some(GenerationLimit::Requested(_)))
            && !r.compile.locks_capacity()
            && r.compile.max_code_bytes.is_none()
    }
}

fn preflight(r: &Request) -> Result<Plan, Refusal> {
    // these searches print and record their own traces
    if matches!(r.mode, Mode::Continue | Mode::Walk(_))
        && let Some(flag) = r.dumps.trace_flag()
    {
        return Err(Refusal::Feature(flag));
    }
    let depth = match &r.mode {
        Mode::Bfs => None,
        Mode::Continue => None,
        Mode::Dfid(n) if n.get() < 2 => {
            return Err(Refusal::Storage(
                "DFID needs a depth of at least two states".into(),
            ));
        }
        Mode::Dfid(n) => Some(*n),
        Mode::Walk(_) => None,
    };
    let Features {
        install_nvrtc,
        fp128,
        no_dense_bitmap,
        frontier,
        gpu_device,
        auto_ram,
        checkpoint,
        checkpoint_interval,
        recover,
        // omits long traces from the report, which changes no search
        trace_limit: _,
        build_only: _,
        gpu_report: _,
    } = &r.features;
    for (requested, flag) in [
        (*install_nvrtc, "--install-nvrtc"),
        (gpu_device.is_some(), "--gpu-device"),
    ] {
        if requested {
            return Err(Refusal::Feature(flag));
        }
    }
    let plain = if *fp128 {
        Keys::Wide
    } else if *no_dense_bitmap {
        Keys::Exact
    } else {
        Keys::Automatic
    };
    let (table, slots) = match r.storage.table {
        Table::Compact {
            buckets,
            level_slots,
        } => (Keys::Compact(buckets), level_slots),
        Table::Fixed(n) => (plain, Some(n)),
        Table::Growing => (plain, None),
    };
    let memory = match (&r.storage.spill, auto_ram) {
        (None, None) => Memory::Automatic,
        (None, Some(bytes)) => Memory::AutoRam(*bytes),
        (Some(spill), None) => Memory::Spill {
            dir: spill.dir.clone(),
            ram: spill.ram,
        },
        (Some(_), Some(_)) => {
            return Err(Refusal::Storage("--auto-ram conflicts with --spill".into()));
        }
    };
    let workers = if depth.is_some() {
        1
    } else {
        r.options.workers
    };
    let graph = r.dumps.graph_flag();
    let cpu_only = [
        matches!(r.mode, Mode::Continue).then_some(CpuOnly::Continue),
        graph.map(CpuOnly::Graph),
        depth.is_some().then_some(CpuOnly::Dfid),
        matches!(memory, Memory::AutoRam(_)).then_some(CpuOnly::AutoRam),
        matches!(memory, Memory::Spill { .. }).then_some(CpuOnly::Spill),
        matches!(table, Keys::Compact(_)).then_some(CpuOnly::Compact),
        matches!(table, Keys::Wide).then_some(CpuOnly::Fp128),
        matches!(table, Keys::Exact).then_some(CpuOnly::NoDenseBitmap),
        frontier.is_some().then_some(CpuOnly::Frontier),
        (slots.is_some() && !matches!(table, Keys::Compact(_))).then_some(CpuOnly::Slots),
        (workers > 1 && r.options.worker_choice == interp::WorkerChoice::Requested)
            .then_some(CpuOnly::Threads),
    ]
    .into_iter()
    .flatten()
    .collect();
    let checkpoint = warpspec_host::CheckpointArgs {
        checkpoint: checkpoint.clone(),
        recover: recover.clone(),
        checkpoint_interval: *checkpoint_interval,
    };
    if let Err(err) = checkpoint.validate() {
        return Err(Refusal::Storage(err.to_string()));
    }
    if depth.is_some() && checkpoint.active() {
        return Err(Refusal::Storage(
            "checkpoint recovery is not supported with --dfid".into(),
        ));
    }
    if matches!(r.mode, Mode::Walk(_)) && checkpoint.active() {
        return Err(Refusal::Storage(
            "checkpoint recovery is not supported with simulation".into(),
        ));
    }
    let storage = storage::policy(
        Storage {
            table,
            slots: slots.and_then(NonZeroU64::new),
            frontier: frontier.and_then(NonZeroU64::new),
            workers: NonZeroUsize::new(workers as usize),
            spill: None,
            checkpoint,
            graph: graph.is_some(),
            live_dir: None,
        },
        memory,
    )
    .map_err(|e| Refusal::Storage(e.to_string()))?;
    Ok(Plan {
        storage,
        depth,
        live_spill_ram: r.storage.live_spill_ram,
        spills_graph: false,
        cpu_only,
        graph,
        draws_graph: r
            .dumps
            .state
            .as_ref()
            .is_some_and(|d| matches!(d.format, interp::DumpFormat::Dot { .. })),
    })
}

pub(crate) fn check(r: Request) -> ExitCode {
    let output = report::Output::new(&r);
    check_with_output(r, output)
}

pub(crate) fn check_with_output(mut r: Request, mut output: report::Output) -> ExitCode {
    tier0::one_heap_under_an_address_limit();
    // held for the whole check, so an upgrade waits for it and one that finished first stops it
    // before it reads or writes the cache or runs compiled code
    let pinned = match crate::install::Pinned::acquire() {
        Ok(pinned) => pinned,
        Err(e) => return output.replaced(&e),
    };
    let mut startup_prints = vec![];
    let mut plan = match preflight(&r) {
        Ok(plan) => plan,
        Err(reason) => {
            let mut stop = reason.stop(output.tlc.is_some());
            if let Backend::Gpu { cuda } = r.backend {
                stop = eligibility::mode_without_cpu(cuda, &stop.message(), &mut output);
            }
            return output.stop(stop);
        }
    };
    if r.features.gpu_report {
        return gpu_report::run(r, &plan, output);
    }
    if r.features.build_only {
        return match crate::cache::Store::for_check(
            &r,
            crate::cache::SourceDigest::ReadNow,
            &pinned,
        ) {
            Ok(store) => build::run(r, &plan, store.as_ref(), output),
            Err(e) => output.stop(Stop::Fault(e.to_string())),
        };
    }
    // nothing shares the printer before its search starts
    let user_output = if let Some(tlc) = output.tlc.as_mut().and_then(std::sync::Arc::get_mut) {
        match tlc.open_user_files() {
            Ok(user) => user,
            Err(code) => return code,
        }
    } else {
        UserOutput::Console
    };
    // live progress writes startup's prints to it during the search
    if matches!(user_output, UserOutput::File(_)) {
        output.report_size_limit();
    }
    let dumps = std::mem::take(&mut r.dumps);
    r.options.coverage = dumps.coverage;
    r.options.command_checks = dumps.command;
    output.diff_trace = dumps.diff_trace;
    if let Some(dump) = dumps.state {
        match report::Staged::new(dump) {
            Ok(staged) => {
                r.options.dump = Some(interp::DumpOption {
                    path: staged.path().to_path_buf(),
                    shown: staged.dump.path.clone(),
                    format: staged.dump.format,
                });
                output.stage(staged);
            }
            Err(e) => {
                return output.stop(Stop::Fault(format!("cannot write the state dump: {e}")));
            }
        }
    }
    r.options.slots = plan.storage.slots.map(NonZeroU64::get);
    r.options.dfid = plan.depth;
    r.options.continue_search = matches!(r.mode, Mode::Continue);
    if r.options.continue_search
        && let Backend::Gpu { cuda } = r.backend
    {
        let stop =
            eligibility::mode_without_cpu(cuda, "--continue requires a CPU search", &mut output);
        return output.stop(stop);
    }
    if plan.depth.is_some() {
        r.options.workers = 1;
    }
    let walk_plan = match &r.mode {
        Mode::Walk(w) => match simulate::plan(w.clone(), &r.options, output.tlc.is_some()) {
            Ok(plan) => Some(plan),
            Err(stop) => return output.stop(stop),
        },
        Mode::Bfs | Mode::Continue | Mode::Dfid(_) => None,
    };
    let effects = match CheckEffects::with_user_output(user_output) {
        Ok(owner) => owner,
        Err(e) => return output.stop(Stop::Fault(format!("the check's effects: {e}"))),
    };
    output = match warm::try_run(&r, &plan, walk_plan.as_ref(), &pinned, output, &effects) {
        warm::WarmRun::Done(code) => return code,
        warm::WarmRun::Fallthrough(output) => *output,
    };
    // snapshot the pre-startup source digest at most once and share it between the cache and
    // tier 0's probe; paths that neither probe nor key cached code skip parsing sources up front
    let cache_wants_digest = crate::cache::Store::wants_digest(&r);
    let probed = !matches!(r.mode, Mode::Walk(_)) && plan.probed(&r);
    let probe_wants_digest = tier0::Race::wants_probe(&r, probed);
    let initial_digest = (cache_wants_digest || probe_wants_digest)
        .then(|| {
            crate::cache::key::Sources::read_rereadable(&r.spec, &r.cfg, &r.options)
                .ok()
                .map(|sources| sources.digest())
        })
        .flatten();
    let cache = match crate::cache::Store::for_check(
        &r,
        crate::cache::SourceDigest::Known(cache_wants_digest.then_some(initial_digest).flatten()),
        &pinned,
    ) {
        Ok(cache) => cache,
        Err(e) => return output.stop(Stop::Fault(format!("{e}"))),
    };
    if let Some(walk_plan) = walk_plan {
        return simulate::check(
            r,
            walk_plan,
            plan.cpu_only.first().copied(),
            output,
            &effects,
            cache.as_ref(),
        );
    }
    // tier 0's probe, if any, starts before the check's own run loads the spec
    let mut race = tier0::Race::begin(&r, probed, initial_digest, &effects);
    // the one machine runs startup live, then searches or binds a compiled search's claim and
    // runs the finalizers, all through this owner
    output.reached(report::Stage::Startup);
    let run = interp::startup(
        &r.spec,
        &r.cfg,
        RunConfig {
            grant: effects.grant(),
            limits: tier0::search_limits(),
            options: r.options,
        },
        |outcome| match outcome {
            StartupOutcome::Settled(done) => {
                if let Backend::Gpu { cuda } = r.backend {
                    let found = output.settled_message(&done);
                    startup_prints = done.prints.into_values();
                    Err(eligibility::mode(
                        cuda,
                        &format!("startup settled the check before the GPU search: {found}"),
                        &mut output,
                    ))
                } else {
                    Ok(report::Completion::settled(done))
                }
            }
            StartupOutcome::Ready(ready) => {
                output.reached(report::Stage::Search);
                startup_prints = ready.startup_prints().into_values();
                if let Some(why) = plan.refuses(&ready) {
                    race.give_up();
                    return Ok(report::Completion::declined(why));
                }
                output.report_progress(&ready);
                output.dfid = plan.depth.map(|bound| report::Dfid::new(bound, &ready));
                if !matches!(r.backend, Backend::Gpu { .. }) && plan.depth.is_some() {
                    if ready.has_liveness() {
                        output.hint = Some("Use --skip-liveness to check only safety properties");
                    }
                    ready.admit_dfid()?;
                }
                if ready.has_liveness() && plan.live_spill_ram.is_some() {
                    plan.spills_graph = true;
                    // the interpreter's probe keeps to no budget either
                    race.give_up();
                }
                // The startup machine owns checks with no state variables, including Init
                // errors and finalizers. A CPU compiler choice only selects a state-space engine.
                if ready.is_stateless()
                    && !matches!(r.backend, Backend::Gpu { .. })
                    && plan.needs_compiled().is_none()
                {
                    race.give_up();
                    return interpret(ready, &plan, None, &mut output);
                }
                // the TLC protocol needs the run's own events, not just a compiled verdict
                if !matches!(r.mode, Mode::Continue)
                    && output.tlc.is_some()
                    && ready.needs_tlc_runtime()
                    && (matches!(r.backend, Backend::Cpu(Cpu::Auto | Cpu::Interp))
                        || plan.depth.is_none() && r.cpu_choice == CpuChoice::Preferred)
                {
                    race.give_up();
                    return interpret(ready, &plan, None, &mut output);
                }
                let compile_deadline = matches!(
                    r.backend,
                    Backend::Automatic { cpu: Cpu::Auto, .. } | Backend::Cpu(Cpu::Auto)
                )
                .then(|| {
                    (matches!(r.mode, Mode::Bfs)
                        && plan.needs_compiled().is_none()
                        && race.is_running())
                    .then(|| tier0::compile_ceiling(&|key| std::env::var_os(key)))
                    .flatten()
                    .map(|ceiling| Instant::now() + ceiling)
                })
                .flatten();
                let engines = Engines {
                    cache: cache.as_ref(),
                    effects: Some(&effects),
                    tier0: &mut race,
                    compile_deadline,
                    cpu_key: CacheKey::Uncomputed,
                };
                if plan.storage.checkpoint.active() {
                    let cpu = match r.backend {
                        Backend::Automatic { cpu, .. } | Backend::Cpu(cpu) => cpu,
                        Backend::Gpu { cuda } => {
                            return Err(eligibility::mode(
                                cuda,
                                "checkpoint recovery requires the CPU",
                                &mut output,
                            ));
                        }
                    };
                    return execute(ready, cpu, &plan, r.compile, engines, &mut output);
                }
                eligibility::dispatch(ready, r.backend, &plan, r.compile, engines, &mut output)
            }
        },
    );
    output.show(run, startup_prints, &effects)
}

#[derive(Clone, Copy)]
pub(crate) enum Engine {
    Jit,
    Rustc,
}

impl Engine {
    pub(crate) fn compilation(self, options: CompileOptions) -> pipeline::CompilePlan {
        let successor_sink = match self {
            Self::Jit | Self::Rustc => pipeline::SuccessorSink::Streaming,
        };
        pipeline::CompilePlan {
            options,
            successor_sink,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Jit => "JIT",
            Self::Rustc => "rustc",
        }
    }
}

#[path = "device/eligibility.rs"]
pub(crate) mod eligibility;

#[path = "tier0.rs"]
pub(crate) mod tier0;

/// Whether the CPU pre-compile cache key has already been computed during GPU dispatch
pub(crate) enum CacheKey<'a> {
    /// Not yet computed; `execute` computes it once if needed
    Uncomputed,
    /// Already computed (possibly `None` if sources changed or cache disabled)
    Computed(Option<crate::cache::InputKey<'a>>),
}

/// What the CPU engines of one check share: its code cache, tier 0's probe, any shared
/// compile-time deadline across GPU and CPU compilation, and any precomputed CPU cache key
pub(crate) struct Engines<'a> {
    pub(crate) cache: Option<&'a crate::cache::Store>,
    pub(crate) effects: Option<&'a CheckEffects>,
    pub(crate) tier0: &'a mut tier0::Race,
    pub(crate) compile_deadline: Option<Instant>,
    pub(crate) cpu_key: CacheKey<'a>,
}

/// Fallback reason when automatic compilation hits an explicit `WARPSPEC_COMPILE_MAX_MS`
/// ceiling while tier 0 is still running
const COMPILE_DEADLINE_REASON: &str = "compilation exceeded the automatic time ceiling";

/// Binding a claim interns decoded names. An interpreter rerun needs the original prefix.
fn before_decode(
    ready: &ReadyRun<'_, LiveEffects>,
    model: &dyn PackedModel,
    can_fallback: bool,
) -> Option<String> {
    (can_fallback && model.made_strings() == MadeStrings::Some && ready.has_user_finalizers())
        .then(|| "finalizers need the search's string order".into())
}

#[derive(Clone)]
pub(crate) enum Path {
    Device(crate::device::Backend, String),
    Compiled(Engine),
    Interpreter,
    Fallback(report::Fallback),
}

impl Path {
    /// Announces the search about to run on this path, whose counts progress reports show. A
    /// device reports its counts only once its search is done
    pub(crate) fn search_starts(&self) {
        let (engine, reason) = match self {
            Self::Device(..) => return,
            Self::Compiled(Engine::Jit) => ("Cranelift JIT", None),
            Self::Compiled(Engine::Rustc) => ("rustc runner", None),
            Self::Interpreter => ("interpreter", None),
            Self::Fallback(fallback) => ("interpreter", Some(fallback.why.clone())),
        };
        progress::search_starts(progress::Search { engine, reason });
    }
}

fn interpret(
    ready: ReadyRun<'_, LiveEffects>,
    plan: &Plan,
    fallback: Option<report::Fallback>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    if let Some(reason) = plan.needs_compiled() {
        return Err(Stop::Unsupported(match fallback {
            Some(fallback) => report::uncompiled(reason, &fallback.why),
            None => reason.into(),
        }));
    }
    output.start(fallback.map_or(Path::Interpreter, Path::Fallback));
    let mut counts = progress::Interpreter::start(
        output.tlc.as_ref().map(|t| t.framed()),
        output.dfid.is_some(),
    );
    let searched = ready.search_with(|c| counts.record(&c));
    drop(counts);
    let (run, exit) = searched?;
    Ok(report::Completion::finished(run.finish(exit)?))
}

/// Why a compiled CPU engine gives no answer the interpreter may give in its place
enum Retry {
    /// Refused before any of the model's code ran
    Declined(String),
    /// The runner's own refusal, once its code ran
    Unsupported(String),
    /// The runner's search could not prove TLC's verdict
    Unsettled(String),
    /// A compiled encoding or trap limit
    Encoding {
        message: String,
        reason: Option<warpspec_abi::TrapReason>,
    },
    /// An automatic limit on compilation
    Limit(String),
}

impl From<Retry> for report::Fallback {
    fn from(reason: Retry) -> Self {
        use report::FallbackKind;
        let (kind, why) = match reason {
            Retry::Declined(why) => (FallbackKind::Declined, why),
            Retry::Unsupported(why) => (FallbackKind::Unsupported, why),
            Retry::Unsettled(why) => (FallbackKind::Unsettled, why),
            Retry::Encoding { message, reason } => (FallbackKind::Encoding(reason), message),
            Retry::Limit(why) => (FallbackKind::Limit, why),
        };
        Self { kind, why }
    }
}

impl Retry {
    /// The explicit `WARPSPEC_COMPILE_MAX_MS` ceiling cut compilation short
    fn compile_deadline() -> Self {
        Self::Limit(COMPILE_DEADLINE_REASON.into())
    }

    /// Final outcome when a forced compiled backend cannot fall back to the interpreter
    fn into_forced(self) -> Result<report::Completion, Stop> {
        match self {
            Self::Declined(why) => Ok(report::Completion::declined(why)),
            Self::Unsupported(why) => Err(Stop::Unsupported(why)),
            Self::Unsettled(why) => Err(Stop::MaybeEval(why)),
            Self::Encoding { message, reason } => {
                Ok(report::Completion::RunnerEncoding { message, reason })
            }
            Self::Limit(why) => Err(Stop::Limit(why)),
        }
    }
}

/// What a check reports once the interpreter that took it over for `fallback` stopped with
/// `stop`. Only a spec whose compiled code never ran can end as one neither engine supports
fn took_over(fallback: report::Fallback, stop: Stop) -> Result<report::Completion, Stop> {
    use report::FallbackKind;
    match fallback.kind {
        FallbackKind::Declined => neither(fallback.why, stop),
        FallbackKind::Unsupported
        | FallbackKind::Unsettled
        | FallbackKind::Encoding(_)
        | FallbackKind::Limit => Err(stop),
    }
}

/// What a check reports once the compiler declined its spec for `why` and the interpreter
/// stopped with `stop`. The compiler's refusal stands where the interpreter also lacks what the
/// check needs. Any other stop is the check's own, a limit or full memory too: the interpreter
/// supports the spec, and more room could answer it
pub(crate) fn neither(why: String, stop: Stop) -> Result<report::Completion, Stop> {
    match stop {
        Stop::Unsupported(reason) => Ok(report::Completion::Declined(report::Declined {
            why,
            interpreter: Some(report::Unanswered::Refused(reason)),
        })),
        stop => Err(stop),
    }
}

enum Policy {
    PreferJit,
    Require(Engine),
}

impl Policy {
    fn permits_fallback(&self) -> bool {
        matches!(self, Self::PreferJit)
    }

    /// The interpreter's answer where this policy lets it take a spec the compiled pipeline
    /// declined: tier 0's probe if it proves complete, else the check's own run
    fn decline(
        &self,
        ready: ReadyRun<'_, LiveEffects>,
        plan: &Plan,
        reason: Retry,
        tier0: &mut tier0::Race,
        output: &mut report::Output,
    ) -> Result<report::Completion, Stop> {
        if !self.permits_fallback() {
            return reason.into_forced();
        }
        if let Some(barred) = plan.needs_compiled() {
            tier0.give_up();
            return match reason {
                Retry::Declined(why) => Ok(report::Completion::Declined(report::Declined {
                    why,
                    interpreter: Some(report::Unanswered::Barred(barred.into())),
                })),
                Retry::Unsupported(_)
                | Retry::Unsettled(_)
                | Retry::Encoding { .. }
                | Retry::Limit(_) => reason.into_forced(),
            };
        }
        let fallback = report::Fallback::from(reason);
        if let Some(settled) = tier0.fallback(&fallback, output) {
            return settled;
        }
        interpret(ready, plan, Some(fallback.clone()), output)
            .or_else(|stop| took_over(fallback, stop))
    }
}

pub(crate) fn lower_decline(error: LowerError) -> Result<DeclineReason, Stop> {
    match error {
        LowerError::Declined(reason) => Ok(reason),
        LowerError::Internal(message) => Err(Stop::Fault(format!("compiler defect: {message}"))),
    }
}

fn claim_decline(engine: Engine, reason: &ClaimStop) -> Result<Retry, Stop> {
    match reason {
        ClaimStop::Internal { message } => Err(Stop::Fault(message.as_str().into())),
        ClaimStop::Refusal { reason } => Ok(Retry::Unsupported(format!(
            "the {} runner stopped: {}",
            engine.name(),
            reason.as_str()
        ))),
        ClaimStop::Unsettled { reason } => Ok(Retry::Unsettled(reason.as_str().into())),
        ClaimStop::Capacity { limit } => Err(Stop::Limit(format!(
            "search capacity exhausted: {}",
            limit.as_wire()
        ))),
        ClaimStop::Fork { .. } => Ok(Retry::Encoding {
            message: "Successor multiplicity exceeds the compiled encoding".into(),
            reason: None,
        }),
        ClaimStop::Encoding {
            reason: Some(trap), ..
        } => Ok(Retry::Encoding {
            message: format!(
                "a value left the {} runner's encoding ({trap})",
                engine.name()
            ),
            reason: Some(*trap),
        }),
        ClaimStop::Encoding { reason: None, .. } => Ok(Retry::Encoding {
            message: format!("a value left the {} runner's encoding", engine.name()),
            reason: None,
        }),
    }
}

/// The answer Init's states alone settle where the compiler declined the spec for `why`, which
/// stands once every initial state passes
fn initial_only(ready: ReadyRun<'_, LiveEffects>, why: String) -> Result<report::Completion, Stop> {
    let (run, exit) = match ready.initial_only(why.clone()) {
        Ok(found) => found,
        Err(stop) if refuses_for(&stop, &why) => {
            return Ok(report::Completion::declined(why));
        }
        Err(stop) => return neither(why, stop),
    };
    Ok(report::Completion::finished(run.finish(exit)?))
}

/// Whether `stop` is the refusal `why`, alone or after what startup printed
fn refuses_for(stop: &Stop, why: &str) -> bool {
    match stop {
        Stop::Startup { stop, .. } => refuses_for(stop, why),
        Stop::Unsupported(reason) => reason == why,
        _ => false,
    }
}

/// Handles an explicit `WARPSPEC_COMPILE_MAX_MS` deadline during GPU compilation: waits for
/// the already-running tier-0 probe to finish without cancelling it at the first progress
/// report, falls back to the interpreter when the probe ended on effects or changed sources,
/// and retries CPU compilation with no deadline when the probe stopped out of reach
fn deadline_from_gpu(
    ready: ReadyRun<'_, LiveEffects>,
    backend: eligibility::Platform,
    plan: &Plan,
    opts: CompileOptions,
    mut engines: Engines<'_>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    match engines
        .tier0
        .wait_after_deadline(&Retry::compile_deadline().into(), output)
    {
        tier0::DeadlineOutcome::Settled(settled) => {
            output.compile_deadline(report::CompileDeadline::Fallback);
            *settled
        }
        tier0::DeadlineOutcome::FallbackToInterp => {
            output.compile_deadline(report::CompileDeadline::Fallback);
            output.decline = Some(eligibility::compile_deadline(backend));
            interpret(ready, plan, Some(Retry::compile_deadline().into()), output)
        }
        tier0::DeadlineOutcome::RetryCompiled => {
            output.compile_deadline(report::CompileDeadline::Retry);
            output.decline = Some(eligibility::compile_deadline(backend));
            engines.compile_deadline = None;
            execute(ready, Cpu::Auto, plan, opts, engines, output)
        }
    }
}

#[cfg(test)]
mod test_support {
    use std::cell::RefCell;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    thread_local! {
        static COMPILE_COUNTER: RefCell<Option<Arc<AtomicUsize>>> = const { RefCell::new(None) };
    }

    pub(super) fn current_counter() -> Option<Arc<AtomicUsize>> {
        COMPILE_COUNTER.with(|c| c.borrow().clone())
    }

    pub(super) fn record(counter: &Option<Arc<AtomicUsize>>) {
        if let Some(c) = counter {
            c.fetch_add(1, Ordering::SeqCst);
        }
    }

    pub(super) fn count_compiles<T>(f: impl FnOnce() -> T) -> (usize, T) {
        let counter = Arc::new(AtomicUsize::new(0));
        let prev = COMPILE_COUNTER.with(|c| c.borrow_mut().replace(Arc::clone(&counter)));
        let out = f();
        COMPILE_COUNTER.with(|c| *c.borrow_mut() = prev);
        (counter.load(Ordering::SeqCst), out)
    }
}

/// Either a freshly compiled package or a validated warm-cached JIT model, sharing the same
/// search, arena installation, claim binding, and finalization path
enum ExecModel {
    Compiled(CompiledPackage),
    Cached(crate::cache::CachedModel),
}

impl ExecModel {
    fn init_replay(&self) -> InitReplay {
        match self {
            Self::Compiled(p) => p
                .lir()
                .map_or(InitReplay::LiveRegisters, |m| m.meta.init_replay),
            Self::Cached(c) => c.init_replay,
        }
    }

    fn uses_intern(&self) -> bool {
        match self {
            Self::Compiled(p) => p.layout().uses_intern(),
            Self::Cached(c) => c.layout.uses_intern(),
        }
    }

    fn has_view(&self) -> bool {
        match self {
            Self::Compiled(p) => p.lir().is_some_and(|m| m.meta.view),
            Self::Cached(c) => c.meta.view,
        }
    }

    fn has_runtime(&self) -> bool {
        match self {
            Self::Compiled(p) => p.lir().is_none_or(|m| m.meta.runtime),
            Self::Cached(c) => c.meta.runtime.is_some(),
        }
    }

    /// Whether the compiled model owns an interned-value arena (`meta.intern.is_some()`),
    /// which forces row 0 of BFS through the ordered trace walk
    fn has_intern_arena(&self) -> bool {
        match self {
            Self::Compiled(p) => p.lir().is_none_or(|m| m.intern.is_some()),
            Self::Cached(c) => c.intern.is_some(),
        }
    }

    fn install_arena(&mut self, bytes: Option<&[u8]>) -> Result<(), String> {
        match self {
            Self::Compiled(p) => p.install_arena(bytes),
            Self::Cached(c) => c.install_arena(bytes),
        }
    }
}

/// Builds a [`Prepared::Jit`] from a validated warm-cached model and its `.wscode` artifact,
/// deferring `pipeline::compile` until a trace walk, overflow diagnostic, or pruned decoder needs
/// the verified LIR module
fn prepare_cached_jit(
    cached: &crate::cache::CachedModel,
    artifact: warpspec_cranelift::wscode::Artifact,
    code: crate::cache::CodeUse,
    request: &ClaimRequest,
    snap: &std::sync::Arc<warpspec_interp::StartupSnapshot>,
    compilation: pipeline::CompilePlan,
) -> Result<Prepared, Run> {
    let lazy_snap = snap.clone();
    let expected_digest = cached.module_digest.clone();
    #[cfg(test)]
    let lazy_counter = test_support::current_counter();
    let lazy_module = move || {
        #[cfg(test)]
        test_support::record(&lazy_counter);
        let input = lazy_snap
            .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                EffectGrant::Denied,
            )))
            .map_err(|e| e.to_string())?;
        let package = compilation.compile(&input).map_err(|e| format!("{e:?}"))?;
        let module = package
            .lir()
            .cloned()
            .ok_or_else(|| "lazy trace compilation produced a probe module".to_owned())?;
        let digest = warpspec_lir::wire::module_digest(module.module())?;
        if digest != expected_digest {
            return Err("lazy trace compilation produced a different module digest".into());
        }
        Ok(module)
    };
    let jit_inputs = crate::runner::jit::CachedInputs {
        name: cached.name(),
        startup_id: cached.startup().id,
        artifact_id: cached.artifact_id(),
        meta: &cached.meta,
        layout: &cached.layout,
        intern: cached.intern.as_ref(),
        init_stop: cached.init_stop.as_ref(),
        unkeyed_init: &cached.unkeyed_init,
        checks_liveness: cached.checks_liveness,
    };
    let jit = JitRun::from_cached(jit_inputs, artifact, request, lazy_module)?;
    Ok(Prepared::Jit(Box::new(jit), Some(code)))
}

impl PackedModel for ExecModel {
    fn made_strings(&self) -> MadeStrings {
        match self {
            Self::Compiled(p) => p.made_strings(),
            Self::Cached(c) => c.made_strings(),
        }
    }

    fn startup(&self) -> &warpspec_gen::pipeline::types::StartupIdentity {
        match self {
            Self::Compiled(p) => p.startup(),
            Self::Cached(c) => c.startup(),
        }
    }

    fn projection(&self) -> CompileRequest {
        match self {
            Self::Compiled(p) => p.projection(),
            Self::Cached(c) => c.projection(),
        }
    }

    fn artifact_id(&self) -> warpspec_abi::wire::claim::ArtifactId {
        match self {
            Self::Compiled(p) => p.artifact_id(),
            Self::Cached(c) => c.artifact_id(),
        }
    }

    fn matches_slots(&self, claim: &ExitClaim) -> bool {
        match self {
            Self::Compiled(p) => p.matches_slots(claim),
            Self::Cached(c) => c.matches_slots(claim),
        }
    }

    fn words(&self) -> u64 {
        match self {
            Self::Compiled(p) => p.words(),
            Self::Cached(c) => c.words(),
        }
    }

    fn decode(
        &self,
        tree: &warpspec_value::canon::Tree,
        state: &[u64],
    ) -> Result<Vec<warpspec_value::canon::CanonValue>, String> {
        match self {
            Self::Compiled(p) => p.decode(tree, state),
            Self::Cached(c) => c.decode(tree, state),
        }
    }
}

fn execute(
    ready: ReadyRun<'_, LiveEffects>,
    cpu: Cpu,
    plan: &Plan,
    opts: CompileOptions,
    engines: Engines<'_>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let Engines {
        cache,
        effects,
        tier0,
        compile_deadline,
        cpu_key,
    } = engines;
    let policy = match cpu {
        Cpu::Interp => return interpret(ready, plan, None, output),
        // a compiled search hands its whole graph over once it ends, which costs memory for
        // every step, where the interpreter writes each step as it takes it
        Cpu::Auto if plan.graph.is_some() && plan.needs_compiled().is_none() => {
            let why = plan.graph.map(|flag| {
                let flag = if output.tlc.is_some() {
                    tlc_flag(flag)
                } else {
                    flag
                };
                Retry::Declined(format!("{flag} follows each step of the search")).into()
            });
            return interpret(ready, plan, why, output);
        }
        Cpu::Auto => Policy::PreferJit,
        Cpu::Jit => Policy::Require(Engine::Jit),
        Cpu::Rustc => Policy::Require(Engine::Rustc),
    };
    let can_fallback = policy.permits_fallback() && plan.needs_compiled().is_none();
    let fallback = |ready, why, tier0: &mut tier0::Race, output: &mut report::Output| {
        policy.decline(ready, plan, Retry::Declined(why), tier0, output)
    };
    if ready.continue_needs_interpreter() {
        return fallback(
            ready,
            "continued checks with properties or runtime effects require the interpreter".into(),
            tier0,
            output,
        );
    }
    // DFID's compiled search declines an effect itself
    if output.tlc.is_some() && plan.depth.is_none() && ready.needs_tlc_runtime() {
        let why = match ready.snapshot() {
            Ok(_) => "TLC's output for temporal properties, prints, registers, host reads and random draws requires the interpreter".into(),
            Err(e) => e.to_string(),
        };
        return fallback(ready, why, tier0, output);
    }
    let snap = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = e.to_string();
            return fallback(ready, why, tier0, output);
        }
    };
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let input = match snap.compiler_input(request) {
        Ok(i) => i,
        Err(e) => return fallback(ready, e.to_string(), tier0, output),
    };
    let engine = match policy {
        Policy::PreferJit => Engine::Jit,
        Policy::Require(engine) => engine,
    };
    let compilation = engine.compilation(opts);
    let wants_cache_key = cache.is_some_and(|store| match engine {
        Engine::Jit => store.keeps_images(),
        Engine::Rustc => store.keeps_runners(),
    });
    let cache_key = match cpu_key {
        CacheKey::Computed(key) => key,
        CacheKey::Uncomputed if wants_cache_key => {
            cache.and_then(|store| store.input_key(&input, compilation))
        }
        CacheKey::Uncomputed => None,
    };
    let warm_code_key = matches!(engine, Engine::Jit)
        .then(|| cache_key.as_ref().map(|k| k.key().clone()))
        .flatten();
    #[cfg(test)]
    let compile_counter = test_support::current_counter();
    let warm_lookup = if matches!(engine, Engine::Jit) {
        cache_key
            .as_ref()
            .map_or(crate::cache::WarmLookup::Miss, |key| {
                key.warm_jit(&input, opts)
            })
    } else {
        crate::cache::WarmLookup::Miss
    };
    let (mut exec_model, warm_cached) = if let crate::cache::WarmLookup::Hit(warm) = warm_lookup {
        tier0.give_up();
        output.generated_cached(&warm.model.meta, warm.model.unkeyed_init.len());
        (
            ExecModel::Cached(warm.model),
            Some((warm.artifact, warm.code)),
        )
    } else {
        // a validated warm JIT cache entry skips racing tier 0 and runs the cached image directly,
        // unless its compiled size exceeds the current run's temporary budget
        if matches!(engine, Engine::Jit)
            && !matches!(warm_lookup, crate::cache::WarmLookup::BudgetExceeded)
            && tier0.is_running()
            && cache_key
                .as_ref()
                .is_some_and(|key| key.has_cached_image(opts))
        {
            tier0.give_up();
        }
        let deadline = can_fallback.then_some(compile_deadline).flatten();
        let mut generating = Instant::now();
        let watch = tier0::CompileWatch::new(tier0, output, Path::Interpreter, deadline);
        #[cfg(test)]
        test_support::record(&compile_counter);
        let mut compiled = compilation.compile_under(&input, &watch);
        if let Some(settled) = watch.into_settled() {
            return settled;
        }
        if matches!(compiled, Err(ControlledError::Halted(Halt::Deadline))) {
            match tier0.wait_after_deadline(&Retry::compile_deadline().into(), output) {
                tier0::DeadlineOutcome::Settled(settled) => {
                    output.compile_deadline(report::CompileDeadline::Fallback);
                    return *settled;
                }
                tier0::DeadlineOutcome::FallbackToInterp => {
                    output.compile_deadline(report::CompileDeadline::Fallback);
                    return interpret(ready, plan, Some(Retry::compile_deadline().into()), output);
                }
                tier0::DeadlineOutcome::RetryCompiled => {
                    output.compile_deadline(report::CompileDeadline::Retry);
                    generating = Instant::now();
                    #[cfg(test)]
                    test_support::record(&compile_counter);
                    compiled = compilation.compile(&input).map_err(ControlledError::Lower);
                }
            }
        }
        let package = match compiled {
            Ok(p) => p,
            Err(ControlledError::Halted(Halt::Answered)) => {
                return Err(Stop::Fault(
                    "compilation halted as answered without a tier-0 answer".into(),
                ));
            }
            Err(ControlledError::Halted(Halt::Deadline)) => {
                return Err(Stop::Fault(
                    "compilation halted on a deadline after deadline handling".into(),
                ));
            }
            Err(ControlledError::Lower(error)) => match lower_decline(error)? {
                d @ DeclineReason::InitialEvaluation => {
                    if !can_fallback {
                        let why = plan
                            .needs_compiled()
                            .map_or_else(|| d.to_string(), String::from);
                        return initial_only(ready, why);
                    }
                    tier0.give_up();
                    return interpret(ready, plan, None, output);
                }
                ref d @ DeclineReason::Encoding { ref limit, .. }
                    if can_fallback && limit.source() == LimitSource::Default =>
                {
                    return fallback(ready, d.to_string(), tier0, output);
                }
                DeclineReason::Encoding { name, limit } => {
                    return Ok(report::Completion::Encoding { name, limit });
                }
                d @ DeclineReason::Budget { limit, .. } => {
                    let why = d.to_string();
                    return match limit {
                        GenerationLimit::Automatic(_) => {
                            policy.decline(ready, plan, Retry::Limit(why), tier0, output)
                        }
                        GenerationLimit::Requested(_) => Err(Stop::Limit(why)),
                    };
                }
                DeclineReason::ResourceLimit { stop, .. } if !can_fallback => {
                    return Err(Stop::Limit(stop.to_string()));
                }
                d @ (DeclineReason::UnsupportedEffect { .. }
                | DeclineReason::UnsupportedFeature { .. })
                    if !can_fallback && ready.checks_initial_registers() =>
                {
                    return initial_only(ready, d.to_string());
                }
                // TLC may fail to list the set in an initial state, which the original Init walk
                // settles with TLC's exact fault
                d @ DeclineReason::UnboundedSet {
                    entries: Some(_), ..
                } if !can_fallback => {
                    return initial_only(ready, d.to_string());
                }
                d => return fallback(ready, d.to_string(), tier0, output),
            },
        };
        output.generated(&package, generating.elapsed());
        if package.lir().is_none() {
            return Err(Stop::Fault("probe in verdict search".into()));
        }
        (ExecModel::Compiled(package), None)
    };
    let uses_intern = exec_model.uses_intern();
    if exec_model.has_view()
        && ready
            .prove_unused::<warpspec_interp::SeenStates>()
            .is_none()
    {
        return fallback(
            ready,
            "a finalizer that queries VIEW membership".into(),
            tier0,
            output,
        );
    }
    let bound = ready
        .bind_input(&input)
        .ok_or_else(|| Stop::Fault("the compiler input is not this run's".into()))?;
    let request = ready.packed_request(&bound, &exec_model)?;
    let request = match plan.depth {
        Some(depth) => dfid::request(request, depth, ready.max_set_size())
            .map_err(|e| Stop::Unsupported(e.to_string()))?,
        None => request,
    };
    let (prepared, keyed) = match (&exec_model, warm_cached) {
        (ExecModel::Cached(cached), Some((artifact, code))) => {
            let prepared =
                match prepare_cached_jit(cached, artifact, code, &request, &snap, compilation) {
                    Ok(prepared) => prepared,
                    Err(Run::Declined(why)) => return fallback(ready, why, tier0, output),
                    Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
                    Err(Run::NoCargo) => return Ok(report::Completion::NoCargo),
                };
            (prepared, None)
        }
        (ExecModel::Compiled(package), None) => {
            let keyed = cache_key.and_then(|key| key.bind(&input, package));
            // a warm check searches at once; a cold one first gives tier 0 its head start
            let warm = match engine {
                Engine::Jit => keyed.as_ref().and_then(crate::cache::Keyed::cached),
                Engine::Rustc => None,
            };
            if warm.is_some() {
                tier0.give_up();
            } else if let Some(settled) = tier0.cold(output) {
                return settled;
            }
            // a package or request the runner refuses never ran any of the model's code
            let prepared = match prepare(engine, package, &request, warm, keyed.as_ref(), output) {
                Ok(prepared) => prepared,
                Err(Run::Declined(why)) => return fallback(ready, why, tier0, output),
                Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
                Err(Run::NoCargo) => return Ok(report::Completion::NoCargo),
            };
            (prepared, keyed)
        }
        _ => return Err(Stop::Fault("inconsistent warm cache state".into())),
    };
    if let Some(settled) = tier0.before_search(output) {
        return settled;
    }
    let mut storage = plan.storage.clone();
    if !matches!(storage.table, Keys::Compact(_)) && !ready.bounded_by_slots() {
        storage.slots = None;
    }
    let (mut exit, traced_cached) =
        match run_with_traced_status(prepared, &storage, cache, keyed.as_ref(), output) {
            Ok(ran) => ran,
            Err(Run::Declined(why)) => return fallback(ready, why, tier0, output),
            Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
            Err(Run::NoCargo) => return Ok(report::Completion::NoCargo),
        };
    // drop the borrowed `Keyed` reference before mutating `exec_model` for arena installation
    drop(keyed);
    output.checkpoint = exit.checkpoint().cloned();
    if matches!(exit.claim().outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
        if !plan.storage.checkpoint.active() || output.checkpoint.is_none() {
            return Err(Stop::Fault("missing checkpoint evidence".into()));
        }
        return Ok(report::Completion::Paused);
    }
    let arena_bytes = exit.take_arena();
    if !matches!(exit.claim().outcome(), SearchExit::Stopped(_)) {
        exec_model
            .install_arena(arena_bytes.as_deref())
            .map_err(Stop::Fault)?;
        output.handles = uses_intern;
    }
    let index = exit.index();
    let liveness = exit.liveness().cloned();
    let (claim, registers, seen_states) = exit.into_parts();
    // after execution only the runner's own typed stop or a verified encoding limit may fall
    // back; a damaged runner or undecodable evidence stops rather than retry
    if let SearchExit::Stopped(stop) = claim.outcome() {
        if let ClaimStop::Fork { path } = &stop.reason {
            if !exec_model.matches_slots(&claim) {
                return Err(Stop::Fault("invalid fork path slots".into()));
            }
            exec_model
                .install_arena(arena_bytes.as_deref())
                .map_err(Stop::Fault)?;
            if !can_fallback {
                return match &exec_model {
                    ExecModel::Compiled(p) => {
                        report::fork_overflow(p.layout(), &|id| p.resolve_handle(id), path)
                    }
                    ExecModel::Cached(c) => {
                        report::fork_overflow(&c.layout, &|id| c.resolve_handle(id), path)
                    }
                };
            }
        }
        if matches!(stop.reason, ClaimStop::Capacity { .. }) && storage.slots.is_some() {
            output.hint = Some("Increase --slots or use a growing table");
        }
        let reason = claim_decline(engine, &stop.reason)?;
        return policy.decline(ready, plan, reason, tier0, output);
    }
    if let Some(InvariantOverflow {
        which,
        reason,
        path,
    }) = invariant_overflow(&claim, &exec_model)?
    {
        if can_fallback {
            let message = match reason {
                Some(trap) => format!(
                    "Encoding overflow evaluating invariant {} ({trap})",
                    which.name.as_str()
                ),
                None => "invariant encoding overflow".into(),
            };
            let why = Retry::Encoding { message, reason };
            return policy.decline(ready, plan, why, tier0, output);
        }
        if matches!(claim.outcome(), SearchExit::Dfid(_)) {
            let message = match reason {
                Some(trap) => format!(
                    "Encoding overflow evaluating invariant {} ({trap})",
                    which.name.as_str()
                ),
                None => format!(
                    "Encoding overflow evaluating invariant {}",
                    which.name.as_str()
                ),
            };
            return Ok(report::Completion::RunnerEncoding { message, reason });
        }
        let package = match exec_model {
            ExecModel::Compiled(package) => package,
            ExecModel::Cached(_) => {
                #[cfg(test)]
                test_support::record(&compile_counter);
                let mut package = compilation
                    .compile(&input)
                    .map_err(|e| Stop::Fault(format!("compile model for overflow trace: {e:?}")))?;
                package
                    .install_arena(arena_bytes.as_deref())
                    .map_err(Stop::Fault)?;
                package
            }
        };
        return report::overflow(&package, which, reason, path, stats_at(&claim)?);
    }
    if let Some(why) = before_decode(&ready, &exec_model, can_fallback) {
        return policy.decline(ready, plan, Retry::Unsettled(why), tier0, output);
    }
    let registers = match (registers, ready.prove_unused()) {
        (Registers::Unchanged {}, Some(proof)) => CompiledRegisters::Unused(proof),
        (Registers::Unchanged {}, None) => {
            // the search runs with no effects, so the registers are startup's
            let Ok(entries) = input
                .startup
                .registers
                .iter()
                .map(|(k, v)| v.clone().map(|v| (k.clone(), v)))
                .collect::<Result<Vec<_>, _>>()
            else {
                let why = Retry::Unsupported("noncanonical startup register".into());
                return policy.decline(ready, plan, why, tier0, output);
            };
            CompiledRegisters::Supplied(entries)
        }
        (other, _) => {
            return Err(Stop::Fault(format!(
                "the {} runner changed registers it may not: {other:?}",
                engine.name()
            )));
        }
    };
    let tree = &input.startup.tree;
    let seen = match (ready.prove_unused(), seen_states) {
        (Some(proof), _) => CompiledSeenStates::Unused(proof),
        (None, SeenStates::Recorded { states }) => CompiledSeenStates::Supplied(
            states
                .iter()
                .map(|s| exec_model.decode(tree, s))
                .collect::<Result<_, _>>()
                .map_err(|e| Stop::Fault(format!("decode the seen states: {e}")))?,
        ),
        (None, other) => {
            return Err(Stop::Fault(format!(
                "the {} runner kept no seen states: {other:?}",
                engine.name()
            )));
        }
    };
    let warm_meta = (matches!(engine, Engine::Jit)
        && matches!(request.search, warpspec_abi::wire::claim::Search::Bfs)
        && output.tlc.is_none()
        && plan.graph.is_none()
        && !plan.storage.checkpoint.active()
        && !input.startup.had_effects
        && !ready.startup_observed_run_config()
        && input.output.prints.is_empty()
        && !ready.has_user_finalizers()
        && !exec_model.has_runtime()
        && (!exec_model.has_intern_arena() || traced_cached)
        && ready.prove_unused::<warpspec_interp::Registers>().is_some()
        && ready
            .prove_unused::<warpspec_interp::SeenStates>()
            .is_some()
        && matches!(claim.outcome(), SearchExit::Bfs(BfsExit::Finished { .. })))
    .then(|| {
        let code_key = warm_code_key.as_ref()?;
        let messages = ready.startup_messages();
        let init_generated = match claim.outcome() {
            SearchExit::Bfs(BfsExit::Finished { totals, .. }) => totals.initial,
            _ => return None,
        };
        Some((
            code_key.clone(),
            ready.source_deps().clone(),
            crate::cache::WarmStartupMeta {
                code_key: code_key.to_string(),
                name: input.identity.name.clone(),
                modules: Vec::new(),
                absent_shadows: Vec::new(),
                message_modules: messages.modules,
                constant_invariants: messages.constant_invariants,
                state_properties: messages.state_properties,
                temporal: messages.temporal,
                notes: input.output.notes.clone(),
                under_symmetry: input.under_symmetry.map(|u| u.tableau.clone()),
                bounded_by_slots: ready.bounded_by_slots(),
                deadlock: request.deadlock,
                liveness: request.liveness,
                walk_actions: None,
                init_generated,
            },
        ))
    })
    .flatten();
    // a pass supplies totals directly. verification of a witness repeats Init
    // with effects deferred, so it cannot read even a register fixed at startup.
    // bind first so malformed claims never turn into interpreter retries
    let needs_registers = exec_model.init_replay() == InitReplay::LiveRegisters
        && !matches!(
            claim.outcome(),
            SearchExit::Bfs(BfsExit::Finished { .. } | BfsExit::Recorded(_))
                | SearchExit::Dfid(DfidExit::Finished { .. })
        );
    let bound = ready.bind_packed_claim(&bound, &exec_model, claim, registers, seen)?;
    if needs_registers {
        return policy.decline(
            ready,
            plan,
            Retry::Unsupported(
                "verifying this witness requires a TLC register read in Init".into(),
            ),
            tier0,
            output,
        );
    }
    let (run, verified) = ready.accept_claim(bound)?;
    output.index = index;
    output.liveness = liveness;
    let finished = run.finish(verified)?;
    if matches!(finished.report.verdict, warpspec_interp::Verdict::Passed)
        && effects.is_some_and(CheckEffects::is_unclaimed)
        && finished.report.possible.is_none()
        && finished.report.finalized.is_none()
        && finished.report.dump.is_none()
        && finished.report.coverage.is_none()
        && finished.report.prints.is_empty()
        && finished.report.regs.is_empty()
        && !finished.report.changed_world
        && finished.report.trace.is_none()
        && finished.report.init_diagnostic.is_none()
        && finished.report.messages.evaluation.is_none()
        && let (Some(store), Some((code_key, source_deps, meta))) = (cache, warm_meta)
    {
        store.write_warm_startup(opts, &code_key, &source_deps, meta);
    }
    Ok(report::Completion::finished(finished))
}

/// Why a compiled runner gave no exit
pub(crate) enum Run {
    /// Refused before any of the model's code ran, which the interpreter may answer instead
    Declined(String),
    /// The runner ran and failed, or gave evidence that cannot be admitted
    Failed(String),
    /// Nothing here can compile the runner
    NoCargo,
}

impl From<JitError> for Run {
    fn from(e: JitError) -> Self {
        use crate::runner::native::Refusal;
        match e {
            JitError::Lowering(_) | JitError::Refused(Refusal::Width(_)) => {
                Self::Declined(e.to_string())
            }
            JitError::Host(_)
            | JitError::Compile(_)
            | JitError::Probe
            | JitError::Target(_)
            | JitError::Refused(
                Refusal::Request(_) | Refusal::Model { .. } | Refusal::Words { .. },
            ) => Self::Failed(e.to_string()),
        }
    }
}

impl From<rustc::Refused> for Run {
    fn from(e: rustc::Refused) -> Self {
        match e {
            rustc::Refused::Emit(_) => Self::Declined(e.to_string()),
            rustc::Refused::Probe | rustc::Refused::Target(_) | rustc::Refused::Request(_) => {
                Self::Failed(e.to_string())
            }
        }
    }
}

/// A compiled image and the cache entry it came from
type CachedImage = (warpspec_cranelift::wscode::Artifact, crate::cache::CodeUse);

/// A package and request `engine`'s runner admitted, before any of the model's code runs
enum Prepared {
    /// Native code, with the cache entry that holds it if any
    Jit(Box<JitRun>, Option<crate::cache::CodeUse>),
    Rustc(rustc::Source),
}

/// `package` made ready for `request` on `engine`, its native code `warm`'s where the caller
/// already read it from the cache, else from the cache entry `keyed` names when there is one
fn prepare(
    engine: Engine,
    package: &CompiledPackage,
    request: &ClaimRequest,
    warm: Option<CachedImage>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    output: &mut report::Output,
) -> Result<Prepared, Run> {
    prepare_inner(engine, package, request, warm, keyed, false, output)
}

/// As [`prepare`], compiling and caching trace walks alongside the JIT image for simulation
/// walks that run `TraceWalk::Ordered`
fn prepare_with_traced(
    engine: Engine,
    package: &CompiledPackage,
    request: &ClaimRequest,
    warm: Option<CachedImage>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    output: &mut report::Output,
) -> Result<Prepared, Run> {
    prepare_inner(engine, package, request, warm, keyed, true, output)
}

fn prepare_inner(
    engine: Engine,
    package: &CompiledPackage,
    request: &ClaimRequest,
    warm: Option<CachedImage>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    include_traced: bool,
    output: &mut report::Output,
) -> Result<Prepared, Run> {
    let building = Instant::now();
    match engine {
        Engine::Jit => {
            let mut used = None;
            let image = || {
                let (artifact, code) = warm.or_else(|| {
                    let keyed = keyed?;
                    if include_traced {
                        keyed.image_with_traced()
                    } else {
                        keyed.image()
                    }
                })?;
                used = Some(code);
                Some(artifact)
            };
            let jit = JitRun::with_image(package, request, image)?;
            if !used.as_ref().is_some_and(|code| code.hit) {
                output.spent_building(building.elapsed());
            }
            Ok(Prepared::Jit(Box::new(jit), used))
        }
        Engine::Rustc => Ok(Prepared::Rustc(rustc::prepare(package, request)?)),
    }
}

/// The exit of `prepared`'s run on `storage`, decoded and bound to its request, with the
/// rustc runner built under the cache entry `keyed` names when there is one
fn run(
    prepared: Prepared,
    storage: &Storage,
    cache: Option<&crate::cache::Store>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    output: &mut report::Output,
) -> Result<HostExit, Run> {
    run_with_traced_status(prepared, storage, cache, keyed, output).map(|(exit, _)| exit)
}

/// As [`run`], also reporting whether the cached `.wscode` entry now carries compiled trace walks
fn run_with_traced_status(
    prepared: Prepared,
    storage: &Storage,
    cache: Option<&crate::cache::Store>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    output: &mut report::Output,
) -> Result<(HostExit, bool), Run> {
    match prepared {
        Prepared::Jit(jit, used) => {
            output.start(Path::Compiled(Engine::Jit));
            let had_traced = jit.has_traced();
            if !had_traced && cache.is_some_and(crate::cache::Store::keeps_images) && used.is_some()
            {
                jit.capture_traced();
            }
            let drivers = progress::drivers();
            let exit = jit
                .search_with(storage)
                .map_err(|e| Run::Failed(format!("the JIT runner failed: {e}")))?;
            drop(drivers);
            let internal_stop = matches!(
                exit.claim().outcome(),
                SearchExit::Stopped(warpspec_abi::wire::claim::EngineStop {
                    reason: ClaimStop::Internal { .. },
                    ..
                })
            );
            let traced_cached = if had_traced {
                true
            } else if !internal_stop
                && let Some(traced) = jit.take_built_traced()
                && let (Some(store), Some(code)) = (cache, used.as_ref())
            {
                store.persist_traced(&code.key, traced, keyed.map(crate::cache::Keyed::package))
            } else {
                false
            };
            output.cached(used);
            Ok((exit, traced_cached))
        }
        Prepared::Rustc(source) => {
            output.start(Path::Compiled(Engine::Rustc));
            let take = progress::active().then_some(progress::runner_line as TakeLine);
            let run = |runner: &rustc::Runner, cwd: &std::path::Path| {
                let exit = runner.run_watched(cwd, storage, take);
                progress::pause();
                exit
            };
            let failed = |e: color_eyre::Report| match e.is::<rustc::NoCargo>() {
                true => Run::NoCargo,
                false => Run::Failed(format!("the rustc runner failed: {e:#}")),
            };
            let cwd = std::env::current_dir().map_err(|e| failed(e.into()))?;
            if let Some(keyed) = keyed.filter(|k| k.keeps_runners()) {
                let building = Instant::now();
                let held = keyed.runner(&source).map_err(failed)?;
                if !held.code.hit {
                    output.spent_building(building.elapsed());
                }
                let exit = run(&held.runner, &cwd).map_err(failed)?;
                output.cached(Some(held.code.clone()));
                return Ok((exit, false));
            }
            let building = Instant::now();
            let scratch = crate::cache::RunnerDir::build_scratch(cache, &source).map_err(failed)?;
            output.spent_building(building.elapsed());
            run(&scratch.runner, &cwd)
                .map_err(failed)
                .map(|exit| (exit, false))
        }
    }
}

struct InvariantOverflow<'c> {
    which: &'c Check,
    reason: Option<warpspec_abi::TrapReason>,
    path: report::OverflowPath<'c>,
}

/// The invariant whose evaluation left the compiled encoding, its optional typed trap reason,
/// and the claim's path to the state it failed on, when that is how the claim's search ended
fn invariant_overflow<'c>(
    claim: &'c ExitClaim,
    package: &dyn PackedModel,
) -> Result<Option<InvariantOverflow<'c>>, Stop> {
    let broken = || Stop::Fault("a malformed encoding overflow claim".into());
    enum OverflowOutcome<'a> {
        Init(&'a InitExit),
        History(&'a ExpansionExit),
        Stop(&'a ExpansionStop),
    }
    let outcome = match claim.outcome() {
        SearchExit::Bfs(BfsExit::InitFailure(e)) | SearchExit::Dfid(DfidExit::InitFailure(e)) => {
            OverflowOutcome::Init(e)
        }
        SearchExit::Bfs(BfsExit::ExpansionFailure(e))
        | SearchExit::Dfid(DfidExit::ExpansionFailure(e)) => OverflowOutcome::History(e),
        SearchExit::Bfs(BfsExit::ExpansionStop(e)) => OverflowOutcome::Stop(e),
        _ => return Ok(None),
    };
    match outcome {
        OverflowOutcome::Init(InitExit {
            failure:
                InitFault::Check(InitialCheck::Invariant {
                    which,
                    fate: Fate::Kept,
                    predicate: Predicate::EncodingOverflow { reason },
                }),
            checked,
            ..
        }) => {
            let last = checked.last().ok_or_else(broken)?;
            Ok(Some(InvariantOverflow {
                which,
                reason: *reason,
                path: report::OverflowPath {
                    states: vec![last.state.clone()],
                    steps: vec![],
                    pruned: None,
                },
            }))
        }
        OverflowOutcome::History(ExpansionExit {
            history,
            failure:
                ExpansionFault::Check(SuccessorCheck::Invariant {
                    which,
                    fate,
                    predicate: Predicate::EncodingOverflow { reason },
                }),
            ..
        }) => {
            if !package.matches_slots(claim) {
                return Err(broken());
            }
            let last = history.rows.len().checked_sub(1).ok_or_else(broken)?;
            let failing = history.rows[last].emissions.last().ok_or_else(broken)?;
            // the discovery chain from the failing row's parent back to its root
            let mut states = vec![];
            let mut steps = vec![];
            let mut row = last;
            loop {
                let id = usize::try_from(history.rows.get(row).ok_or_else(broken)?.parent)
                    .map_err(|_| broken())?;
                match claim.discovery(id).ok_or_else(broken)? {
                    Discovery::Root(i) => {
                        states.push(history.roots.get(i).ok_or_else(broken)?.state.clone());
                        break;
                    }
                    Discovery::Successor {
                        row: parent,
                        emission,
                    } => {
                        let step = history
                            .rows
                            .get(parent)
                            .and_then(|r| r.emissions.get(emission))
                            .ok_or_else(broken)?;
                        states.push(step.candidate.state.clone());
                        steps.push(&step.occurrence);
                        row = parent;
                    }
                }
            }
            states.reverse();
            steps.reverse();
            let pruned = match fate {
                Fate::Kept => {
                    states.push(failing.candidate.state.clone());
                    steps.push(&failing.occurrence);
                    None
                }
                Fate::Pruned => Some((&failing.occurrence, failing.candidate.state.clone())),
                // a seen state was checked when it was first found
                Fate::Seen => return Err(broken()),
            };
            Ok(Some(InvariantOverflow {
                which,
                reason: *reason,
                path: report::OverflowPath {
                    states,
                    steps,
                    pruned,
                },
            }))
        }
        OverflowOutcome::Stop(ExpansionStop {
            path,
            failure:
                ExpansionFault::Check(SuccessorCheck::Invariant {
                    which,
                    fate,
                    predicate: Predicate::EncodingOverflow { reason },
                }),
            ..
        }) => {
            if !package.matches_slots(claim) {
                return Err(broken());
            }
            let failing = path.last.emissions.last().ok_or_else(broken)?;
            let mut states = Vec::with_capacity(path.steps.len() + 2);
            let mut steps = Vec::with_capacity(path.steps.len() + 1);
            states.push(path.root_state.clone());
            for step in &path.steps {
                states.push(step.state.clone());
                steps.push(&step.occurrence);
            }
            let pruned = match fate {
                Fate::Kept => {
                    states.push(failing.candidate.state.clone());
                    steps.push(&failing.occurrence);
                    None
                }
                Fate::Pruned => Some((&failing.occurrence, failing.candidate.state.clone())),
                // a seen state was checked when it was first found
                Fate::Seen => return Err(broken()),
            };
            Ok(Some(InvariantOverflow {
                which,
                reason: *reason,
                path: report::OverflowPath {
                    states,
                    steps,
                    pruned,
                },
            }))
        }
        _ => Ok(None),
    }
}

/// The compiled search's counts where its claim stopped
fn stats_at(claim: &ExitClaim) -> Result<Stats, Stop> {
    let ClosingTotals::Bfs(t) = claim.unverified_totals() else {
        return Err(Stop::Fault(
            "an encoding overflow claim without totals".into(),
        ));
    };
    let (initial, widest) = claim.history_widths();
    Ok(Stats {
        init: Some(InitCount {
            generated: t.initial,
            distinct: initial,
        }),
        generated: t.generated,
        distinct: t.distinct,
        depth: t.diameter,
        queue: t.queue,
        widest_level: widest,
        workers: None,
        dispatch: claim.dispatch(),
        seconds: 0.0,
    })
}

#[cfg(test)]
mod tests;
