//! Decide which search can run before it can produce any effects
use crate::{
    report,
    request::{Backend, Cache, Cpu, Effects, Features, Mode, Output, Request, Storage, Table},
    runner::{
        canonical,
        jit::{JitError, JitRun},
        rustc,
    },
};
use std::{path::PathBuf, process::ExitCode};
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::claim::{
    BfsExit, Check, Discovery, ExitClaim, ExpansionExit, ExpansionFault, InitExit, InitFault,
    InitialCheck, Predicate, Request as ClaimRequest, SearchExit, SuccessorCheck,
};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledPackage, DeclineReason,
    EffectGrant, lower::LowerError, types::GenerationLimit,
};
use warpspec_host::{HostExit, Registers, SeenStates};
use warpspec_interp::{
    self as interp, CompiledRegisters, CompiledSeenStates, InitCount, Options, ReadyRun, Recorded,
    RunConfig, StartupOutcome, Stats, Stop,
};
use warpspec_lir::VerifiedModule;
use warpspec_trace::PrunedEnd;

enum Refusal {
    Search(&'static str),
    Storage(&'static str),
    Feature(&'static str),
}

impl Refusal {
    fn stop(self) -> Stop {
        let (kind, flag) = match self {
            Self::Search(f) => ("search mode", f),
            Self::Storage(f) => ("storage mode", f),
            Self::Feature(f) => ("option", f),
        };
        Stop::Unsupported(format!("{kind} {flag} is not supported"))
    }
}

struct Plan {
    slots: Option<u64>,
}

fn preflight(r: &Request) -> Result<Plan, Refusal> {
    match &r.mode {
        Mode::Bfs => (),
        Mode::Continue => return Err(Refusal::Search("--continue")),
        Mode::Dfid(_) => return Err(Refusal::Search("--dfid")),
        Mode::Walk(w) => {
            return Err(Refusal::Search(if w.generate {
                "--generate"
            } else {
                "--simulate"
            }));
        }
    }
    let slots = match r.storage.table {
        Table::Growing => None,
        Table::Fixed(n) => Some(n),
        Table::Compact { .. } => return Err(Refusal::Storage("--compact")),
    };
    if r.storage.spill.is_some() {
        return Err(Refusal::Storage("--spill"));
    }
    if r.storage.live_spill_ram.is_some() {
        return Err(Refusal::Storage("WARPSPEC_LIVE_SPILL_RAM"));
    }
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
        unsafe_symmetry_liveness,
        trace_limit,
        dump_dot,
        dump_states,
        coverage,
        diff_trace,
        dump_trace_json,
        dump_trace_tla,
        build_only,
        gpu_report,
    } = &r.features;
    for (requested, flag) in [
        (*gpu_report, "--gpu-report"),
        (*build_only, "--build-only"),
        (*install_nvrtc, "--install-nvrtc"),
        (gpu_device.is_some(), "--gpu-device"),
        (frontier.is_some(), "--frontier"),
        (*fp128, "--fp128"),
        (*no_dense_bitmap, "--no-dense-bitmap"),
        (auto_ram.is_some(), "--auto-ram"),
        (checkpoint.is_some(), "--checkpoint"),
        (recover.is_some(), "--recover"),
        (checkpoint_interval.is_some(), "--checkpoint-interval"),
        (*unsafe_symmetry_liveness, "--unsafe-symmetry-liveness"),
        (trace_limit.is_some(), "--trace-limit"),
        (dump_dot.is_some(), "--dump-dot"),
        (dump_states.is_some(), "--dump-states"),
        (*coverage, "--coverage"),
        (*diff_trace, "--diff-trace"),
        (dump_trace_json.is_some(), "--dump-trace-json"),
        (dump_trace_tla.is_some(), "--dump-trace-tla"),
    ] {
        if requested {
            return Err(Refusal::Feature(flag));
        }
    }
    Ok(Plan { slots })
}

pub(super) const BOUNDED_REASON: &str = "fixed table capacity or parallel search";

pub(crate) fn check(mut r: Request) -> ExitCode {
    tier0::one_heap_under_an_address_limit();
    let mut output = report::Output::new(&r);
    let mut startup_prints = vec![];
    let plan = match preflight(&r) {
        Ok(plan) => plan,
        Err(reason) => {
            let mut stop = reason.stop();
            if let Backend::Gpu { cuda } = r.backend {
                stop = eligibility::mode_without_cpu(cuda, stop.message(), &mut output);
            }
            return output.show(Err(stop), startup_prints);
        }
    };
    r.options.slots = plan.slots;
    let bounded = r.options.slots.is_some() || r.options.workers > 1;
    let cache = match crate::cache::Store::for_check(&r) {
        Ok(cache) => cache,
        Err(e) => return output.show(Err(Stop::Unsupported(e.to_string())), startup_prints),
    };
    let mut race = tier0::Race::begin(&r);
    let run = interp::startup(
        &r.spec,
        &r.cfg,
        RunConfig::recorded(r.options, tier0::search_limits()),
        |outcome| match outcome {
            StartupOutcome::Settled(done) => {
                if let Backend::Gpu { cuda } = r.backend {
                    startup_prints = done.prints;
                    Err(eligibility::mode(
                        cuda,
                        "startup settled the check before GPU search",
                        &mut output,
                    ))
                } else {
                    Ok(report::Completion::Answer(Box::new(
                        report::Answer::settled(done),
                    )))
                }
            }
            StartupOutcome::Ready(ready) => {
                startup_prints = ready.startup_prints();
                let engines = Engines {
                    cache: cache.as_ref(),
                    tier0: &mut race,
                };
                eligibility::dispatch(ready, r.backend, bounded, r.compile, engines, &mut output)
            }
        },
    );
    output.show(run, startup_prints)
}

#[derive(Clone, Copy)]
pub(crate) enum Engine {
    Jit,
    Rustc,
}

impl Engine {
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

/// What the CPU engines of one check share: its code cache and tier 0's probe
pub(crate) struct Engines<'a> {
    pub(crate) cache: Option<&'a crate::cache::Store>,
    pub(crate) tier0: &'a mut tier0::Race,
}

pub(crate) enum Path {
    Device(crate::device::Backend, String),
    Compiled(Engine),
    Interpreter,
    Fallback(String),
}

fn interpret(
    ready: ReadyRun<'_, Recorded>,
    why: Option<String>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    output.start(why.map_or(Path::Interpreter, Path::Fallback));
    let (run, exit) = ready.search()?;
    Ok(report::Completion::finished(run.finish(exit)?))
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
        ready: ReadyRun<'_, Recorded>,
        reason: Stop,
        tier0: &mut tier0::Race,
        output: &mut report::Output,
    ) -> Result<report::Completion, Stop> {
        if !self.permits_fallback() {
            return Err(reason);
        }
        let why = reason.message().to_owned();
        if let Some(answer) = tier0.fallback(&why, output) {
            return Ok(answer);
        }
        interpret(ready, Some(why), output)
    }
}

fn execute(
    ready: ReadyRun<'_, Recorded>,
    cpu: Cpu,
    bounded: bool,
    opts: CompileOptions,
    engines: Engines<'_>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let Engines { cache, tier0 } = engines;
    let policy = match cpu {
        Cpu::Interp => return interpret(ready, None, output),
        Cpu::Auto => Policy::PreferJit,
        Cpu::Jit => Policy::Require(Engine::Jit),
        Cpu::Rustc => Policy::Require(Engine::Rustc),
    };
    let fallback = |ready, why, tier0: &mut tier0::Race, output: &mut report::Output| {
        policy.decline(ready, Stop::Unsupported(why), tier0, output)
    };
    if bounded {
        return fallback(ready, BOUNDED_REASON.into(), tier0, output);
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
    let package = match pipeline::compile(&input, opts) {
        Ok(p) => p,
        // no state exists for a runner; let the original Init walk report its exact fault
        Err(LowerError::Declined(DeclineReason::InitialEvaluation)) => {
            return interpret(ready, None, output);
        }
        Err(LowerError::Declined(DeclineReason::Encoding { name, limit })) => {
            return Ok(report::Completion::Encoding { name, limit });
        }
        Err(LowerError::Declined(d @ DeclineReason::Budget { limit, .. })) => {
            let stop = Stop::Limit(d.to_string());
            return match limit {
                GenerationLimit::Automatic(_) => policy.decline(ready, stop, output),
                GenerationLimit::Requested(_) => Err(stop),
            };
        }
        Err(LowerError::Declined(DeclineReason::ResourceLimit { stop, .. }))
            if !policy.permits_fallback() =>
        {
            return Err(Stop::Limit(stop.to_string()));
        }
        Err(LowerError::Declined(d)) => return fallback(ready, d.to_string(), tier0, output),
        Err(LowerError::Internal(e)) => {
            return Err(Stop::Unsupported(format!("compiler defect: {e}")));
        }
    };
    let model = package
        .lir()
        .ok_or_else(|| Stop::Unsupported("probe in verdict search".into()))?;
    let layout = package.layout();
    if model.meta.view
        || model.meta.init.is_empty()
        || !model.meta.init_pruned.is_empty()
        || model.meta.init_stop.is_some()
    {
        return fallback(
            ready,
            "unsupported initial states or VIEW".into(),
            tier0,
            output,
        );
    }
    let bound = ready
        .bind_input(&input)
        .ok_or_else(|| Stop::Unsupported("the compiler input is not this run's".into()))?;
    let request = ready.claim_request_words(&bound, model.meta.words)?;
    let engine = match policy {
        Policy::PreferJit => Engine::Jit,
        Policy::Require(engine) => engine,
    };
    // a warm check searches at once; a cold one first gives tier 0 its head start
    let image = match engine {
        Engine::Jit => cache.and_then(|store| store.cached(&input, opts, &package)),
        Engine::Rustc => None,
    };
    if image.is_some() {
        tier0.warm();
    } else if let Some(answer) = tier0.cold(output) {
        return Ok(answer);
    }
    // a package or request the runner refuses never ran any of the model's code
    let exit = match run(
        engine,
        &package,
        &request,
        cache,
        || image.or_else(|| cache.and_then(|store| store.artifact(&input, opts, &package))),
        tier0,
        output,
    ) {
        Ok(exit) => exit,
        Err(Run::Declined(why)) => return fallback(ready, why, tier0, output),
        Err(Run::Failed(why)) => return Err(Stop::Unsupported(why)),
        Err(Run::Answered(answer)) => return Ok(*answer),
    };
    let (claim, registers, seen_states) = exit.into_parts();
    // after execution only the runner's own typed stop or a verified encoding limit may fall
    // back; a damaged runner or undecodable evidence stops rather than retry
    if let SearchExit::Stopped(stop) = claim.outcome() {
        let why = format!("the {} runner stopped: {:?}", engine.name(), stop.reason);
        return policy.decline(ready, Stop::Unsupported(why), tier0, output);
    }
    if let Some((which, path)) = invariant_overflow(&claim, model)? {
        if policy.permits_fallback() {
            return fallback(ready, "invariant encoding overflow".into(), tier0, output);
        }
        return report::overflow(layout, which, path, stats_at(&claim)?);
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
                return fallback(ready, "noncanonical startup register".into(), tier0, output);
            };
            CompiledRegisters::Supplied(entries)
        }
        (other, _) => {
            return Err(Stop::Unsupported(format!(
                "the {} runner changed registers it may not: {other:?}",
                engine.name()
            )));
        }
    };
    let tree = &input.startup.tree;
    let decode = |state: &[u64]| canonical(layout, tree, state);
    let seen = match (ready.prove_unused(), seen_states) {
        (Some(proof), _) => CompiledSeenStates::Unused(proof),
        (None, SeenStates::Recorded { states }) => CompiledSeenStates::Supplied(
            states
                .iter()
                .map(|s| decode(s))
                .collect::<Result<_, _>>()
                .map_err(|e| Stop::Unsupported(format!("decode the seen states: {e}")))?,
        ),
        (None, other) => {
            return Err(Stop::Unsupported(format!(
                "the {} runner kept no seen states: {other:?}",
                engine.name()
            )));
        }
    };
    let bound =
        ready.bind_packed_claim(&bound, model.meta.words, claim, registers, seen, decode)?;
    let (run, verified) = ready.accept_claim(bound)?;
    Ok(report::Completion::finished(run.finish(verified)?))
}

/// Why a compiled runner gave no exit
enum Run {
    /// Refused before any of the model's code ran, which the interpreter may answer instead
    Declined(String),
    /// The runner ran and failed, or gave evidence that cannot be admitted
    Failed(String),
    /// Tier 0 answered before the runner ran any of the model's code
    Answered(Box<report::Completion>),
}

/// The exit of `engine`'s run of `package` for `request`, decoded and bound to the request
fn run(
    engine: Engine,
    package: &CompiledPackage,
    request: &ClaimRequest,
    cache: Option<&crate::cache::Store>,
    image: impl FnOnce() -> Option<warpspec_cranelift::wscode::Artifact>,
    tier0: &mut tier0::Race,
    output: &mut report::Output,
) -> Result<HostExit, Run> {
    let answered = |answer| Run::Answered(Box::new(answer));
    match engine {
        Engine::Jit => {
            let jit = JitRun::with_image(package, request, image).map_err(|e| match e {
                JitError::Host(_) => Run::Failed(format!("the JIT runner failed: {e}")),
                _ => Run::Declined(e.to_string()),
            })?;
            if let Some(answer) = tier0.before_search(output) {
                return Err(answered(answer));
            }
            output.start(Path::Compiled(engine));
            jit.search()
                .map_err(|e| Run::Failed(format!("the JIT runner failed: {e}")))
        }
        Engine::Rustc => {
            let source =
                rustc::prepare(package, request).map_err(|e| Run::Declined(e.to_string()))?;
            if let Some(answer) = tier0.before_search(output) {
                return Err(answered(answer));
            }
            output.start(Path::Compiled(engine));
            let failed =
                |e: color_eyre::Report| Run::Failed(format!("the rustc runner failed: {e:#}"));
            let work = crate::cache::RunnerDir::open(cache).map_err(failed)?;
            let runner = source.build(work.path()).map_err(failed)?;
            let cwd = std::env::current_dir().map_err(|e| failed(e.into()))?;
            let exit = runner.run(&cwd);
            // the runner answers only this run's random identity, so no other check, now or
            // later, can use its directory; keeping it would add a runner to the cache per check
            if let Some(dir) = runner.path().parent() {
                let _ = std::fs::remove_dir_all(dir);
            }
            exit.map_err(failed)
        }
    }
}

/// The invariant whose evaluation left the compiled encoding, and the claim's path to the
/// state it failed on, when that is how the claim's search ended
fn invariant_overflow<'c>(
    claim: &'c ExitClaim,
    model: &VerifiedModule,
) -> Result<Option<(&'c Check, report::OverflowPath)>, Stop> {
    let broken = || Stop::Unsupported("a malformed encoding overflow claim".into());
    match claim.outcome() {
        SearchExit::Bfs(BfsExit::InitFailure(InitExit {
            failure:
                InitFault::Check(InitialCheck::Invariant {
                    which,
                    fate: Fate::Kept,
                    predicate: Predicate::EncodingOverflow {},
                }),
            checked,
            ..
        })) => {
            let last = checked.last().ok_or_else(broken)?;
            Ok(Some((
                which,
                report::OverflowPath {
                    states: vec![last.state.clone()],
                    slots: vec![],
                    pruned: None,
                },
            )))
        }
        SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
            history,
            failure:
                ExpansionFault::Check(SuccessorCheck::Invariant {
                    which,
                    fate,
                    predicate: Predicate::EncodingOverflow {},
                }),
        })) => {
            // the physical slot that builds a TLC action's successors, first in Next's order
            let slot = |action: u32| {
                model
                    .meta
                    .tlc_action_ids
                    .iter()
                    .position(|&a| a == action)
                    .and_then(|s| u32::try_from(s).ok())
                    .ok_or_else(broken)
            };
            let last = history.rows.len().checked_sub(1).ok_or_else(broken)?;
            let failing = history.rows[last].emissions.last().ok_or_else(broken)?;
            // the discovery chain from the failing row's parent back to its root
            let mut states = vec![];
            let mut slots = vec![];
            let mut row = last;
            loop {
                match claim.discovery(row).ok_or_else(broken)? {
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
                        slots.push(slot(step.occurrence.slot)?);
                        row = parent;
                    }
                }
            }
            states.reverse();
            slots.reverse();
            let at = slot(failing.occurrence.slot)?;
            let pruned = match fate {
                Fate::Kept => {
                    states.push(failing.candidate.state.clone());
                    slots.push(at);
                    None
                }
                Fate::Pruned => Some((
                    PrunedEnd::Successor {
                        slot: at,
                        it: failing.occurrence.cursor.clone(),
                    },
                    failing.candidate.state.clone(),
                )),
                // a seen state was checked when it was first found
                Fate::Seen => return Err(broken()),
            };
            Ok(Some((
                which,
                report::OverflowPath {
                    states,
                    slots,
                    pruned,
                },
            )))
        }
        _ => Ok(None),
    }
}

/// The compiled search's counts where its claim stopped
fn stats_at(claim: &ExitClaim) -> Result<Stats, Stop> {
    let ClosingTotals::Bfs(t) = claim.unverified_totals() else {
        return Err(Stop::Unsupported(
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
        seconds: 0.0,
    })
}

// the TLC entry point already resolved module paths and JVM properties
pub(crate) fn tlc_check(
    spec: PathBuf,
    cfg: Option<PathBuf>,
    options: Options,
    cpu: Cpu,
    gpu: bool,
    (json, no_trace): (bool, bool),
    compile: CompileOptions,
) -> ExitCode {
    debug_assert!(options.slots.is_none());
    let cache = match Cache::parse(None, None, false, &|key| std::env::var_os(key)) {
        Ok(cache) => cache,
        Err(message) => {
            return crate::request::show_usage_error(&crate::request::UsageError { message, json });
        }
    };
    check(Request {
        cfg: cfg.unwrap_or_else(|| spec.with_extension("cfg")),
        spec,
        mode: Mode::Bfs,
        storage: Storage {
            table: Table::Growing,
            spill: None,
            live_spill_ram: None,
        },
        backend: if gpu {
            Backend::Gpu { cuda: None }
        } else {
            Backend::Cpu(cpu)
        },
        effects: Effects {
            output: Output::new(json, false),
            no_trace,
            cache,
        },
        options,
        compile,
        features: Features::default(),
    })
}
