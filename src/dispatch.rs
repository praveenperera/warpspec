//! Decide which search can run before it can produce any effects
use crate::{
    report,
    request::{Backend, Cpu, Features, Mode, Request, Table},
    runner::{
        jit::{JitError, JitRun},
        rustc,
    },
};
use std::process::ExitCode;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::claim::{
    BfsExit, Check, Discovery, ExitClaim, ExpansionExit, ExpansionFault, InitExit, InitFault,
    InitialCheck, Predicate, Request as ClaimRequest, SearchExit, Stop as ClaimStop,
    SuccessorCheck,
};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledPackage, DeclineReason,
    EffectGrant, lower::LowerError, types::GenerationLimit,
};
use warpspec_host::{HostExit, Registers, SeenStates};
use warpspec_interp::{
    self as interp, CompiledRegisters, CompiledSeenStates, InitCount, LiveEffects, PackedModel,
    ReadyRun, RunConfig, StartupOutcome, Stats, Stop,
};

mod effects;
pub(crate) use effects::CheckEffects;

enum Refusal {
    Search(&'static str),
    Storage(&'static str),
    Feature(&'static str),
}

impl Refusal {
    fn stop(self, tlc: bool) -> Stop {
        let (kind, flag) = match self {
            Self::Search(f) => ("search mode", f),
            Self::Storage(f) => ("storage mode", f),
            Self::Feature(f) => ("option", f),
        };
        let flag = if tlc {
            match flag {
                "--checkpoint-interval" => "-checkpoint",
                "--dump-dot" | "--dump-states" => "-dump",
                "--dump-trace-json" | "--dump-trace-tla" => "-dumpTrace",
                "--diff-trace" => "-difftrace",
                _ => flag.strip_prefix('-').unwrap_or(flag),
            }
        } else {
            flag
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
        checkpoint: _,
        checkpoint_interval: _,
        recover: _,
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

pub(crate) fn check(r: Request) -> ExitCode {
    let output = report::Output::new(&r);
    check_with_output(r, output)
}

pub(crate) fn check_with_output(mut r: Request, mut output: report::Output) -> ExitCode {
    // held for the whole check, so an upgrade waits for it and one that finished first stops it
    // before it reads or writes the cache or runs compiled code
    let pinned = match crate::install::Pinned::acquire() {
        Ok(pinned) => pinned,
        Err(e) => return output.replaced(&e),
    };
    let mut startup_prints = vec![];
    if let Err(err) = output.storage.checkpoint.validate() {
        return output.stop(Stop::Unsupported(err.to_string()));
    }
    let plan = match preflight(&r) {
        Ok(plan) => plan,
        Err(reason) => {
            let mut stop = reason.stop(output.tlc.is_some());
            if let Backend::Gpu { cuda } = r.backend {
                stop = eligibility::mode_without_cpu(cuda, &stop.message(), &mut output);
            }
            return output.stop(stop);
        }
    };
    if let Some(tlc) = output.tlc.as_mut()
        && let Err(code) = tlc.create_user_files()
    {
        return code;
    }
    r.options.slots = plan.slots;
    let bounded = r.options.slots.is_some() || r.options.workers > 1;
    let cache = match crate::cache::Store::for_check(&r, &pinned) {
        Ok(cache) => cache,
        Err(e) => return output.stop(Stop::Fault(e.to_string())),
    };
    let effects = match CheckEffects::new() {
        Ok(owner) => owner,
        Err(e) => return output.stop(Stop::Fault(format!("the check's effects: {e}"))),
    };
    // the one machine runs startup live, then searches or binds a compiled search's claim and
    // runs the finalizers, all through this owner
    let run = interp::startup(
        &r.spec,
        &r.cfg,
        RunConfig {
            grant: effects.grant(),
            limits: Default::default(),
            options: r.options,
        },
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
                    Ok(report::Completion::settled(done))
                }
            }
            StartupOutcome::Ready(ready) => {
                startup_prints = ready.startup_prints();
                // the TLC protocol needs the run's own events, not just a compiled verdict
                if output.tlc.is_some() && ready.needs_tlc_runtime() {
                    return interpret(ready, None, &mut output);
                }
                if output.storage.checkpoint.active() {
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
                    return execute(ready, cpu, bounded, r.compile, cache.as_ref(), &mut output);
                }
                eligibility::dispatch(
                    ready,
                    r.backend,
                    bounded,
                    r.compile,
                    cache.as_ref(),
                    &mut output,
                )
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
    fn name(self) -> &'static str {
        match self {
            Self::Jit => "JIT",
            Self::Rustc => "rustc",
        }
    }
}

#[path = "device/eligibility.rs"]
pub(crate) mod eligibility;

pub(crate) enum Path {
    Device(crate::device::Backend, String),
    Compiled(Engine),
    Interpreter,
    Fallback(String),
}

fn interpret(
    ready: ReadyRun<'_, LiveEffects>,
    why: Option<String>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    if output.storage.checkpoint.active() {
        return Err(Stop::Unsupported(why.unwrap_or_else(|| {
            "checkpoint recovery requires a compiled CPU search".into()
        })));
    }
    output.start(why.map_or(Path::Interpreter, Path::Fallback));
    let (run, exit) = ready.search()?;
    Ok(report::Completion::finished(run.finish(exit)?))
}

enum Retry {
    Unsupported(String),
    Limit(String),
}

enum Policy {
    PreferJit,
    Require(Engine),
}

impl Policy {
    fn permits_fallback(&self) -> bool {
        matches!(self, Self::PreferJit)
    }

    fn decline(
        &self,
        ready: ReadyRun<'_, LiveEffects>,
        reason: Retry,
        output: &mut report::Output,
    ) -> Result<report::Completion, Stop> {
        let reason = match reason {
            Retry::Unsupported(why) => Stop::Unsupported(why),
            Retry::Limit(why) => Stop::Limit(why),
        };
        if self.permits_fallback() {
            return interpret(ready, Some(reason.message().into_owned()), output);
        }
        Err(reason)
    }
}

pub(crate) fn lower_decline(error: LowerError) -> Result<DeclineReason, Stop> {
    match error {
        LowerError::Declined(reason) => Ok(reason),
        LowerError::Internal(message) => Err(Stop::Fault(format!("compiler defect: {message}"))),
    }
}

fn claim_decline(engine: Engine, reason: &ClaimStop) -> Result<Retry, Stop> {
    let why = format!("the {} runner stopped: {reason:?}", engine.name());
    match reason {
        ClaimStop::Internal { message } => Err(Stop::Fault(message.as_str().into())),
        ClaimStop::Refusal { .. } => Ok(Retry::Unsupported(why)),
        ClaimStop::Capacity { .. } | ClaimStop::Encoding { .. } => Ok(Retry::Limit(why)),
    }
}

fn execute(
    ready: ReadyRun<'_, LiveEffects>,
    cpu: Cpu,
    bounded: bool,
    opts: CompileOptions,
    cache: Option<&crate::cache::Store>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let policy = match cpu {
        Cpu::Interp => return interpret(ready, None, output),
        Cpu::Auto => Policy::PreferJit,
        Cpu::Jit => Policy::Require(Engine::Jit),
        Cpu::Rustc => Policy::Require(Engine::Rustc),
    };
    let fallback = |ready, why, output| policy.decline(ready, Retry::Unsupported(why), output);
    if bounded {
        return fallback(ready, BOUNDED_REASON.into(), output);
    }
    let snap = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = e.to_string();
            return fallback(ready, why, output);
        }
    };
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let input = match snap.compiler_input(request) {
        Ok(i) => i,
        Err(e) => return fallback(ready, e.to_string(), output),
    };
    let mut package = match pipeline::compile(&input, opts) {
        Ok(p) => p,
        Err(error) => match lower_decline(error)? {
            // no state exists for a runner; let the original Init walk report its exact fault
            DeclineReason::InitialEvaluation => {
                return interpret(ready, None, output);
            }
            DeclineReason::Encoding { name, limit } => {
                return Ok(report::Completion::Encoding { name, limit });
            }
            d @ DeclineReason::Budget { limit, .. } => {
                let why = d.to_string();
                return match limit {
                    GenerationLimit::Automatic(_) => {
                        policy.decline(ready, Retry::Limit(why), output)
                    }
                    GenerationLimit::Requested(_) => Err(Stop::Limit(why)),
                };
            }
            DeclineReason::ResourceLimit { stop, .. } if !policy.permits_fallback() => {
                return Err(Stop::Limit(stop.to_string()));
            }
            d @ DeclineReason::UnsupportedEffect { .. } if !policy.permits_fallback() => {
                let (run, exit) = ready.initial_before_refusal(d.to_string())?;
                output.start(Path::Interpreter);
                return Ok(report::Completion::finished(run.finish(exit)?));
            }
            d => return fallback(ready, d.to_string(), output),
        },
    };
    let model = package
        .lir()
        .ok_or_else(|| Stop::Fault("probe in verdict search".into()))?;
    let uses_intern = package.layout().uses_intern();
    if model.meta.view
        || model.meta.init.is_empty()
        || !model.meta.init_pruned.is_empty()
        || model.meta.init_stop.is_some()
    {
        return fallback(ready, "unsupported initial states or VIEW".into(), output);
    }
    let bound = ready
        .bind_input(&input)
        .ok_or_else(|| Stop::Fault("the compiler input is not this run's".into()))?;
    let request = ready.packed_request(&bound, &package)?;
    let engine = match policy {
        Policy::PreferJit => Engine::Jit,
        Policy::Require(engine) => engine,
    };
    let keyed = cache.and_then(|store| store.keyed(&input, opts, &package));
    // a package or request the runner refuses never ran any of the model's code
    let mut exit = match run(engine, &package, &request, cache, keyed.as_ref(), output) {
        Ok(exit) => exit,
        Err(Run::Declined(why)) => return fallback(ready, why, output),
        Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
    };
    output.checkpoint = exit.checkpoint().cloned();
    if matches!(exit.claim().outcome(), SearchExit::Bfs(BfsExit::Paused(_))) {
        if !output.storage.checkpoint.active() || output.checkpoint.is_none() {
            return Err(Stop::Fault("missing checkpoint evidence".into()));
        }
        return Ok(report::Completion::Paused);
    }
    if !matches!(exit.claim().outcome(), SearchExit::Stopped(_)) {
        package
            .install_arena(exit.take_arena().as_deref())
            .map_err(Stop::Fault)?;
        output.handles = uses_intern;
    }
    let (claim, registers, seen_states) = exit.into_parts();
    // after execution only the runner's own typed stop or a verified encoding limit may fall
    // back; a damaged runner or undecodable evidence stops rather than retry
    if let SearchExit::Stopped(stop) = claim.outcome() {
        return policy.decline(ready, claim_decline(engine, &stop.reason)?, output);
    }
    if let Some((which, path)) = invariant_overflow(&claim, &package)? {
        if policy.permits_fallback() {
            return fallback(ready, "invariant encoding overflow".into(), output);
        }
        return report::overflow(&package, which, path, stats_at(&claim)?);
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
                return fallback(ready, "noncanonical startup register".into(), output);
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
                .map(|s| package.decode(tree, s))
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
    let bound = ready.bind_packed_claim(&bound, &package, claim, registers, seen)?;
    let (run, verified) = ready.accept_claim(bound)?;
    Ok(report::Completion::finished(run.finish(verified)?))
}

/// Why a compiled runner gave no exit
pub(crate) enum Run {
    /// Refused before any of the model's code ran, which the interpreter may answer instead
    Declined(String),
    /// The runner ran and failed, or gave evidence that cannot be admitted
    Failed(String),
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

/// The exit of `engine`'s run of `package` for `request`, decoded and bound to the request,
/// with its compiled code from the cache entry `keyed` names when there is one
fn run(
    engine: Engine,
    package: &CompiledPackage,
    request: &ClaimRequest,
    cache: Option<&crate::cache::Store>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    output: &mut report::Output,
) -> Result<HostExit, Run> {
    match engine {
        Engine::Jit => {
            let mut used = None;
            let image = || {
                let (artifact, code) = keyed?.image()?;
                used = Some(code);
                Some(artifact)
            };
            let jit = JitRun::with_image(package, request, image).map_err(Run::from)?;
            output.start(Path::Compiled(engine));
            let exit = jit
                .search_with(&output.storage)
                .map_err(|e| Run::Failed(format!("the JIT runner failed: {e}")))?;
            output.cached(used);
            Ok(exit)
        }
        Engine::Rustc => {
            let source = rustc::prepare(package, request).map_err(Run::from)?;
            output.start(Path::Compiled(engine));
            let failed =
                |e: color_eyre::Report| Run::Failed(format!("the rustc runner failed: {e:#}"));
            let cwd = std::env::current_dir().map_err(|e| failed(e.into()))?;
            if let Some(keyed) = keyed.filter(|k| k.keeps_runners()) {
                let held = keyed.runner(&source).map_err(failed)?;
                let exit = held
                    .runner
                    .run_with(&cwd, &output.storage)
                    .map_err(failed)?;
                output.cached(Some(held.code.clone()));
                return Ok(exit);
            }
            // a runner nothing keeps runs from a directory of its own, which no other check
            // building the same code can remove or replace while it runs
            let work = crate::cache::RunnerDir::open(cache).map_err(failed)?;
            let scratch = tempfile::tempdir().map_err(|e| failed(e.into()))?;
            let runner = source
                .build_into(work.path(), |built, _| {
                    let exe = scratch
                        .path()
                        .join(format!("runner{}", std::env::consts::EXE_SUFFIX));
                    std::fs::copy(built, &exe)?;
                    Ok(exe)
                })
                .map_err(failed)?;
            runner.run_with(&cwd, &output.storage).map_err(failed)
        }
    }
}

/// The invariant whose evaluation left the compiled encoding, and the claim's path to the
/// state it failed on, when that is how the claim's search ended
fn invariant_overflow<'c>(
    claim: &'c ExitClaim,
    package: &CompiledPackage,
) -> Result<Option<(&'c Check, report::OverflowPath<'c>)>, Stop> {
    let broken = || Stop::Fault("a malformed encoding overflow claim".into());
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
                    steps: vec![],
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
            Ok(Some((
                which,
                report::OverflowPath {
                    states,
                    steps,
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
        seconds: 0.0,
    })
}

#[cfg(test)]
mod tests;
