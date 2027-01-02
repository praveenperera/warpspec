//! Bind each walk to one startup and publish only the verified result
use super::effects::searched;
use super::policy::{FallbackDecision, Policy};
use super::warm::keep::{Candidate, Cold, Searched};
use super::{
    CPU_REQUEST, CheckEffects, CpuOnly, ExecModel, Fallback, FallbackKind, MayInterpret, Path,
    Prepared, Route, Run, Source, TraceWalks, TrapStage, cpu_plan, eligibility, report,
};
use crate::cache::{WarmJit, WarmLookup};
use crate::request::{Backend, Cpu, Depth, Request, Seed, Walk};
use std::hash::{BuildHasher, Hasher, RandomState};
use std::process::ExitCode;
use std::time::Instant;
use warpspec_abi::wire::claim::{InitialCheck, Predicate, SearchExit, WalkEnd, WalkInit};
use warpspec_gen::pipeline::CompileOptions;
use warpspec_host::{Registers, SeenStates, WalkFound, WalkHandoff};
use warpspec_interp::{
    self as interp, LiveEffects, Options, ReadyRun, RunConfig, SimOptions, StartupOutcome, Stop,
    WalkKind, WalkPlan,
};

pub(super) fn check(
    r: Request,
    plan: WalkPlan,
    cpu_option: Option<CpuOnly>,
    mut output: report::Output,
    effects: &std::sync::Arc<CheckEffects>,
    cache: Option<&crate::cache::Store>,
) -> ExitCode {
    // nothing shares the printer before its search starts
    if let Some(tlc) = output.tlc.as_mut().and_then(std::sync::Arc::get_mut) {
        tlc.simulation_seed = Some(plan.options.startup_seed as i64);
    }
    let mut prints = Vec::new();
    let model = eligibility::Modeled {
        compile: r.compile,
        spec: &r.spec,
        libraries: r.options.clone(),
        cache: &r.effects.cache,
    };
    let config = RunConfig {
        grant: effects.grant(),
        limits: Default::default(),
        options: r.options,
    };
    output.reached(report::Stage::Startup);
    let result = interp::startup_walk(&r.spec, &r.cfg, config, plan, |started| match started {
        StartupOutcome::Settled(done) => {
            if let Backend::Gpu { cuda } = r.backend {
                let found = output.settled_message(&done);
                prints = done.prints.into_values();
                Err(eligibility::mode(
                    cuda,
                    &format!("startup settled the check before the GPU walks: {found}"),
                    &mut output,
                ))
            } else {
                Ok(report::Completion::settled(done))
            }
        }
        StartupOutcome::Ready(ready) => {
            output.reached(report::Stage::Search);
            prints = ready.startup_prints().into_values();
            output.report_progress(&ready);
            eligibility::dispatch_walks(
                ready,
                r.backend,
                cpu_option,
                &model,
                cache,
                &mut output,
                |ready, cpu, output| execute(ready, cpu, r.compile, cache, effects, output),
            )
        }
    });
    output.show(result, prints, effects)
}

/// The walks `w` asks for, drawing a seed where it fixes none
pub(super) fn plan(w: Walk, options: &Options, tlc: bool) -> Result<WalkPlan, Stop> {
    let (seed, replay) = match w.seed {
        Seed::Random => (
            RandomState::new().build_hasher().finish() & ((1 << 53) - 1),
            None,
        ),
        Seed::Fixed { seed, replay } => (seed, replay),
    };
    if let Some(id) = replay
        && id >= w.traces
    {
        return Err(Stop::Unsupported(format!(
            "--replay {id}: the run walks behaviors 0 to {}",
            w.traces - 1
        )));
    }
    let workers = options.workers;
    Ok(WalkPlan {
        kind: if w.generate {
            WalkKind::Generate
        } else {
            WalkKind::Simulate
        },
        configured_traces: w.configured_traces.unwrap_or(w.traces as i64),
        aril: w.aril,
        options: SimOptions {
            traces: w.traces,
            depth: match w.depth {
                Depth::Unlimited => i32::MAX as u64,
                Depth::Steps(n) => u64::from(n),
            },
            seed: warpspec_abi::walk::behavior_seed(seed, w.aril),
            startup_seed: seed,
            replay,
            refuse_draws: tlc && options.seed.is_some(),
            file: w.file,
            workers,
            per_worker: Some(w.traces / u64::from(workers)),
        },
    })
}

fn execute(
    ready: ReadyRun<'_, LiveEffects>,
    cpu: Cpu,
    opts: CompileOptions,
    cache: Option<&crate::cache::Store>,
    effects: &CheckEffects,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    let Some(policy) = Policy::of(cpu, Ok(MayInterpret::walks()), false) else {
        output.record_fallback(FallbackKind::Routed(Route::Interpreter));
        output.start(Path::Interpreter);
        return ready.walk().map(report::Completion::finished);
    };
    let retry =
        |ready: ReadyRun<'_, LiveEffects>, fallback: Fallback, output: &mut report::Output| {
            output.record_fallback(fallback.kind);
            let fallback = match policy.decide(fallback) {
                FallbackDecision::Stop(stop) => return stop,
                FallbackDecision::Interpret(_, fallback) => fallback,
            };
            output.start(Path::Fallback(fallback.clone()));
            match ready.walk() {
                Ok(done) => Ok(report::Completion::finished(done)),
                Err(stop) => super::took_over(fallback, stop),
            }
        };
    let decline = |ready: ReadyRun<'_, LiveEffects>, why: String, output: &mut report::Output| {
        retry(ready, Fallback::runner(why), output)
    };
    if ready.transcript_needs_interpreter() {
        return retry(
            ready,
            Fallback::new(
                FallbackKind::Routed(Route::TlcRuntime),
                "this walk requires the interpreter for random or host values".into(),
            ),
            output,
        );
    }
    let snap = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = Fallback::startup(e);
            return retry(ready, why, output);
        }
    };
    let input = match snap.compiler_input(CPU_REQUEST) {
        Ok(i) => i,
        Err(e) => {
            return retry(ready, Fallback::startup(&e), output);
        }
    };
    let compilation = cpu_plan(opts);
    let cache_key = crate::engine::input_key(cache, &ready, &input, opts);
    let image_key = cache_key.as_ref().map(|key| key.key().clone());
    let source = match cache_key
        .as_ref()
        .map_or(WarmLookup::Miss, |key| key.warm_jit(&input, opts))
    {
        // multi-action walks run `TraceWalk::Ordered`; upgrade a BFS-only cache entry once so
        // subsequent warm simulations load precompiled trace walks directly
        WarmLookup::Hit(warm)
            if warm.model.meta.tlc_action_ids.len() <= 1
                || !warm.model.has_slots()
                || warm.artifact.model.has_traced() =>
        {
            output.generated_cached(&warm.model);
            Source::Cached(warm)
        }
        WarmLookup::Hit(_) | WarmLookup::Miss | WarmLookup::BudgetExceeded => {
            let generating = Instant::now();
            #[cfg(test)]
            super::test_support::record(&super::test_support::current_counter());
            let package = match compilation.compile(&input) {
                Ok(p) => p,
                Err(e) => {
                    let reason = super::lower_decline(e)?;
                    let kind = FallbackKind::from(&reason);
                    output.record_decline(&reason);
                    if let Some(stop) = policy.limited(&reason) {
                        return stop;
                    }
                    return retry(ready, Fallback::new(kind, reason.to_string()), output);
                }
            };
            output.generated(&package, generating.elapsed());
            Source::Generated(Box::new(package))
        }
    };
    let Walkable { init, supported } = Walkable::of(&source)?;
    if !supported {
        return decline(
            ready,
            "compiled walks check no state under VIEW".into(),
            output,
        );
    }
    let bound = ready
        .bind_input(&input)
        .ok_or_else(|| Stop::Fault("foreign simulation input".into()))?;
    let request = ready.walk_request(&bound, source.model())?;
    let storage = warpspec_host::Storage::default();
    let (mut exec_model, ran) = match source {
        Source::Cached(warm) => {
            let WarmJit {
                artifact,
                model,
                code,
            } = *warm;
            let ran =
                super::prepare_cached_jit(&model, artifact, code, &request, &snap, compilation)
                    .and_then(|prepared| prepared.run(&storage, cache, None, output));
            (ExecModel::Cached(Box::new(model)), ran)
        }
        Source::Generated(package) => {
            let keyed = cache_key.and_then(|key| key.bind(&input, &package));
            let traces = match package.lir() {
                Some(m) if m.meta.tlc_action_ids.len() > 1 && m.shape().is_some() => {
                    TraceWalks::InImage
                }
                Some(_) | None => TraceWalks::OnDemand,
            };
            let warm = keyed.as_ref().and_then(|keyed| match traces {
                TraceWalks::InImage => keyed.cached_with_traced(),
                TraceWalks::OnDemand => keyed.cached(),
            });
            let ran = Prepared::of(&package, &request, warm, keyed.as_ref(), traces, output)
                .and_then(|prepared| prepared.run(&storage, cache, keyed.as_ref(), output));
            drop(keyed);
            (ExecModel::Compiled(package), ran)
        }
    };
    let mut exit = match ran {
        Ok(ran) => ran.exit,
        Err(Run::Declined(why)) => return decline(ready, why, output),
        Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
    };
<<<<<<< HEAD
    if let Some(fault) = exit.walk_fault() {
        let names = match &exec_model {
            ExecModel::Compiled(p) => {
                &p.lir()
                    .ok_or_else(|| Stop::Fault("missing walk module".into()))?
                    .meta
                    .invariant_names
            }
            ExecModel::Cached(c) => &c.meta.invariant_names,
        };
        let which = &fault.which;
        if fault.generated <= init.generated
            || names.get(which.index as usize).map(String::as_str) != Some(which.name.as_str())
        {
||||||| 3e86a7b80
    if let Some(fault) = exit.walk_fault() {
        let names = match &exec_model {
            ExecModel::Compiled(p) => {
                &p.lir()
                    .ok_or_else(|| Stop::Fault("missing walk module".into()))?
                    .meta
                    .invariant_names
            }
            ExecModel::Cached(c) => &c.meta.invariant_names,
        };
        let which = &fault.which;
        if fault.generated <= init_generated
            || names.get(which.index as usize).map(String::as_str) != Some(which.name.as_str())
        {
=======
    let behaviors = exit.take_behaviors();
    let arena = exit.take_arena();
    if let Some(handoff) = exit.walk_handoff() {
        if handoff.before.initial != init.generated {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            return Err(Stop::Fault(
                "walk handoff does not match the compiled model".into(),
            ));
        }
<<<<<<< HEAD
        let finished = ready.walk()?;
        if !matches!(&finished.report.verdict, interp::Verdict::InvariantError {
            invariant, at: interp::InvariantErrorAt::Successor(_), ..
        } if invariant == which.name.as_str())
            || !finished.simulation.as_ref().is_some_and(|simulation| {
                let replay = &simulation.stats;
                replay.initial == Some((init.generated, init.distinct))
                    && replay.states_generated == fault.generated
                    && replay.failing_trace == Some(fault.behavior)
            })
        {
||||||| 3e86a7b80
        let finished = ready.walk()?;
        if !matches!(&finished.report.verdict, interp::Verdict::InvariantError {
            invariant, at: interp::InvariantErrorAt::Successor(_), ..
        } if invariant == which.name.as_str())
            || !finished.simulation.as_ref().is_some_and(|simulation| {
                let replay = &simulation.stats;
                replay.initial == Some((init_generated, init_generated))
                    && replay.states_generated == fault.generated
                    && replay.failing_trace == Some(fault.behavior)
            })
        {
=======
        if !behaviors.is_empty() {
            exec_model
                .install_arena(arena.as_deref())
                .map_err(Stop::Fault)?;
        }
        let resume = interp::Resume {
            behavior: handoff.behavior,
            before: handoff.before,
        };
        let finished = ready.resume_walk(&bound, &exec_model, resume, &behaviors)?;
        if !confirmed(handoff, &finished) {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            return Err(Stop::Fault(
                "compiled walk disagrees with the interpreter's".into(),
            ));
        }
        return Ok(report::Completion::finished(finished));
    }
    if !matches!(exit.claim().outcome(), SearchExit::Stopped(_)) {
        exec_model
            .install_arena(arena.as_deref())
            .map_err(Stop::Fault)?;
    }
    let (claim, registers, seen) = exit.into_parts();
    if let SearchExit::Stopped(stop) = claim.outcome() {
<<<<<<< HEAD
        let reason = super::claim_decline(engine, &stop.reason, &storage, output)?;
||||||| 3e86a7b80
        let reason = super::claim_decline(engine, &stop.reason, output)?;
=======
        let reason = super::claim_decline(&stop.reason, exec_model.places(), output)?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        let reason = super::name_symmetry(&ready, reason);
        return retry(ready, reason, output);
    }
    if !matches!(seen, SeenStates::NotTracked {}) {
        return Err(Stop::Fault(
            "unexpected compiled walk lookup evidence".into(),
        ));
    }
    let done = match registers {
        Registers::Unchanged {} => None,
        made @ (Registers::Recorded(_) | Registers::Unavailable {}) => {
            match searched(&ready, &input, made)? {
                Ok(done) => Some(done),
                Err(why) => return retry(ready, why, output),
            }
        }
    };
    if let SearchExit::Simulate(exit) = claim.outcome()
        && let WalkEnd::Init(WalkInit::Check {
            failure:
                InitialCheck::Invariant {
                    which,
                    predicate: Predicate::EncodingOverflow { reason },
                    ..
                },
            ..
        }) = &exit.end
    {
        let stage = Some(TrapStage::Invariant);
        let trap = reason.map(|trap| exec_model.places().trap(trap, stage));
        let why = report::invariant_overflow(which.name.as_str(), trap.as_ref());
        return retry(
            ready,
            Fallback::new(FallbackKind::encoding(*reason, stage), why),
            output,
        );
    }
    let cold = Cold {
        ready: &ready,
        input: &input,
        request: &request,
        model: &exec_model,
        image: image_key.as_ref(),
        searched: Searched::Walks,
    };
    let warm = Candidate::of(&cold, &claim, output);
    if let Some((_, why)) = super::before_decode(&ready, &exec_model, policy.may_interpret()) {
        return retry(ready, why, output);
    }
<<<<<<< HEAD
    let finished = ready.accept_walk(&bound, &exec_model, init, claim)?;
||||||| 3e86a7b80
    let finished = ready.accept_walk(&bound, &exec_model, init_generated, claim)?;
=======
    let finished = ready.accept_walk(&bound, &exec_model, init, claim, done, &behaviors)?;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    if let (Some(warm), Some(store)) = (warm, cache) {
        warm.keep(&finished, effects, store, opts);
    }
    let evidence = report::SearchEvidence {
        handles: exec_model.uses_intern(),
        ..Default::default()
    };
    Ok(report::Completion::searched(finished, evidence))
}

/// Whether the interpreter ends the handed-over behavior with what compiled code found there
fn confirmed(handoff: &WalkHandoff, finished: &interp::FinalReport) -> bool {
    use interp::{InvariantErrorAt, PropertyKind, Verdict};
    let verdict = &finished.report.verdict;
    let same = match &handoff.found {
        WalkFound::Undecided => return true,
        WalkFound::InitialProperty(which) => matches!(
            verdict,
            Verdict::PropertyViolated { kind: PropertyKind::Initial, property } if property == which.name.as_str()
        ),
        WalkFound::InvariantRaised { which, generated } => {
            finished
                .simulation
                .as_ref()
                .is_some_and(|s| s.stats.states_generated == *generated)
                && matches!(
                    verdict,
                    Verdict::InvariantError { invariant, at: InvariantErrorAt::Successor(_), .. }
                        if invariant == which.name.as_str()
                )
        }
        WalkFound::ActionProperty(which) => matches!(
            verdict,
            Verdict::PropertyViolated { kind: PropertyKind::Action | PropertyKind::SafetyTemporal, property }
                if property == which.name.as_str()
        ),
        WalkFound::TemporalProperty(which) => matches!(
            verdict,
            Verdict::LivenessViolated { properties, .. }
                if properties.names().any(|name| name == which.name.as_str())
        ),
    };
    let ended = finished
        .simulation
        .as_ref()
        .and_then(|s| s.stats.failing_trace);
    let at = match &handoff.found {
        // TLC reads these before its first behavior, whichever one is replayed
        WalkFound::InitialProperty(_) => 0,
        WalkFound::Undecided
        | WalkFound::InvariantRaised { .. }
        | WalkFound::ActionProperty(_)
        | WalkFound::TemporalProperty(_) => handoff.behavior,
    };
    same && ended == Some(at)
}

/// What a model lets compiled walks do, read the same way from either origin
struct Walkable {
    init: interp::InitCount,
<<<<<<< HEAD
    /// Whether the walks need no more than safety checks and Init's complete vector
||||||| 3e86a7b80
    init_generated: u64,
    /// Whether the walks need no more than safety checks and Init's complete vector
=======
    /// Whether the walks can check the model's every property
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    supported: bool,
}

impl Walkable {
    fn of(source: &Source) -> Result<Self, Stop> {
<<<<<<< HEAD
        let (meta, safety) = match source {
||||||| 3e86a7b80
        Ok(match source {
=======
        let (meta, unsupported) = match source {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            Source::Generated(package) => {
                let lir = package
                    .lir()
                    .ok_or_else(|| Stop::Fault("probe in simulation".into()))?;
<<<<<<< HEAD
                let safety = !package.checks_liveness()
                    && matches!(lir.live, warpspec_lir::ir::Liveness::Off);
                (&lir.meta, safety)
||||||| 3e86a7b80
                Self {
                    init_generated: lir.meta.init_generated,
                    supported: !package.checks_liveness()
                        && matches!(lir.live, warpspec_lir::ir::Liveness::Off)
                        && lir.meta.walkable_init(),
                }
=======
                let unsupported = matches!(lir.live, warpspec_lir::ir::Liveness::Unsupported(_));
                (&lir.meta, unsupported)
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            }
            Source::Cached(warm) => {
<<<<<<< HEAD
                let safety = !warm.model.checks_liveness && warm.model.meta.liveness.is_none();
                (warm.artifact.model.meta(), safety)
||||||| 3e86a7b80
            Source::Cached(warm) => Self {
                init_generated: warm.model.meta.init_generated,
                supported: !warm.model.checks_liveness
                    && warm.model.meta.liveness.is_none()
                    && warm.artifact.model.meta().walkable_init(),
=======
                let unsupported = warm.model.checks_liveness && warm.model.meta.liveness.is_none();
                (warm.artifact.model.meta(), unsupported)
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            }
        };
        let (generated, distinct) = meta.init_counts();
        Ok(Self {
            init: interp::InitCount {
                generated,
                distinct,
            },
<<<<<<< HEAD
            supported: safety && meta.walkable_init(),
||||||| 3e86a7b80
=======
            supported: !meta.view && !unsupported,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        })
    }
}
