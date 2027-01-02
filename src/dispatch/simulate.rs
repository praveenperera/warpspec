//! Bind each walk to one startup and publish only the verified result
use super::effects::searched;
use super::policy::{FallbackDecision, Policy};
use super::warm::keep::{Candidate, Cold, Searched};
use super::{
    CPU_REQUEST, CheckEffects, CpuOnly, Engine, ExecModel, Fallback, FallbackKind, MayInterpret,
    Path, Route, Run, Source, TraceWalks, TrapStage, eligibility, report,
};
use crate::cache::{WarmJit, WarmLookup};
use crate::request::{Backend, Cpu, Depth, Request, Seed, Walk};
use std::hash::{BuildHasher, Hasher, RandomState};
use std::process::ExitCode;
use std::time::Instant;
use warpspec_abi::wire::claim::{
    ExitClaim, InitialCheck, Predicate, SearchExit, WalkEnd, WalkInit,
};
use warpspec_gen::pipeline::CompileOptions;
use warpspec_host::{Registers, SeenStates};
use warpspec_interp::{
    self as interp, FinalReport, LiveEffects, Options, ReadyRun, RunConfig, SimOptions,
    StartupOutcome, Stop, WalkKind, WalkPlan,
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
                r.compile,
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
    let Some(policy) = Policy::of(cpu, Ok(MayInterpret::walks())) else {
        output.record_fallback(FallbackKind::Routed(Route::Interpreter));
        output.start(Path::Interpreter);
        return ready.walk().map(report::Completion::finished);
    };
    let engine = policy.engine();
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
    // the interpreter writes the files, so compiled walks would only add to its work
    if ready.writes_behavior_files() && policy.may_interpret().is_some() {
        return retry(
            ready,
            Fallback::new(
                FallbackKind::Routed(Route::BehaviorFiles),
                "the interpreter writes a behavior trace file for each walk".into(),
            ),
            output,
        );
    }
    if ready.transcript_needs_interpreter() {
        return retry(ready, Fallback::new(FallbackKind::Routed(Route::TlcRuntime), "this walk requires the interpreter for random or host values, properties or seeded draws".into()), output);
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
    let compilation = engine.compilation(opts);
    let cache_key = engine.input_key(cache, &ready, &input, opts);
    let image_key = engine.image(cache_key.as_ref());
    let source = match engine.warm(cache_key.as_ref(), &input, opts) {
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
                    output.record_fallback(kind);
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
    let Walkable {
        init_generated,
        supported,
    } = Walkable::of(&source)?;
    if !supported {
        return decline(
            ready,
            "compiled walks require safety checks and a complete initial vector without VIEW"
                .into(),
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
                    .and_then(|prepared| super::run(prepared, &storage, cache, None, output));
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
            let warm = match engine {
                Engine::Jit => keyed.as_ref().and_then(|keyed| match traces {
                    TraceWalks::InImage => keyed.cached_with_traced(),
                    TraceWalks::OnDemand => keyed.cached(),
                }),
                Engine::Rustc => None,
            };
            let ran = super::prepare(
                engine,
                &package,
                &request,
                warm,
                keyed.as_ref(),
                traces,
                output,
            )
            .and_then(|prepared| super::run(prepared, &storage, cache, keyed.as_ref(), output));
            drop(keyed);
            (ExecModel::Compiled(package), ran)
        }
    };
    let mut exit = match ran {
        Ok(ran) => ran.exit,
        Err(Run::Declined(why)) => return decline(ready, why, output),
        Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
        Err(Run::NoCargo) => return Ok(report::Completion::NoCargo),
    };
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
            return Err(Stop::Fault(
                "walk fault does not match the compiled model".into(),
            ));
        }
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
            return Err(Stop::Fault(
                "walk invariant error disagrees with replay".into(),
            ));
        }
        return Ok(report::Completion::finished(finished));
    }
    if !matches!(exit.claim().outcome(), SearchExit::Stopped(_)) {
        exec_model
            .install_arena(exit.take_arena().as_deref())
            .map_err(Stop::Fault)?;
    }
    let (claim, registers, seen) = exit.into_parts();
    if let SearchExit::Stopped(stop) = claim.outcome() {
        let reason = super::claim_decline(engine, &stop.reason, output)?;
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
            match searched(&ready, &input, made, engine)? {
                Ok(done) => Some(done),
                Err(why) => return retry(ready, why, output),
            }
        }
    };
    if let SearchExit::Simulate(exit) = claim.outcome()
        && let WalkEnd::Init(WalkInit::Check {
            failure:
                InitialCheck::Invariant {
                    predicate: Predicate::EncodingOverflow { reason },
                    ..
                },
            ..
        }) = &exit.end
    {
        let why = "initial invariant outside the compiled encoding".into();
        return retry(
            ready,
            Fallback::new(
                FallbackKind::encoding(*reason, Some(TrapStage::Invariant)),
                why,
            ),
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
    let finished = if ready.writes_behavior_files() {
        drop(done);
        written(ready, &claim)?
    } else {
        ready.accept_walk(&bound, &exec_model, init_generated, claim, done)?
    };
    if let (Some(warm), Some(store)) = (warm, cache) {
        warm.keep(&finished, effects, store, opts);
    }
    let evidence = report::SearchEvidence {
        handles: exec_model.uses_intern(),
        ..Default::default()
    };
    Ok(report::Completion::searched(finished, evidence))
}

/// The answer to compiled walks whose behaviors go to files. The interpreter walks each again to
/// write it, makes the effects of the walks, and has to end as `claim` says they did
fn written(ready: ReadyRun<'_, LiveEffects>, claim: &ExitClaim) -> Result<FinalReport, Stop> {
    let SearchExit::Simulate(claimed) = claim.outcome() else {
        return Err(Stop::Fault("a walk claimed another search".into()));
    };
    let finished = ready.walk()?;
    let agrees = finished.simulation.as_ref().is_some_and(|walks| {
        let (walked, claimed_stats) = (&walks.stats, &claimed.stats);
        walked.traces_completed == claimed_stats.completed_walks
            && match claimed.end {
                WalkEnd::Completed => {
                    walked.failing_trace.is_none()
                        && walked.states_generated == claimed_stats.generated
                        && walked.max_depth_reached == claimed_stats.max_depth_reached
                }
                // workers past the failing behavior may have generated more states
                WalkEnd::EmptyInit
                | WalkEnd::AllPrunedInit
                | WalkEnd::Init(_)
                | WalkEnd::Failure { .. }
                | WalkEnd::TemporalEvalError { .. }
                | WalkEnd::Lasso(_)
                | WalkEnd::SafetyTemporal { .. } => {
                    !matches!(finished.report.verdict, interp::Verdict::Passed)
                }
            }
    });
    match agrees {
        true => Ok(finished),
        false => Err(Stop::Fault(
            "compiled walks disagree with the walks written to files".into(),
        )),
    }
}

/// What a model lets compiled walks do, read the same way from either origin
struct Walkable {
    init_generated: u64,
    /// Whether the walks need no more than safety checks and Init's complete vector
    supported: bool,
}

impl Walkable {
    fn of(source: &Source) -> Result<Self, Stop> {
        Ok(match source {
            Source::Generated(package) => {
                let lir = package
                    .lir()
                    .ok_or_else(|| Stop::Fault("probe in simulation".into()))?;
                Self {
                    init_generated: lir.meta.init_generated,
                    supported: !package.checks_liveness()
                        && matches!(lir.live, warpspec_lir::ir::Liveness::Off)
                        && lir.meta.walkable_init(),
                }
            }
            Source::Cached(warm) => Self {
                init_generated: warm.model.meta.init_generated,
                supported: !warm.model.checks_liveness
                    && warm.model.meta.liveness.is_none()
                    && warm.artifact.model.meta().walkable_init(),
            },
        })
    }
}
