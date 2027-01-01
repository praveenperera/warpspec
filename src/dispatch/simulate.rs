//! Bind each walk to one startup and publish only the verified result
use super::{
    CheckEffects, CpuOnly, Engine, Fallback, FallbackKind, Path, Route, Run, TrapStage,
    eligibility, report,
};
use crate::request::{Backend, Cpu, Depth, Request, Seed, Walk};
use std::hash::{BuildHasher, Hasher, RandomState};
use std::process::ExitCode;
use std::time::Instant;
use warpspec_abi::wire::claim::{InitialCheck, Predicate, SearchExit, WalkEnd, WalkInit};
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
    types::GenerationLimit,
};
use warpspec_host::{Registers, SeenStates};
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
    if cpu == Cpu::Interp {
        output.record_fallback(FallbackKind::Routed(Route::Interpreter));
        output.start(Path::Interpreter);
        return ready.walk().map(report::Completion::finished);
    }
    let engine = if cpu == Cpu::Rustc {
        Engine::Rustc
    } else {
        Engine::Jit
    };
    let retry =
        |ready: ReadyRun<'_, LiveEffects>, fallback: Fallback, output: &mut report::Output| {
            if cpu != Cpu::Auto {
                output.record_fallback(fallback.kind);
                return fallback.into_forced();
            }
            output.start(Path::Fallback(fallback.clone()));
            match ready.walk() {
                Ok(done) => Ok(report::Completion::finished(done)),
                Err(stop) => super::took_over(fallback, stop),
            }
        };
    let decline = |ready: ReadyRun<'_, LiveEffects>, why: String, output: &mut report::Output| {
        retry(ready, Fallback::runner(why), output)
    };
    if ready.writes_behavior_files() {
        return retry(
            ready,
            Fallback::new(
                FallbackKind::Routed(Route::BehaviorFiles),
                "compiled walks do not emit behavior trace files".into(),
            ),
            output,
        );
    }
    if ready.needs_tlc_runtime() {
        return retry(ready, Fallback::new(FallbackKind::Routed(Route::TlcRuntime), "this walk requires the interpreter for TLC runtime operations, properties or seeded draws".into()), output);
    }
    let snap = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = Fallback::startup(e);
            return retry(ready, why, output);
        }
    };
    let input = match snap.compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
        EffectGrant::Denied,
    ))) {
        Ok(i) => i,
        Err(e) => {
            return retry(ready, Fallback::startup(&e), output);
        }
    };
    let compilation = engine.compilation(opts);
    let wants_cache_key = cache.is_some_and(|store| match engine {
        Engine::Jit => store.keeps_images(),
        Engine::Rustc => store.keeps_runners(),
    });
    let cache_key = wants_cache_key
        .then(|| cache.and_then(|store| store.input_key(ready.source_deps(), &input, compilation)))
        .flatten();
    let warm_code_key = matches!(engine, Engine::Jit)
        .then(|| cache_key.as_ref().map(|k| k.key().clone()))
        .flatten();
    let warm_lookup = if matches!(engine, Engine::Jit) {
        cache_key
            .as_ref()
            .map_or(crate::cache::WarmLookup::Miss, |key| {
                match key.warm_jit(&input, opts) {
                    // multi-action walks run `TraceWalk::Ordered`; upgrade a BFS-only cache entry
                    // once so subsequent warm simulations load precompiled trace walks directly
                    crate::cache::WarmLookup::Hit(warm)
                        if warm.model.meta.tlc_action_ids.len() > 1
                            && warm.model.has_slots()
                            && !warm.artifact.model.has_traced() =>
                    {
                        crate::cache::WarmLookup::Miss
                    }
                    other => other,
                }
            })
    } else {
        crate::cache::WarmLookup::Miss
    };
    let (mut exec_model, warm_cached, init_generated, unsupported_walk) =
        if let crate::cache::WarmLookup::Hit(warm) = warm_lookup {
            output.generated_cached(&warm.model);
            let walkable_init = warm.artifact.model.meta().walkable_init();
            let init_generated = warm.model.meta.init_generated;
            let unsupported_walk =
                warm.model.checks_liveness || warm.model.meta.liveness.is_some() || !walkable_init;
            (
                super::ExecModel::Cached(warm.model),
                Some((warm.artifact, warm.code)),
                init_generated,
                unsupported_walk,
            )
        } else {
            let generating = Instant::now();
            #[cfg(test)]
            super::test_support::record(&super::test_support::current_counter());
            let package = match compilation.compile(&input) {
                Ok(p) => p,
                Err(e) => {
                    let reason = super::lower_decline(e)?;
                    let kind = FallbackKind::from(&reason);
                    output.record_fallback(kind);
                    if let DeclineReason::Encoding { name, limit } = &reason
                        && (cpu != Cpu::Auto
                            || limit.source()
                                == warpspec_gen::pipeline::types::LimitSource::Requested)
                    {
                        return Ok(report::Completion::Encoding {
                            name: name.clone(),
                            limit: limit.clone(),
                        });
                    }
                    if matches!(
                        reason,
                        DeclineReason::Budget {
                            limit: GenerationLimit::Requested(_),
                            ..
                        }
                    ) {
                        return Err(Stop::Limit(reason.to_string()));
                    }
                    return retry(ready, Fallback::new(kind, reason.to_string()), output);
                }
            };
            output.generated(&package, generating.elapsed());
            let (init_generated, unsupported_walk) = {
                let lir = package
                    .lir()
                    .ok_or_else(|| Stop::Fault("probe in simulation".into()))?;
                let checks_properties = !matches!(lir.live, warpspec_lir::ir::Liveness::Off);
                (
                    lir.meta.init_generated,
                    package.checks_liveness() || checks_properties || !lir.meta.walkable_init(),
                )
            };
            (
                super::ExecModel::Compiled(package),
                None,
                init_generated,
                unsupported_walk,
            )
        };
    let uses_intern = exec_model.uses_intern();
    if unsupported_walk {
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
    let request = ready.walk_request(&bound, &exec_model)?;
    let storage = warpspec_host::Storage::default();
    let ran = match (&exec_model, warm_cached) {
        (super::ExecModel::Cached(cached), Some((artifact, code))) => {
            super::prepare_cached_jit(cached, artifact, code, &request, &snap, compilation)
                .and_then(|prepared| super::run(prepared, &storage, cache, None, output))
        }
        (super::ExecModel::Compiled(package), None) => {
            let keyed = cache_key.and_then(|key| key.bind(&input, package));
            let needs_traced = package
                .lir()
                .is_some_and(|m| m.meta.tlc_action_ids.len() > 1 && m.shape().is_some());
            let warm = matches!(engine, Engine::Jit)
                .then(|| {
                    keyed.as_ref().and_then(|k| {
                        if needs_traced {
                            k.cached_with_traced()
                        } else {
                            k.cached()
                        }
                    })
                })
                .flatten();
            let prepared = if needs_traced {
                super::prepare_with_traced(engine, package, &request, warm, keyed.as_ref(), output)
            } else {
                super::prepare(engine, package, &request, warm, keyed.as_ref(), output)
            };
            prepared
                .and_then(|prepared| super::run(prepared, &storage, cache, keyed.as_ref(), output))
        }
        _ => return Err(Stop::Fault("inconsistent warm cache state".into())),
    };
    let mut exit = match ran {
        Ok(exit) => exit,
        Err(Run::Declined(why)) => return decline(ready, why, output),
        Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
        Err(Run::NoCargo) => return Ok(crate::report::Completion::NoCargo),
    };
    if let Some(fault) = exit.walk_fault() {
        let names = match &exec_model {
            super::ExecModel::Compiled(p) => {
                &p.lir()
                    .ok_or_else(|| Stop::Fault("missing walk module".into()))?
                    .meta
                    .invariant_names
            }
            super::ExecModel::Cached(c) => &c.meta.invariant_names,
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
        output.handles = uses_intern;
    }
    let (claim, regs, seen) = exit.into_parts();
    if let SearchExit::Stopped(stop) = claim.outcome() {
        let reason = super::claim_decline(engine, &stop.reason, output)?;
        return retry(ready, reason, output);
    }
    if !matches!(
        (regs, seen),
        (Registers::Unchanged {}, SeenStates::NotTracked {})
    ) {
        return Err(Stop::Fault(
            "unexpected compiled walk lookup evidence".into(),
        ));
    }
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
                reason.map_or(FallbackKind::Unsupported, |trap| {
                    FallbackKind::Trapped(trap, Some(TrapStage::Invariant))
                }),
                why,
            ),
            output,
        );
    }
    let warm_meta = (matches!(engine, Engine::Jit)
        && output.tlc.is_none()
        && !input.startup.had_effects
        && !ready.startup_observed_run_config()
        && input.output.prints.is_empty()
        && !ready.has_user_finalizers()
        && !exec_model.has_runtime()
        && !ready.needs_tlc_runtime()
        && !ready.writes_behavior_files()
        && ready.prove_unused::<warpspec_interp::Registers>().is_some()
        && ready
            .prove_unused::<warpspec_interp::SeenStates>()
            .is_some()
        && matches!(
            claim.outcome(),
            SearchExit::Simulate(sim_exit) if matches!(sim_exit.end, WalkEnd::Completed)
        ))
    .then(|| {
        let code_key = warm_code_key.as_ref()?;
        let walk_actions = match &request.search {
            warpspec_abi::wire::claim::Search::Simulate(w)
            | warpspec_abi::wire::claim::Search::Generate(w) => Some(w.actions),
            _ => None,
        };
        let messages = ready.startup_messages();
        Some((
            code_key.clone(),
            std::sync::Arc::clone(ready.source_deps()),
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
                walk_actions,
                init_generated,
            },
        ))
    })
    .flatten();
    if let Some(why) = super::before_decode(&ready, &exec_model, cpu == Cpu::Auto) {
        return retry(ready, Fallback::new(FallbackKind::Unsettled, why), output);
    }
    let finished = ready.accept_walk(&bound, &exec_model, init_generated, claim)?;
    if matches!(finished.report.verdict, warpspec_interp::Verdict::Passed)
        && effects.is_unclaimed()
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
