//! Bind each walk to one startup and publish only the verified result
use super::{CheckEffects, CpuOnly, Engine, Path, Retry, Run, eligibility, report};
use crate::request::{Backend, Cpu, Depth, Mode, Request, Seed, Walk};
use std::hash::{BuildHasher, Hasher, RandomState};
use std::process::ExitCode;
use warpspec_abi::wire::claim::{InitialCheck, Predicate, SearchExit, WalkEnd, WalkInit};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant,
    types::GenerationLimit,
};
use warpspec_host::{Registers, SeenStates};
use warpspec_interp::{
    self as interp, FinalReport, LiveEffects, Options, ReadyRun, RunConfig, SimOptions,
    StartupOutcome, Stop, WalkKind, WalkPlan,
};

pub(super) fn check(
    r: Request,
    cpu_option: Option<CpuOnly>,
    mut output: report::Output,
    effects: &std::sync::Arc<CheckEffects>,
    cache: Option<&crate::cache::Store>,
) -> ExitCode {
    let Mode::Walk(w) = r.mode else {
        unreachable!()
    };
    let plan = match plan(w, &r.options, output.tlc.is_some()) {
        Ok(plan) => plan,
        Err(stop) => return output.stop(stop),
    };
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
    let result = interp::startup_walk(&r.spec, &r.cfg, config, plan, |started| match started {
        StartupOutcome::Settled(done) => {
            if let Backend::Gpu { cuda } = r.backend {
                let found = output.settled_message(&done);
                prints = done.prints;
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
            prints = ready.startup_prints();
            // the TLC transcript has no message for a walk's live counts
            if output.tlc.is_none() {
                output.report_progress(&ready);
            }
            eligibility::dispatch_walks(
                ready,
                r.backend,
                cpu_option,
                r.compile,
                cache,
                &mut output,
                |ready, cpu, output| {
                    execute(ready, cpu, r.compile, cache, output).map(report::Completion::finished)
                },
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
    output: &mut report::Output,
) -> Result<FinalReport, Stop> {
    if cpu == Cpu::Interp {
        output.start(Path::Interpreter);
        return ready.walk();
    }
    let engine = if cpu == Cpu::Rustc {
        Engine::Rustc
    } else {
        Engine::Jit
    };
    let decline = |ready: ReadyRun<'_, LiveEffects>, why: String, output: &mut report::Output| {
        if cpu == Cpu::Auto {
            output.start(Path::Fallback(why));
            ready.walk()
        } else {
            Err(Stop::Unsupported(why))
        }
    };
    if ready.writes_behavior_files() {
        return decline(
            ready,
            "compiled walks do not emit behavior trace files".into(),
            output,
        );
    }
    if ready.needs_tlc_runtime() {
        return decline(ready, "this walk requires the interpreter for TLC runtime operations, properties or seeded draws".into(), output);
    }
    let snap = match ready.snapshot() {
        Ok(s) => s.clone(),
        Err(e) => {
            let why = e.to_string();
            return decline(ready, why, output);
        }
    };
    let input = match snap.compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
        EffectGrant::Denied,
    ))) {
        Ok(i) => i,
        Err(e) => return decline(ready, e.to_string(), output),
    };
    let mut package = match pipeline::compile(&input, opts) {
        Ok(p) => p,
        Err(e) => {
            let reason = super::lower_decline(e)?;
            if matches!(
                reason,
                DeclineReason::Budget {
                    limit: GenerationLimit::Requested(_),
                    ..
                }
            ) {
                return Err(Stop::Limit(reason.to_string()));
            }
            return decline(ready, reason.to_string(), output);
        }
    };
    let uses_intern = package.layout().uses_intern();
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
    let request = ready.walk_request(&bound, &package)?;
    let keyed = cache.and_then(|store| store.keyed(&input, opts, &package));
    let storage = warpspec_host::Storage::default();
    let ran = super::prepare(engine, &package, &request, None, keyed.as_ref())
        .and_then(|prepared| super::run(prepared, &storage, cache, keyed.as_ref(), output));
    let mut exit = match ran {
        Ok(exit) => exit,
        Err(Run::Declined(why)) => return decline(ready, why, output),
        Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
    };
    if !matches!(exit.claim().outcome(), SearchExit::Stopped(_)) {
        package
            .install_arena(exit.take_arena().as_deref())
            .map_err(Stop::Fault)?;
        output.handles = uses_intern;
    }
    let (claim, regs, seen) = exit.into_parts();
    if let SearchExit::Stopped(stop) = claim.outcome() {
        let why = match super::claim_decline(engine, &stop.reason)? {
            Retry::Unsupported(why) | Retry::Limit(why) => why,
        };
        return decline(ready, why, output);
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
        && matches!(
            exit.end,
            WalkEnd::Init(WalkInit::Check {
                failure: InitialCheck::Invariant {
                    predicate: Predicate::EncodingOverflow {},
                    ..
                },
                ..
            })
        )
    {
        return decline(
            ready,
            "initial invariant outside the compiled encoding".into(),
            output,
        );
    }
    ready.accept_walk(&bound, &package, init_generated, claim)
}
