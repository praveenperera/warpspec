//! `warpspec check --build-only`: compiles the model into the cache and searches nothing
//!
//! What is built is the code the check would run: the GPU's kernels for a search or for walks,
//! or the CPU's native code for a search. A GPU the check may leave leaves the build to the CPU
//! too
//!
//! Startup runs as a check's does, since the model is compiled from what it gives, but the
//! check that follows makes startup's effects itself. So a build makes none of its writes,
//! runs no process and never shows its prints ([`Withheld`]). A CSV, JSON or CBOR write counts
//! as made only so compilation can proceed to a ready model. What a later read finds would
//! depend on a write nobody made, so such a read stops the build rather than guess, and if
//! startup settles the check or errors after skipping a write, the build refuses rather than
//! publish a result computed past an unvalidated or skipped write

use super::withheld::{Withheld, Without};
use super::{
    CPU_REQUEST, CheckEffects, Engine, Path, Plan, Prepared, Run, TraceWalks,
    eligibility::{self, BuildStep, Work},
    lower_decline, prepare, simulate,
};
use crate::cache::{CodeUse, Store};
use crate::report::{self, Fallback, FallbackKind};
use crate::request::{Cpu, Mode, Request};
use crate::runner::rustc;
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Instant;
use warpspec_gen::pipeline::CompileOptions;
use warpspec_interp::{
    self as interp, EffectObserver, LiveEffects, ReadyRun, RunConfig, StartupOutcome, Stop,
};

/// What [`interp::startup`] came to for `--build-only`
enum StartupBuild {
    /// Startup settled the check before reaching a build
    Settled(report::Completion),
    /// Startup produced a ready run and handed it to [`build`]
    Ready(Result<Outcome, Stop>),
}

/// What a build came to
enum Outcome {
    /// The GPU's kernels compiled, which the report already names
    Kernels,
    /// The GPU that was asked for builds nothing
    Refused(Result<report::Completion, Stop>),
    /// The rustc runner could not be built because cargo is unavailable
    NoCargo,
    /// The model compiled, with the cache entry that keeps its code unless the cache is off
    Built(Engine, Option<CodeUse>),
    /// The compiler declined the model
    Declined(Fallback),
}

/// Builds the code the check `r` asks for would run, in place of making it
pub(super) fn run(
    mut r: Request,
    plan: &Plan,
    store: Option<&Store>,
    mut output: report::Output,
) -> ExitCode {
    let work = match &r.mode {
        Mode::Walk(_) => Work::Walks,
        Mode::Bfs | Mode::Continue | Mode::Dfid(_) => Work::Search,
    };
    // a CPU named outright stops before startup, which a GPU's kernels need
    if let Some(cpu) = eligibility::cpu_alone(r.backend)
        && let Err(stop) = engine(cpu, work, store)
    {
        return output.stop(stop);
    }
    let effects = match CheckEffects::new() {
        Ok(owner) => owner,
        Err(e) => return output.stop(Stop::Fault(format!("the build's effects: {e}"))),
    };
    let withheld = Withheld::new("--build-only", &effects);
    r.options.dfid = plan.depth;
    r.options.continue_search = matches!(r.mode, Mode::Continue);
    let walk = match std::mem::replace(&mut r.mode, Mode::Bfs) {
        Mode::Walk(walk) => match simulate::plan(walk, &r.options, false) {
            Ok(plan) => Some(plan),
            Err(stop) => return output.stop(stop),
        },
        Mode::Bfs | Mode::Continue | Mode::Dfid(_) => None,
    };
    let model = eligibility::Modeled {
        compile: r.compile,
        spec: &r.spec,
        libraries: r.options.clone(),
        cache: &r.effects.cache,
    };
    let config = RunConfig {
        grant: LiveEffects::new(Arc::clone(&withheld) as Arc<dyn EffectObserver>),
        limits: Default::default(),
        options: r.options,
    };
    let started = |outcome: StartupOutcome<'_, LiveEffects>| match outcome {
        StartupOutcome::Settled(done) => Ok(StartupBuild::Settled(report::Completion::settled(
            done.without_prints(),
        ))),
        StartupOutcome::Ready(ready) => {
            let step =
                eligibility::build(&ready, r.backend, work, plan, &model, store, &mut output);
            Ok(StartupBuild::Ready(match step {
                BuildStep::Built => Ok(Outcome::Kernels),
                BuildStep::Ended(stop) => Ok(Outcome::Refused(stop)),
                BuildStep::Cpu(cpu) => engine(cpu, work, store)
                    .and_then(|engine| build(&ready, engine, r.compile, store, &mut output)),
            }))
        }
    };
    let result = match walk {
        Some(walk) => interp::startup_walk(&r.spec, &r.cfg, config, walk, started),
        None => interp::startup(&r.spec, &r.cfg, config, started),
    };
    match withheld.without() {
        Without::Needed => {
            return output.misused(
                "--build-only cannot build this spec without the processes or writes its ASSUMEs \
                 and constants need, such as IOExec's or a write a later read depends on, and a \
                 build performs none",
                Some("run `warpspec check` on the spec, which performs them and builds the model"),
            );
        }
        Without::Write if matches!(result, Ok(StartupBuild::Settled(_)) | Err(_)) => {
            return output.misused(
                "--build-only cannot report a startup result after skipping a CSV, JSON or CBOR \
                 write, and a build performs no writes",
                Some(
                    "run `warpspec check` on the spec, which performs its writes and checks the \
                     spec",
                ),
            );
        }
        Without::Write | Without::Nothing => {}
    }
    match result {
        Ok(StartupBuild::Settled(answer)) => output.show(Ok(answer), Vec::new(), &effects),
        Ok(StartupBuild::Ready(Ok(Outcome::Kernels))) => output.built(),
        Ok(StartupBuild::Ready(Ok(Outcome::Refused(stop)))) => {
            output.show(stop, Vec::new(), &effects)
        }
        Ok(StartupBuild::Ready(Ok(Outcome::Built(engine, code)))) => {
            output.start(Path::Compiled(engine));
            output.cached(code);
            output.built()
        }
        Ok(StartupBuild::Ready(Ok(Outcome::Declined(cause)))) => {
            output.record_fallback(cause.kind);
            let why = format!("--build-only built nothing: {}", cause.why);
            output.show(Ok(report::Completion::declined(why)), Vec::new(), &effects)
        }
        Ok(StartupBuild::Ready(Ok(Outcome::NoCargo))) => {
            output.show(Ok(report::Completion::NoCargo), Vec::new(), &effects)
        }
        Ok(StartupBuild::Ready(Err(stop))) | Err(stop) => {
            output.show(Err(stop.without_prints()), Vec::new(), &effects)
        }
    }
}

/// The engine `cpu` builds `work` for
fn engine(cpu: Cpu, work: Work, store: Option<&Store>) -> Result<Engine, Stop> {
    match work {
        Work::Search => {}
        Work::Walks => {
            return Err(Stop::Unsupported(
                "--build-only builds --simulate and --generate for a GPU, not for the CPU".into(),
            ));
        }
    }
    match cpu {
        Cpu::Auto | Cpu::Jit => Ok(Engine::Jit),
        Cpu::Rustc if store.is_some_and(Store::keeps_runners) => Ok(Engine::Rustc),
        Cpu::Rustc => Err(Stop::Unsupported(
            "--build-only --cpu-backend rustc with the cache off, which keeps no runner".into(),
        )),
        Cpu::Interp => Err(Stop::Unsupported(
            "--build-only has nothing to build for the interpreter".into(),
        )),
    }
}

/// Compiles the model and keeps its code in the cache, under the key the check looks it up by
fn build(
    ready: &ReadyRun<'_, LiveEffects>,
    engine: Engine,
    opts: CompileOptions,
    store: Option<&Store>,
    output: &mut report::Output,
) -> Result<Outcome, Stop> {
    let snapshot = match ready.snapshot() {
        Ok(snapshot) => snapshot,
        Err(e) => return Ok(Outcome::Declined(Fallback::startup(e))),
    };
    let input = match snapshot.compiler_input(CPU_REQUEST) {
        Ok(input) => input,
        Err(e) => return Ok(Outcome::Declined(Fallback::startup(&e))),
    };
    let compilation = engine.compilation(opts);
    let generating = Instant::now();
    let package = match compilation.compile(&input) {
        Ok(package) => package,
        Err(error) => {
            let reason = lower_decline(error)?;
            return Ok(Outcome::Declined(Fallback::new(
                FallbackKind::from(&reason),
                reason.to_string(),
            )));
        }
    };
    output.generated(&package, generating.elapsed());
    let bound = ready
        .bind_input(&input)
        .ok_or_else(|| Stop::Fault("the compiler input is not this run's".into()))?;
    let request = ready.packed_request(&bound, &package)?;
    let keyed =
        store.and_then(|store| store.keyed(ready.source_deps(), &input, compilation, &package));
    let prepared = match prepare(
        engine,
        &package,
        &request,
        None,
        keyed.as_ref(),
        TraceWalks::OnDemand,
        output,
    ) {
        Ok(prepared) => prepared,
        Err(Run::Declined(why)) => return Ok(Outcome::Declined(Fallback::runner(why))),
        Err(Run::Failed(why)) => return Err(Stop::Fault(why)),
        Err(Run::NoCargo) => return Ok(Outcome::NoCargo),
    };
    match prepared {
        Prepared::Jit(_, code) => Ok(Outcome::Built(engine, code)),
        // the runner is compiled only into its cache entry, so nothing is built without one
        Prepared::Rustc(source) => {
            let keyed = keyed
                .as_ref()
                .filter(|keyed| keyed.keeps_runners())
                .ok_or_else(|| {
                    Stop::Unsupported(
                        "--build-only built nothing: the cache has no entry to keep the runner in"
                            .into(),
                    )
                })?;
            let building = Instant::now();
            let runner = match keyed.runner(&source) {
                Ok(runner) => runner,
                Err(e) if e.is::<rustc::NoCargo>() => {
                    return Ok(Outcome::NoCargo);
                }
                Err(e) => return Err(Stop::Fault(format!("build the rustc runner: {e:#}"))),
            };
            if !runner.code.hit {
                output.spent_building(building.elapsed());
            }
            Ok(Outcome::Built(engine, Some(runner.code.clone())))
        }
    }
}
