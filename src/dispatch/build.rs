//! `warpspec check --build-only`: compiles the model into the cache and searches nothing
//!
//! What is built is the code the check would run: the GPU's kernels for a search or for walks,
//! or the CPU's native code for a search. A GPU the check may leave leaves the build to the CPU
//! too
//!
//! Startup runs as a check's does, since the model is compiled from what it gives, but the
//! check that follows makes startup's effects itself. So a build makes none of its writes,
//! runs no process and never shows its prints ([`Withheld`]). A CSV, JSON or CBOR write gives
//! what it gives the check, as the build tries whether its file opens, so a check that startup
//! settles ends here as it does there. What a later read finds would depend on a write nobody
//! made, so such a read stops the build rather than guess

use super::withheld::Withheld;
use super::{
<<<<<<< HEAD
    CPU_REQUEST, CheckEffects, Engine, Path, Plan, Prepared, Run, TraceWalks,
    eligibility::{self, BuildStep, Work},
    lower_decline, prepare, simulate,
||||||| 3e86a7b80
    CPU_REQUEST, CheckEffects, Engine, Path, Plan, Prepared, Run, TraceWalks, eligibility,
    lower_decline, prepare,
=======
    CPU_REQUEST, CheckEffects, Path, Plan, Prepared, Run, TraceWalks, cpu_plan, eligibility,
    lower_decline,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
};
use crate::cache::{CodeUse, Store};
use crate::report::{self, Fallback, FallbackKind};
<<<<<<< HEAD
use crate::request::{Cpu, Mode, Request};
use crate::runner::rustc;
||||||| 3e86a7b80
use crate::request::{Backend, Cpu, Mode, Request};
use crate::runner::rustc;
use std::path::Path as FilePath;
=======
use crate::request::{Backend, Cpu, Mode, Request};
use std::path::Path as FilePath;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
<<<<<<< HEAD
    /// The GPU's kernels compiled, which the report already names
    Kernels,
    /// The GPU that was asked for builds nothing
    Refused(Result<report::Completion, Stop>),
    /// The rustc runner could not be built because cargo is unavailable
    NoCargo,
||||||| 3e86a7b80
    /// The rustc runner could not be built because cargo is unavailable
    NoCargo,
=======
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    /// The model compiled, with the cache entry that keeps its code unless the cache is off
    Built(Option<CodeUse>),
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
<<<<<<< HEAD
    let work = match &r.mode {
        Mode::Walk(_) => Work::Walks,
        Mode::Bfs | Mode::Continue | Mode::Dfid(_) => Work::Search,
    };
    // a CPU named outright stops before startup, which a GPU's kernels need
    if let Some(cpu) = eligibility::cpu_alone(r.backend)
        && let Err(stop) = engine(cpu, work, store)
    {
        return output.stop(stop);
||||||| 3e86a7b80
    let engine = match (&r.mode, r.backend) {
        (Mode::Walk(_), _) => {
            return output.stop(Stop::Unsupported(
                "--build-only builds a search, not --simulate or --generate".into(),
            ));
        }
        (_, Backend::Gpu { cuda }) => {
            let stop = eligibility::mode_without_cpu(
                cuda,
                "--build-only builds for the CPU, not the GPU",
                &mut output,
            );
            return output.stop(stop);
        }
        (_, Backend::Cpu(cpu) | Backend::Automatic { cpu, .. }) => match cpu {
            Cpu::Auto | Cpu::Jit => Engine::Jit,
            Cpu::Rustc if store.is_some_and(Store::keeps_runners) => Engine::Rustc,
            Cpu::Rustc => {
                return output.stop(Stop::Unsupported(
                    "--build-only --cpu-backend rustc with the cache off, which keeps no runner"
                        .into(),
                ));
            }
            Cpu::Interp => {
                return output.stop(Stop::Unsupported(
                    "--build-only has nothing to build for the interpreter".into(),
                ));
            }
        },
    };
=======
    match (&r.mode, r.backend) {
        (Mode::Walk(_), _) => {
            return output.stop(Stop::Unsupported(
                "--build-only builds a search, not --simulate or --generate".into(),
            ));
        }
        (_, Backend::Gpu { cuda }) => {
            let stop = eligibility::mode_without_cpu(
                cuda,
                "--build-only builds for the CPU, not the GPU",
                &mut output,
            );
            return output.stop(stop);
        }
        (_, Backend::Cpu(cpu) | Backend::Automatic { cpu, .. }) => match cpu {
            Cpu::Auto | Cpu::Jit => {}
            Cpu::Interp => {
                return output.stop(Stop::Unsupported(
                    "--build-only has nothing to build for the interpreter".into(),
                ));
            }
        },
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
<<<<<<< HEAD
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
    if withheld.needed() {
||||||| 3e86a7b80
        StartupOutcome::Ready(ready) => Ok(StartupBuild::Ready(build(
            &ready,
            engine,
            r.compile,
            store,
            &mut output,
        ))),
    });
    if withheld.asked.load(Ordering::Relaxed) {
=======
        StartupOutcome::Ready(ready) => Ok(StartupBuild::Ready(build(
            &ready,
            r.compile,
            store,
            &mut output,
        ))),
    });
    if withheld.asked.load(Ordering::Relaxed) {
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        return output.misused(
            "--build-only cannot build this spec without the processes or writes its ASSUMEs and \
             constants need, such as IOExec's or a write a later read depends on, and a build \
             performs none",
            Some("run `warpspec check` on the spec, which performs them and builds the model"),
        );
    }
    match result {
        Ok(StartupBuild::Settled(answer)) => output.show(Ok(answer), Vec::new(), &effects),
<<<<<<< HEAD
        Ok(StartupBuild::Ready(Ok(Outcome::Kernels))) => output.built(),
        Ok(StartupBuild::Ready(Ok(Outcome::Refused(stop)))) => {
            output.show(stop, Vec::new(), &effects)
        }
        Ok(StartupBuild::Ready(Ok(Outcome::Built(engine, code)))) => {
            output.start(Path::Compiled(engine));
||||||| 3e86a7b80
        Ok(StartupBuild::Ready(Ok(Outcome::Built(engine, code)))) => {
            output.start(Path::Compiled(engine));
=======
        Ok(StartupBuild::Ready(Ok(Outcome::Built(code)))) => {
            output.start(Path::Compiled);
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            output.cached(code);
            output.built()
        }
        Ok(StartupBuild::Ready(Ok(Outcome::Declined(cause)))) => {
            output.record_fallback(cause.kind);
            let why = format!("--build-only built nothing: {}", cause.why);
            output.show(Ok(report::Completion::declined(why)), Vec::new(), &effects)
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
    let compilation = cpu_plan(opts);
    let generating = Instant::now();
    let package = match compilation.compile(&input) {
        Ok(package) => package,
        Err(error) => {
            let reason = lower_decline(error)?;
            output.record_decline(&reason);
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
    let built = Prepared::of(
        &package,
        &request,
        None,
        keyed.as_ref(),
        TraceWalks::OnDemand,
        output,
    )
    .and_then(|prepared| prepared.built(output));
    match built {
        Ok(code) => Ok(Outcome::Built(code)),
        Err(Run::Declined(why)) => Ok(Outcome::Declined(Fallback::runner(why))),
        Err(Run::Failed(why)) => Err(Stop::Fault(why)),
    }
}
