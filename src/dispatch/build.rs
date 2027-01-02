//! `warpspec check --build-only`: compiles the model into the cache and searches nothing
//!
//! Startup runs as a check's does, since the model is compiled from what it gives, but the
//! check that follows makes startup's effects itself. So a build makes none of its writes,
//! runs no process and never shows its prints ([`Withheld`]). A CSV, JSON or CBOR write gives
//! what it gives the check, as the build tries whether its file opens, so a check that startup
//! settles ends here as it does there. What a later read finds would depend on a write nobody
//! made, so such a read stops the build rather than guess

use super::{
    CPU_REQUEST, CheckEffects, Engine, Path, Plan, Prepared, Run, TraceWalks, eligibility,
    lower_decline, prepare,
};
use crate::cache::{CodeUse, Store};
use crate::report::{self, Fallback, FallbackKind};
use crate::request::{Backend, Cpu, CudaBackend, Mode, Request};
use crate::runner::rustc;
use std::path::{Path as FilePath, PathBuf};
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Instant;
use warpspec_abi::effect_gate::{EffectEvent, Observation, ProcessPermit, WorldWritePermit};
use warpspec_gen::pipeline::CompileOptions;
use warpspec_interp::{
    self as interp, EffectObserver, LiveEffects, ProcessGrant, ReadyRun, RunConfig, StartupOutcome,
    StartupWrite, Stop,
};

/// Startup's effects without its writes and processes, which the check itself makes
#[derive(Debug)]
struct Withheld {
    startup: Arc<CheckEffects>,
    /// The files of the writes the build did not make
    skipped: Mutex<Vec<PathBuf>>,
    /// Whether startup needed an effect or a read the build cannot give it, so what it found
    /// stands for no check
    asked: AtomicBool,
}

impl Withheld {
    fn skipped(&self) -> MutexGuard<'_, Vec<PathBuf>> {
        self.skipped.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn withhold(&self, what: &str) -> Result<(), String> {
        self.asked.store(true, Ordering::Relaxed);
        Err(format!("--build-only {what}"))
    }
}

impl EffectObserver for Withheld {
    fn write(&self, _: &FilePath, _: &mut dyn FnMut(WorldWritePermit<'_>)) -> Result<(), String> {
        self.withhold("writes no file")
    }

    fn process(&self, _: ProcessGrant, _: &mut dyn FnMut(ProcessPermit<'_>)) -> Result<(), String> {
        self.withhold("runs no process")
    }

    fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        self.startup.print(startup, output, line)
    }

    fn startup_write(&self, path: &FilePath) -> StartupWrite {
        let mut skipped = self.skipped();
        // a JSON or CBOR write makes the directories its path names, which this one may need
        let makes = |at: &FilePath| skipped.iter().any(|w| w != at && w.starts_with(at));
        if path.ancestors().any(|at| makes(at) && !at.exists()) {
            self.asked.store(true, Ordering::Relaxed);
        }
        skipped.push(path.to_owned());
        StartupWrite::Withheld
    }

    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        if event == EffectEvent::Observe(Observation::World) && !self.skipped().is_empty() {
            return self.withhold("made no write for this to read");
        }
        self.startup.record(event, startup)
    }

    fn permit_output(&self, _: &FilePath) -> Result<(), String> {
        self.withhold("writes no file")
    }
}

/// What [`interp::startup`] came to for `--build-only`
enum StartupBuild {
    /// Startup settled the check before reaching a build
    Settled(report::Completion),
    /// Startup produced a ready run and handed it to [`build`]
    Ready(Result<Outcome, Stop>),
}

/// What the options ask to build for
enum Target {
    Cpu(Engine),
    /// Nothing is built for the GPU, so only an answer startup gives can be reported
    Gpu(Option<CudaBackend>),
}

/// What a build came to
enum Outcome {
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
    let target = match (&r.mode, r.backend) {
        (Mode::Walk(_), _) => {
            return output.stop(Stop::Unsupported(
                "--build-only builds a search, not --simulate or --generate".into(),
            ));
        }
        (_, Backend::Gpu { cuda }) => Target::Gpu(cuda),
        (_, Backend::Cpu(cpu) | Backend::Automatic { cpu, .. }) => match cpu {
            Cpu::Auto | Cpu::Jit => Target::Cpu(Engine::Jit),
            Cpu::Rustc if store.is_some_and(Store::keeps_runners) => Target::Cpu(Engine::Rustc),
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
    let effects = match CheckEffects::new() {
        Ok(owner) => owner,
        Err(e) => return output.stop(Stop::Fault(format!("the build's effects: {e}"))),
    };
    let withheld = Arc::new(Withheld {
        startup: Arc::clone(&effects),
        skipped: Mutex::new(Vec::new()),
        asked: AtomicBool::new(false),
    });
    r.options.dfid = plan.depth;
    r.options.continue_search = matches!(r.mode, Mode::Continue);
    let config = RunConfig {
        grant: LiveEffects::new(Arc::clone(&withheld) as Arc<dyn EffectObserver>),
        limits: Default::default(),
        options: r.options,
    };
    let result = interp::startup(&r.spec, &r.cfg, config, |outcome| match outcome {
        StartupOutcome::Settled(done) => Ok(StartupBuild::Settled(report::Completion::settled(
            done.without_prints(),
        ))),
        StartupOutcome::Ready(ready) => Ok(StartupBuild::Ready(match target {
            Target::Cpu(engine) => build(&ready, engine, r.compile, store, &mut output),
            Target::Gpu(cuda) => Err(eligibility::mode_without_cpu(
                cuda,
                "--build-only builds for the CPU, not the GPU",
                &mut output,
            )),
        })),
    });
    if withheld.asked.load(Ordering::Relaxed) {
        return output.misused(
            "--build-only cannot build this spec without the processes or writes its ASSUMEs and \
             constants need, such as IOExec's or a write a later read depends on, and a build \
             performs none",
            Some("run `warpspec check` on the spec, which performs them and builds the model"),
        );
    }
    match result {
        Ok(StartupBuild::Settled(answer)) => output.show(Ok(answer), Vec::new(), &effects),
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
