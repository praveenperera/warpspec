//! `warpspec check --build-only`: compiles the model into the cache and searches nothing
//!
//! Startup runs as a check's does, since the model is compiled from what it gives, but the
//! check that follows makes startup's effects itself. So a build makes none of its writes,
//! runs no process and never shows its prints ([`Withheld`]). A CSV, JSON or CBOR write counts
//! as made only so compilation can proceed to a ready model. What a later read finds would
//! depend on a write nobody made, so such a read stops the build rather than guess, and if
//! startup settles the check or errors after skipping a write, the build refuses rather than
//! publish a result computed past an unvalidated or skipped write

use super::{
    CPU_REQUEST, CheckEffects, Path, Plan, Prepared, Run, TraceWalks, cpu_plan, eligibility,
    lower_decline,
};
use crate::cache::{CodeUse, Store};
use crate::report::{self, Fallback, FallbackKind};
use crate::request::{Backend, Cpu, Mode, Request};
use std::path::Path as FilePath;
use std::process::ExitCode;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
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
    /// Whether startup counts on a write the build did not make
    wrote: AtomicBool,
    /// Whether startup needed an effect or a read the build cannot give it, so what it found
    /// stands for no check
    asked: AtomicBool,
}

impl Withheld {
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

    fn startup_write(&self, _: &FilePath) -> StartupWrite {
        self.wrote.store(true, Ordering::Relaxed);
        StartupWrite::Committed
    }

    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        if event == EffectEvent::Observe(Observation::World) && self.wrote.load(Ordering::Relaxed) {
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

/// What a build came to
enum Outcome {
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
    }
    let effects = match CheckEffects::new() {
        Ok(owner) => owner,
        Err(e) => return output.stop(Stop::Fault(format!("the build's effects: {e}"))),
    };
    let withheld = Arc::new(Withheld {
        startup: Arc::clone(&effects),
        wrote: AtomicBool::new(false),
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
        StartupOutcome::Ready(ready) => Ok(StartupBuild::Ready(build(
            &ready,
            r.compile,
            store,
            &mut output,
        ))),
    });
    if withheld.asked.load(Ordering::Relaxed) {
        return output.misused(
            "--build-only cannot build this spec without the processes or writes its ASSUMEs and \
             constants need, such as IOExec's or a write a later read depends on, and a build \
             performs none",
            Some("run `warpspec check` on the spec, which performs them and builds the model"),
        );
    }
    if withheld.wrote.load(Ordering::Relaxed)
        && matches!(result, Ok(StartupBuild::Settled(_)) | Err(_))
    {
        return output.misused(
            "--build-only cannot report a startup result after skipping a CSV, JSON or CBOR \
             write, and a build performs no writes",
            Some("run `warpspec check` on the spec, which performs its writes and checks the spec"),
        );
    }
    match result {
        Ok(StartupBuild::Settled(answer)) => output.show(Ok(answer), Vec::new(), &effects),
        Ok(StartupBuild::Ready(Ok(Outcome::Built(code)))) => {
            output.start(Path::Compiled);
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
