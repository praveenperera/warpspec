//! warpspec's Tier-0 model checker: a dynamic TLA+ interpreter that checks a spec in process,
//! with no code generation and no compiler, as TLC would
//!
//! It reads the spec with [`warpspec_syntax`] (SANY's checks, the lowered expression tree and
//! TLC's cfg), resolves every name once into [`warpspec_sema::hir`], and searches breadth
//! first, counting, ranking and printing what it finds as warpspec's CPU runner does. Values
//! are compact (integers, Booleans, strings and model values inline; sets, sequences, records
//! and functions shared behind `Rc`), ordered as TLC orders them, and hashed structurally.
//!
//! Soundness comes first: whatever the interpreter does not evaluate as TLC does stops the
//! check with [`Stop::Unsupported`] instead of a guess, so a caller can hand the spec to
//! another engine. A search that grows past its [`Limits`] stops with [`Stop::Limit`], and
//! one that would pass the memory they let it hold with [`Stop::Memory`]
//!
//! [`startup`] runs TLC's startup once and hands the run's own machine on as a [`ReadyRun`],
//! a [`ReferenceMachine`] in its first phase, branded by its [`RunIdentity`]: it searches,
//! then finishes with TLC's finalizers (the ALIAS on the printed trace, the counterexample a
//! POSTCONDITION reads, the POSTCONDITIONs) into a [`FinalReport`]. What startup left is also
//! frozen into a [`StartupSnapshot`] for other threads and a compiler, or declined
//! ([`CompileDecline`]). A run's grant ([`NoEffects`], [`Recorded`] or [`LiveEffects`])
//! decides its effects for its whole life. [`probe`] pairs an effect-free result with proof
//! that the run skipped nothing. [`ReplayInputs::replay_draws`] checks a complete sequence of
//! calls against startup's recorded inputs without drawing again
//!
//! On wasm32, [check_source], [simulate_source] and [conform_source] run inline
//! with one worker. The embedding supplies the available shadow-stack size through
//! [Options::stack_bytes] and a monotonic host callback through [Options::clock]
//! when using an elapsed-time limit. The clock measures elapsed time only.
//! Filesystem, process, environment and JavaTime operations stop as unsupported.
//!
//! ```no_run
//! use std::path::Path;
//! use warpspec_interp::{Limits, Options, check};
//!
//! let report = check(Path::new("HourClock.tla"), Path::new("HourClock.cfg"), &Options::default(), Limits::default());
//! println!("{:?}", report.map(|r| r.verdict));
//! ```

mod action;
mod builtins;
mod bundled;
mod capability;
mod cbor;
mod check;
mod clock;
mod config;
mod conform;
mod constraints;
mod diag;
mod diagnostic;
mod early;
mod error;
mod eval;
mod execution;
mod finalize;
mod fingerprint;
mod host;
use warpspec_tlc_value::formats;
mod java;
mod level;
mod list;
mod live;
mod load;
mod memory;
mod par;
mod render;
mod run;
mod simulate;
mod snapshot;
mod startup;
mod tlc_bin;
mod tlc_eval;
mod uses;
mod value;

use std::path::Path;

use config::AdmittedStack;
use warpspec_abi::effect_gate::StartupOutcome as StartupStatus;
use warpspec_abi::{ProbeLedger, ReuseBlockedReason, SpeculativeReuseProof, can_reuse_speculative};

pub use capability::ProcessGrant;
pub use capability::{
    Capability, CapturedInputs, Live, LiveEffects, NoEffects, Recorded, RunGrant,
};
pub use check::{
    Cancel, CheckError, CheckMessages, InitCount, InitDiagnostic, InitReported, InitStep,
    InitTotals, InitialAction, InitialContext, InvariantErrorAt, Lasso, Limits, MemoryLimit,
    NextCause, NonBooleanInit, NumeralSite, Outdegree, POSSIBLE_REGISTER, PossibleRegisters,
    PrintAt, PrintEntry, PrintLog, PrintPhase, Progress, PropertyKind, Pruner, RecoveredTrace,
    Replay, Report, SpecError, Stats, Stop, Trace, UnderSymmetry, Verdict,
};
pub use config::RunConfig;
pub use conform::{ConformOptions, ConformStop};
pub use diag::{
    ActionCoverage, CommandCheck, ContinueDisplay, ContinueFailure, ContinueKind, ContinueRaise,
    CoverageReport, DumpFormat, DumpOption, DumpReport, TraceDump, TraceFormat,
};
pub use diagnostic::{DiagnosticStack, EvaluationDiagnostic};
pub use eval::Draws;
pub use finalize::{
    AliasedTrace, DisplayKind, DisplayRow, Finalized, FinalizerDef, FoldEvidence,
    PostconditionHeld, PostconditionOutcome, Postconditions, Transcript, WitnessOutcome,
};
pub use host::CommandRunner;
pub use java::{EffectObserver, HeldUpdate, HeldWrite, PendingWrites, StartupWrite};
pub use load::{
    AfterAssigned, DEFAULT_MAX_SET_SIZE, FinalizerOwner, Options, Program, SourceDeps, SpecLoc,
    ViewTraceOption, WorkerChoice, load_source,
};
pub use render::ShownState;
pub use run::{
    BoundClaim, BoundInput, CompiledRegisters, CompiledSeenStates, FinalReport, LookupKind, Phase,
    Ready, ReadyRun, ReferenceMachine, Registers, Requirement, RunIdentity, RunRegisters,
    RunSeenStates, Searched, SearchedRun, SeenStates, StartupOutcome, StartupReport, UnusedProof,
    VerifiedSearchExit, startup, startup_walk,
};
pub use simulate::{SimOptions, SimReport, SimStats, Simulation, WalkKind, WalkPlan};
pub use snapshot::{
    CanonStartup, CheckerOptions, CompileDecline, CompileRequest, CompileTarget, CompilerInput,
    EffectGrant, ProbePlatform, StartupOutput, StartupRegister, StartupSnapshot,
};
use warpspec_sema::hir::IdSpace;
pub use warpspec_sema::plan::{ConfigError, ConfigFault};
pub use warpspec_sema::startup::PackedModel;
pub use warpspec_sema::{IntegerPolicy, JvmProfile, JvmProperties, is_te_spec_file};
pub use warpspec_tableau::frontend::TableauError;
pub use warpspec_tlc_value::draw::{DrawCall, DrawRecord, Input as DrawInput};
pub use warpspec_tlc_value::formats::print_text;
pub use warpspec_value::clock::MonotonicClock;

/// Values and name ranks a finalizer cannot infer from the specification
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayInputs {
    /// Each startup choice in evaluation order
    pub draws: DrawRecord,
    /// Names first interned during startup, in TLC's field order
    pub names: Vec<String>,
}

/// Why a sequence of evaluated calls does not match the recorded startup
#[derive(Debug, PartialEq, Eq)]
pub enum ReplayError {
    /// A recorded input reference could not be resolved
    InvalidRecord(String),
    /// The operation, its arguments or the number of calls differed at this zero-based position
    Mismatch(usize),
}

impl ReplayInputs {
    /// Replay a complete sequence in order. Return no values on a missing, extra or different
    /// call, even when the calls before it matched. Replay has no generator or effect grant
    pub fn replay_draws(
        self,
        calls: impl IntoIterator<Item = DrawCall<DrawInput>>,
    ) -> Result<Vec<String>, ReplayError> {
        let draws = self.draws.resolve().map_err(ReplayError::InvalidRecord)?;
        let mut calls = calls.into_iter();
        let mut values = Vec::with_capacity(draws.len());
        for (position, draw) in draws.into_iter().enumerate() {
            if calls.next().as_ref() != Some(&draw.call) {
                return Err(ReplayError::Mismatch(position));
            }
            values.push(draw.result);
        }
        if calls.next().is_some() {
            return Err(ReplayError::Mismatch(values.len()));
        }
        Ok(values)
    }
}

/// A probe that did not produce an answer
#[derive(Debug, PartialEq, Eq)]
pub enum ProbeFailure {
    /// An operation the authoritative run must perform was refused
    Reuse(ReuseBlockedReason),
    /// Its caller gave it up through [`Limits::cancel`]: before startup, between startup and
    /// the search, or during either
    Cancelled,
    /// Evaluation stopped for another reason
    Stopped(Stop),
}

/// The complete result of an effect-free evaluation
#[derive(Debug)]
pub enum ProbeAnswer {
    /// Startup settled the spec without searching
    Settled(Box<StartupReport>),
    /// The run completed search and finalization
    Finished(Box<FinalReport>),
}

/// Run an effect-free check whose refusals go to `ledger`, which names the check's gate and
/// the kind of speculative run. A denied operation disqualifies even a completed report. A
/// stopped or cancelled evaluation never receives a proof
pub fn probe(
    ledger: ProbeLedger,
    spec: &Path,
    cfg: &Path,
    config: RunConfig<NoEffects>,
) -> Result<(SpeculativeReuseProof, ProbeAnswer), ProbeFailure> {
    let cancel = config.limits.cancel.clone();
    let cancelled = || cancel.as_ref().is_some_and(Cancel::cancelled);
    if cancelled() {
        return Err(ProbeFailure::Cancelled);
    }
    let probe = capability::Probe::new(ledger);
    let config = RunConfig {
        grant: probe.clone(),
        options: config.options,
        limits: config.limits,
    };
    // the probe loads the spec beside the check's own run, so it numbers its nodes apart and
    // leaves the check's numbering, which its compiled model and code cache key read, as a
    // check with no probe has it
    let result = IdSpace::Speculative.enter(|| {
        startup(spec, cfg, config, |outcome| match outcome {
            StartupOutcome::Settled(report) => Ok(Some(ProbeAnswer::Settled(Box::new(report)))),
            // a probe given up during startup starts no search
            StartupOutcome::Ready(_) if cancelled() => Ok(None),
            StartupOutcome::Ready(ready) => {
                let (run, exit) = ready.search()?;
                Ok(Some(ProbeAnswer::Finished(Box::new(run.finish(exit)?))))
            }
        })
    });
    let ledger = probe.into_ledger();
    let answer = match (result, ledger.refusal()) {
        (_, Some(reason)) => return Err(ProbeFailure::Reuse(reason)),
        // a result reached once its caller gave the probe up may have been cut short, so it
        // never earns a proof
        (_, None) if cancelled() => return Err(ProbeFailure::Cancelled),
        (Ok(Some(answer)), None) => answer,
        (Ok(None), None) => return Err(ProbeFailure::Cancelled),
        (Err(stop), None) => return Err(ProbeFailure::Stopped(stop)),
    };
    let status = match answer {
        ProbeAnswer::Settled(_) => StartupStatus::Failed,
        ProbeAnswer::Finished(_) => StartupStatus::Evaluated,
    };
    let proof = can_reuse_speculative(ledger.complete(status)).map_err(ProbeFailure::Reuse)?;
    Ok((proof, answer))
}

/// Loads the BFS program used by [`check`] without running startup.
pub fn load(spec: &Path, cfg: &Path, opts: &Options) -> Result<Program, Stop> {
    load::load(spec, cfg, opts, load::LoadMode::Bfs)
}

/// Loads and checks the spec `spec` under the cfg `cfg` with `opts` and `limits`, keeping its
/// prints and register writes privately and reading nothing of the host
/// ([`RunConfig::recorded`])
pub fn check(spec: &Path, cfg: &Path, opts: &Options, limits: Limits) -> Result<Report, Stop> {
    check_with(spec, cfg, RunConfig::recorded(opts.clone(), limits))
}

/// Loads and checks the spec `spec` under the cfg `cfg` as `config` says, on a thread of its
/// own with a stack deep enough for recursive definitions, or as deep as the address-space
/// limit leaves room for
pub fn check_with<C: RunGrant + Send>(
    spec: &Path,
    cfg: &Path,
    config: RunConfig<C>,
) -> Result<Report, Stop> {
    check_with_progress(spec, cfg, config, |_, _| |_| {})
}

/// Runs [`check_with`] with live counts from the coordinator. Before Init, `start` receives
/// the startup prints and symmetry information. Its callback lives only for the primary BFS
pub fn check_with_progress<C: RunGrant + Send, F: FnMut(Progress)>(
    spec: &Path,
    cfg: &Path,
    config: RunConfig<C>,
    start: impl FnOnce(&PrintLog, Option<&UnderSymmetry>) -> F + Send,
) -> Result<Report, Stop> {
    check_program(config, |options| load(spec, cfg, options), start)
}

/// Checks a spec supplied as text with the same recorded effects as [`check`].
pub fn check_source(
    name: &str,
    src: &str,
    cfg: &str,
    modules: &[(String, String)],
    opts: &Options,
    limits: Limits,
) -> Result<Report, Stop> {
    check_program(
        RunConfig::recorded(opts.clone(), limits),
        |options| load_source(name, src, cfg, modules, options),
        |_, _| |_| {},
    )
}

fn check_program<C: RunGrant + Send, F: FnMut(Progress)>(
    config: RunConfig<C>,
    load: impl FnOnce(&Options) -> Result<Program, Stop> + Send,
    start: impl FnOnce(&PrintLog, Option<&UnderSymmetry>) -> F + Send,
) -> Result<Report, Stop> {
    let RunConfig {
        grant,
        limits,
        options,
    } = config;
    // loading the spec allocates before the search measures anything, so the stack is
    // admitted before the thread exists
    let stack = AdmittedStack::admit(&limits, &options)?;
    stack.run(
        "warpspec-interp",
        move |stack| {
            let prog = load(&options)?;
            let host = capability::host_of(grant);
            let result = check::run(&prog, host.authority(), limits, stack, start);
            prog.interner.check_order().map_err(Stop::Unsupported)?;
            result
        },
        |stop| stop,
    )
}

/// Runs random-walk simulation on tier 0 (`warpspec-interp`) as `config` says, on a thread
/// whose admitted stack fits its address-space limit
pub fn simulate<C: RunGrant + Send>(
    spec: &Path,
    cfg: &Path,
    sim: &SimOptions,
    config: RunConfig<C>,
) -> Result<SimReport, Stop> {
    simulate_program(sim, config, |opts, mode| load::load(spec, cfg, opts, mode))
}

/// Simulates a spec and its companion modules supplied as text.
pub fn simulate_source<C: RunGrant + Send>(
    name: &str,
    src: &str,
    cfg: &str,
    modules: &[(String, String)],
    sim: &SimOptions,
    config: RunConfig<C>,
) -> Result<SimReport, Stop> {
    simulate_program(sim, config, |opts, mode| {
        load::load_source_for(name, src, cfg, modules, opts, mode)
    })
}

fn simulate_program<C: RunGrant + Send>(
    sim: &SimOptions,
    config: RunConfig<C>,
    load: impl FnOnce(&Options, load::LoadMode) -> Result<Program, Stop> + Send,
) -> Result<SimReport, Stop> {
    let RunConfig {
        grant,
        limits,
        options,
    } = config;
    let stack = AdmittedStack::admit(&limits, &options)?;
    stack.run(
        "warpspec-interp-sim",
        move |stack| {
            let prog = load(
                &options,
                load::LoadMode::Simulate {
                    seed: Some(sim.startup_seed),
                },
            )?;
            let host = capability::host_of(grant);
            let result = simulate::run(&prog, host.authority(), sim, limits, stack);
            prog.interner.check_order().map_err(Stop::Unsupported)?;
            result
        },
        |stop| stop,
    )
}

/// Runs trace conformance (`warpspec conform`) on tier 0 (`warpspec-interp`) as `config`
/// says, returning the runner-schema JSON `Run` object on success
pub fn conform<C: RunGrant + Send>(
    spec: &Path,
    cfg: &Path,
    conform: &ConformOptions,
    config: RunConfig<C>,
) -> Result<serde_json::Value, ConformStop> {
    conform_program(conform, config, |options| {
        load::load(spec, cfg, options, load::LoadMode::Conform)
    })
}

/// Matches observations against a spec and companion modules supplied as text.
pub fn conform_source<C: RunGrant + Send>(
    name: &str,
    src: &str,
    cfg: &str,
    modules: &[(String, String)],
    conform: &ConformOptions,
    config: RunConfig<C>,
) -> Result<serde_json::Value, ConformStop> {
    conform_program(conform, config, |options| {
        load::load_source_for(name, src, cfg, modules, options, load::LoadMode::Conform)
    })
}

fn conform_program<C: RunGrant + Send>(
    conform: &ConformOptions,
    config: RunConfig<C>,
    load: impl FnOnce(&Options) -> Result<Program, Stop> + Send,
) -> Result<serde_json::Value, ConformStop> {
    let RunConfig {
        grant,
        limits,
        options,
    } = config;
    let stack = AdmittedStack::admit(&limits, &options).map_err(ConformStop::Stop)?;
    stack.run(
        "warpspec-interp-conform",
        move |stack| {
            let prog = load(&options).map_err(ConformStop::Stop)?;
            let host = capability::host_of(grant);
            let result = conform::run(&prog, host.authority(), conform, limits, stack);
            prog.interner
                .check_order()
                .map_err(|why| ConformStop::Stop(Stop::Unsupported(why)))?;
            result
        },
        ConformStop::Stop,
    )
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::time::{Duration, Instant};

    use warpspec_abi::DeniedEffect;
    use warpspec_abi::effect_gate::{AfterSearch, EffectGate, SpeculativeRun};

    use super::*;

    /// The module `M` with `body` after its one variable `x`, in a directory of its own
    struct Spec(PathBuf);

    impl Spec {
        fn new(test: &str, body: &str) -> Self {
            Self::with_cfg(test, body, "INIT Init NEXT Next")
        }

        fn with_cfg(test: &str, body: &str, cfg: &str) -> Self {
            let dir = std::env::temp_dir().join(format!(
                "warpspec_interp_probe_{}_{test}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(
                dir.join("M.tla"),
                format!("---- MODULE M ----\nEXTENDS TLC, Naturals\nVARIABLE x\n{body}\n====\n"),
            )
            .unwrap();
            std::fs::write(dir.join("M.cfg"), cfg).unwrap();
            Self(dir)
        }

        /// The probe's result once `cancel` is set `after` it starts, and how long it ran
        fn probe(
            &self,
            workers: u32,
            after: Option<Duration>,
        ) -> (
            Result<(SpeculativeReuseProof, ProbeAnswer), ProbeFailure>,
            Duration,
        ) {
            self.probe_within(workers, after, None)
        }

        /// [`Spec::probe`] with a time limit of `max_elapsed` too
        fn probe_within(
            &self,
            workers: u32,
            after: Option<Duration>,
            max_elapsed: Option<Duration>,
        ) -> (
            Result<(SpeculativeReuseProof, ProbeAnswer), ProbeFailure>,
            Duration,
        ) {
            let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
            let cancel = Cancel::default();
            let config = RunConfig {
                grant: NoEffects,
                options: Options {
                    workers,
                    ..Options::default()
                },
                limits: Limits {
                    cancel: Some(cancel.clone()),
                    max_elapsed,
                    ..Limits::default()
                },
            };
            match after {
                None if max_elapsed.is_some() => {}
                None => cancel.cancel(),
                Some(after) => {
                    std::thread::spawn(move || {
                        std::thread::sleep(after);
                        cancel.cancel();
                    });
                }
            }
            let started = Instant::now();
            let ledger = gate.probe_ledger(SpeculativeRun::Tier0);
            let result = probe(ledger, &self.0.join("M.tla"), &self.0.join("M.cfg"), config);
            (result, started.elapsed())
        }
    }

    impl Drop for Spec {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    /// A search with no end whose levels pass the size at which workers take them
    const ENDLESS: &str = "Init == x = 0\nNext == \\E i \\in 1..64 : x' = x + i";

    #[test]
    fn a_probe_given_up_before_it_starts_loads_nothing() {
        let spec = Spec::new("before", ENDLESS);
        let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
        let cancel = Cancel::default();
        cancel.cancel();
        let config = RunConfig {
            grant: NoEffects,
            options: Options::default(),
            limits: Limits {
                cancel: Some(cancel),
                ..Limits::default()
            },
        };
        // a missing module would stop a probe that loaded it
        let missing = spec.0.join("Missing.tla");
        let ledger = gate.probe_ledger(SpeculativeRun::Tier0);
        let result = probe(ledger, &missing, &spec.0.join("M.cfg"), config);
        assert!(matches!(result, Err(ProbeFailure::Cancelled)));
        assert!(matches!(
            spec.probe(1, None).0,
            Err(ProbeFailure::Cancelled)
        ));
    }

    #[test]
    fn a_probe_given_up_during_its_search_stops_with_no_answer() {
        let spec = Spec::new("during", ENDLESS);
        for workers in [1, 4] {
            let (result, took) = spec.probe(workers, Some(Duration::from_millis(200)));
            assert!(
                matches!(result, Err(ProbeFailure::Cancelled)),
                "{workers} workers: {:?}",
                result.err()
            );
            assert!(
                took < Duration::from_secs(30),
                "{workers} workers: {took:?}"
            );
        }
    }

    #[test]
    fn a_refused_effect_outranks_being_given_up() {
        let spec = Spec::new("refused", &format!("ASSUME PrintT(\"start\")\n{ENDLESS}"));
        let (result, _) = spec.probe(1, Some(Duration::from_millis(200)));
        assert_eq!(
            result.err(),
            Some(ProbeFailure::Reuse(ReuseBlockedReason::Denied(
                DeniedEffect::Print
            )))
        );
    }

    /// The last of Init's states past `x = <<0>>`, more than a probe counts before it is given
    /// up
    const MANY: u64 = 1_000_000_000;

    /// Whether `spec`'s probe stops with no answer once it is given up, or passes its time
    /// limit, while counting the initial states TLC's totals count past an error
    fn cut_short_while_counting(spec: &Spec) {
        let (given_up, took) = spec.probe(1, Some(Duration::from_millis(200)));
        assert!(
            matches!(given_up, Err(ProbeFailure::Cancelled)),
            "{:?}",
            given_up.map(|(_, answer)| answer)
        );
        assert!(took < Duration::from_secs(30), "{took:?}");
        let (late, took) = spec.probe_within(1, None, Some(Duration::from_millis(200)));
        assert!(
            matches!(late, Err(ProbeFailure::Stopped(Stop::Limit(_)))),
            "{:?}",
            late.map(|(_, answer)| answer)
        );
        assert!(took < Duration::from_secs(30), "{took:?}");
    }

    #[test]
    fn a_probe_cut_short_counting_initial_states_past_an_error_has_no_answer() {
        // the constraint indexes past a tuple Init built, a FingerprintException TLC counts
        // every initial state past for its totals
        let body = |last: u64| {
            format!(
                "Init == x = <<0>> \\/ \\E i \\in 1..{last} : x = <<i>>\nNext == UNCHANGED x\n\
                 Bound == x[2] = 0"
            )
        };
        let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nCHECK_DEADLOCK FALSE\n";
        let few = Spec::with_cfg("counted", &body(2), cfg);
        match spec_answer(&few) {
            ProbeAnswer::Finished(done) => assert!(
                matches!(
                    done.report.verdict,
                    Verdict::InitError {
                        at: InitStep::State(InitTotals::Replayed(3)),
                        ..
                    }
                ),
                "{:?}",
                done.report.verdict
            ),
            ProbeAnswer::Settled(settled) => panic!("{settled:?}"),
        }
        cut_short_while_counting(&Spec::with_cfg("counting", &body(MANY), cfg));
    }

    #[test]
    fn a_probe_cut_short_counting_in_tlcs_second_pass_over_init_has_no_answer() {
        // the property's atom fails on `x = <<0>>`, so TLC passes over Init again, where the
        // invariant's index past the tuple on `x = <<1>>` is an error TLC counts every initial
        // state past
        let body = |last: u64| {
            format!(
                "Init == x = <<0>> \\/ \\E i \\in 1..{last} : x = <<i>>\nNext == UNCHANGED x\n\
                 Inv == x[1] = 0 \\/ x[2] = 0\nProp == <>(1 \\div x[1] = 0)"
            )
        };
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        let few = Spec::with_cfg("second_counted", &body(2), cfg);
        match spec_answer(&few) {
            ProbeAnswer::Finished(done) => assert!(
                matches!(
                    done.report.verdict,
                    Verdict::InvariantError {
                        at: InvariantErrorAt::Initial(InitTotals::Replayed(3)),
                        ..
                    }
                ),
                "{:?}",
                done.report.verdict
            ),
            ProbeAnswer::Settled(settled) => panic!("{settled:?}"),
        }
        cut_short_while_counting(&Spec::with_cfg("second_counting", &body(MANY), cfg));
    }

    /// The answer of `spec`'s probe, run to its end
    fn spec_answer(spec: &Spec) -> ProbeAnswer {
        let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
        let ledger = gate.probe_ledger(SpeculativeRun::Tier0);
        let config = RunConfig {
            grant: NoEffects,
            options: Options {
                workers: 1,
                ..Options::default()
            },
            limits: Limits::default(),
        };
        probe(ledger, &spec.0.join("M.tla"), &spec.0.join("M.cfg"), config)
            .map(|(_, answer)| answer)
            .unwrap_or_else(|failure| panic!("{failure:?}"))
    }
}
