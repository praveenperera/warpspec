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
mod uses;
mod value;

use std::path::Path;

use config::AdmittedStack;
use warpspec_abi::effect_gate::StartupOutcome as StartupStatus;
use warpspec_abi::{EffectGate, ReuseBlockedReason, SpeculativeReuseProof, can_reuse_speculative};

pub use capability::ProcessGrant;
pub use capability::{
    Capability, CapturedInputs, Live, LiveEffects, NoEffects, Recorded, RunGrant,
};
pub use check::{
    Cancel, CheckError, CheckMessages, InitCount, InitDiagnostic, InitReported, InitStep,
    InitTotals, InitialContext, InvariantErrorAt, Lasso, Limits, MemoryLimit, NextCause,
    NumeralSite, Outdegree, POSSIBLE_REGISTER, PossibleRegisters, PrintGroups, Printed, Progress,
    PropertyKind, Pruner, RecoveredTrace, Replay, Report, Stats, Stop, Trace, UnderSymmetry,
    Verdict,
};
pub use config::RunConfig;
pub use conform::{ConformOptions, ConformStop};
pub use diag::{
    ActionCoverage, ContinueDisplay, ContinueFailure, ContinueKind, ContinueRaise, CoverageReport,
    DumpFormat, DumpOption, DumpReport, TraceDump, TraceFormat,
};
pub use diagnostic::{DiagnosticStack, EvaluationDiagnostic};
pub use eval::Draws;
pub use finalize::{
    AliasedTrace, DisplayKind, DisplayRow, Finalized, FinalizerDef, FoldEvidence,
    PostconditionHeld, PostconditionOutcome, Postconditions, Transcript, WitnessOutcome,
};
pub use java::{EffectObserver, HeldUpdate, HeldWrite, PendingWrites, StartupWrite};
pub use load::SpecLoc;
pub use load::{AfterAssigned, DEFAULT_MAX_SET_SIZE, FinalizerOwner, FingerprintSource, Options};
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
pub use warpspec_sema::startup::PackedModel;
pub use warpspec_sema::{IntegerPolicy, JvmProfile, JvmProperties, is_te_spec_file};
pub use warpspec_tableau::frontend::TableauError;
pub use warpspec_tlc_value::draw::{DrawCall, DrawRecord, Input as DrawInput};
pub use warpspec_tlc_value::formats::print_text;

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

/// Run an effect-free check for `gate`. A denied operation disqualifies even a completed
/// report. A stopped or cancelled evaluation never receives a proof
pub fn probe(
    gate: &EffectGate,
    spec: &Path,
    cfg: &Path,
    config: RunConfig<NoEffects>,
) -> Result<(SpeculativeReuseProof, ProbeAnswer), ProbeFailure> {
    let probe = capability::Probe::new(gate);
    let config = RunConfig {
        grant: probe.clone(),
        options: config.options,
        limits: config.limits,
    };
    let result = startup(spec, cfg, config, |outcome| match outcome {
        StartupOutcome::Settled(report) => Ok(ProbeAnswer::Settled(Box::new(report))),
        StartupOutcome::Ready(ready) => {
            let (run, exit) = ready.search()?;
            Ok(ProbeAnswer::Finished(Box::new(run.finish(exit)?)))
        }
    });
    let ledger = probe.into_ledger();
    let answer = result.map_err(|stop| match ledger.refusal() {
        Some(reason) => ProbeFailure::Reuse(reason),
        None => ProbeFailure::Stopped(stop),
    })?;
    let status = match answer {
        ProbeAnswer::Settled(_) => StartupStatus::Failed,
        ProbeAnswer::Finished(_) => StartupStatus::Evaluated,
    };
    let proof = can_reuse_speculative(ledger.complete(status)).map_err(ProbeFailure::Reuse)?;
    Ok((proof, answer))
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
    start: impl FnOnce(&[Vec<String>], Option<&UnderSymmetry>) -> F + Send,
) -> Result<Report, Stop> {
    let RunConfig {
        grant,
        limits,
        options,
    } = config;
    // loading the spec allocates before the search measures anything, so the stack is
    // admitted before the thread exists
    let stack = AdmittedStack::admit(limits.memory)?;
    stack.run(
        "warpspec-interp",
        move |stack| {
            let prog = load::load(spec, cfg, &options, load::LoadMode::Bfs)?;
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
    let RunConfig {
        grant,
        limits,
        options,
    } = config;
    let stack = AdmittedStack::admit(limits.memory)?;
    stack.run(
        "warpspec-interp-sim",
        move |stack| {
            let prog = load::load(
                spec,
                cfg,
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
    let RunConfig {
        grant,
        limits,
        options,
    } = config;
    let stack = AdmittedStack::admit(limits.memory).map_err(ConformStop::Stop)?;
    stack.run(
        "warpspec-interp-conform",
        move |stack| {
            let prog = load::load(spec, cfg, &options, load::LoadMode::Conform)
                .map_err(ConformStop::Stop)?;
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
