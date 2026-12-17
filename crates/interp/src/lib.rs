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
//! decides its effects for its whole life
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
mod conform;
mod diag;
mod early;
mod error;
mod eval;
mod execution;
mod finalize;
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
mod value;

use std::path::{Path, PathBuf};

pub use capability::{
    Capability, CapturedInputs, Live, LiveEffects, NoEffects, Recorded, RunEffects, RunGrant,
};
pub use check::{
    Cancel, InitCount, InitDiagnostic, InitReported, InitStep, InitTotals, InvariantErrorAt, Lasso,
    Limits, MemoryLimit, NextCause, POSSIBLE_REGISTER, PossibleRegisters, Printed, Progress,
    PropertyKind, Pruner, RecoveredTrace, Replay, Report, Stats, Stop, Trace, UnderSymmetry,
    Verdict,
};
pub use conform::{ConformOptions, ConformStop};
pub use diag::{
    ActionCoverage, ContinueFailure, ContinueKind, ContinueRaise, CoverageReport, DumpFormat,
    DumpOption, DumpReport,
};
pub use eval::Draws;
pub use finalize::{
    DisplayRow, Finalized, PostconditionHeld, PostconditionOutcome, Postconditions, WitnessOutcome,
};
pub use java::{EffectObserver, PendingWrites, StartupWrite};
pub use load::{
    AfterAssigned, DEFAULT_MAX_SET_SIZE, FinalizerOwner, FingerprintSource, Options,
    SymmetryLiveness,
};
pub use render::ShownState;
pub use run::{
    FinalReport, Lookup, LookupRequirement, MachineRegisters, MachineSeenStates, Phase, Ready,
    ReadyRun, ReferenceMachine, RunIdentity, Searched, SearchedRun, StartupOutcome, StartupReport,
    UnusedProof, VerifiedSearchExit, startup,
};
pub use simulate::{SimOptions, SimReport, SimStats};
pub use snapshot::{CompileDecline, CompilerInput, RunConfig, StartupOutput, StartupSnapshot};
pub use warpspec_sema::{JvmProfile, JvmProperties, is_te_spec_file};
pub use warpspec_tableau::frontend::TableauError;
pub use warpspec_tlc_value::draw::DrawRecord;

/// Values and name ranks a finalizer cannot infer from the specification
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayInputs {
    /// Each startup choice in evaluation order
    pub draws: DrawRecord,
    /// Names first interned during startup, in TLC's field order
    pub names: Vec<String>,
}

/// Loads and checks the spec `spec` under the cfg `cfg`, on a thread of its own with a stack
/// deep enough for recursive definitions, or as deep as the address-space limit in `limits`
/// leaves room for
pub fn check(spec: &Path, cfg: &Path, opts: &Options, limits: Limits) -> Result<Report, Stop> {
    check_with_progress(spec, cfg, opts, limits, |_, _| |_| {})
}

/// Runs [`check`] with live counts from the coordinator. Before Init, `start` receives
/// the startup prints and symmetry information. Its callback lives only for the primary BFS
pub fn check_with_progress<F: FnMut(Progress)>(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    limits: Limits,
    start: impl FnOnce(&[Vec<String>], Option<&UnderSymmetry>) -> F + Send + 'static,
) -> Result<Report, Stop> {
    let (spec, cfg, opts): (PathBuf, PathBuf, Options) =
        (spec.to_path_buf(), cfg.to_path_buf(), opts.clone());
    let stack = eval::stack_for(limits.memory.address_space);
    // the thread's stack is the one allocation a check makes before it can admit any, and
    // loading the spec allocates before the search measures anything: both need room
    let gate = memory::Gate::new(limits.memory);
    if gate
        .admit(stack as u64, || {
            format!("no room for the interpreter's {} MiB stack", stack >> 20)
        })
        .is_err()
        && let Some(why) = gate.stopped()
    {
        return Err(Stop::Memory(why));
    }
    let worker = std::thread::Builder::new()
        .name("warpspec-interp".into())
        .stack_size(stack)
        .spawn(move || {
            let prog = load::load(&spec, &cfg, &opts, load::LoadMode::Bfs)?;
            let host = capability::RunHost::of(opts.effects.clone());
            let result = check::run(&prog, host.authority(), limits, stack, start);
            prog.interner.check_order().map_err(Stop::Unsupported)?;
            result
        });
    match worker {
        Ok(h) => h.join().unwrap_or_else(|_| {
            Err(Stop::Unsupported(
                "the interpreter panicked, which is a bug in it".into(),
            ))
        }),
        Err(e) => Err(Stop::Memory(format!(
            "the interpreter's thread did not get its {} MiB stack: {e}",
            stack >> 20
        ))),
    }
}

/// Runs random-walk simulation on tier 0 (`warpspec-interp`), on a dedicated thread with a
/// stack sized to `limits.memory.address_space`.
pub fn simulate(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    sim: &SimOptions,
    limits: Limits,
) -> Result<SimReport, Stop> {
    let (spec, cfg, opts, sim) = (
        spec.to_path_buf(),
        cfg.to_path_buf(),
        opts.clone(),
        sim.clone(),
    );
    let stack = eval::stack_for(limits.memory.address_space);
    let gate = memory::Gate::new(limits.memory);
    if gate
        .admit(stack as u64, || {
            format!("no room for the interpreter's {} MiB stack", stack >> 20)
        })
        .is_err()
        && let Some(why) = gate.stopped()
    {
        return Err(Stop::Memory(why));
    }
    let worker = std::thread::Builder::new()
        .name("warpspec-interp-sim".into())
        .stack_size(stack)
        .spawn(move || {
            let prog = load::load(
                &spec,
                &cfg,
                &opts,
                load::LoadMode::Simulate {
                    seed: Some(sim.startup_seed),
                },
            )?;
            let host = capability::RunHost::of(opts.effects.clone());
            let result = simulate::run(&prog, host.authority(), &sim, limits, stack);
            prog.interner.check_order().map_err(Stop::Unsupported)?;
            result
        });
    match worker {
        Ok(h) => h.join().unwrap_or_else(|_| {
            Err(Stop::Unsupported(
                "the interpreter panicked during simulation, which is a bug in it".into(),
            ))
        }),
        Err(e) => Err(Stop::Memory(format!(
            "the interpreter's thread did not get its {} MiB stack: {e}",
            stack >> 20
        ))),
    }
}

/// Runs trace conformance (`warpspec conform`) on tier 0 (`warpspec-interp`), returning the
/// runner-schema JSON `Run` object on success.
pub fn conform(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    conform: &ConformOptions,
    limits: Limits,
) -> Result<serde_json::Value, ConformStop> {
    let (spec, cfg, opts, conform) = (
        spec.to_path_buf(),
        cfg.to_path_buf(),
        opts.clone(),
        conform.clone(),
    );
    let stack = eval::stack_for(limits.memory.address_space);
    let gate = memory::Gate::new(limits.memory);
    if gate
        .admit(stack as u64, || {
            format!("no room for the interpreter's {} MiB stack", stack >> 20)
        })
        .is_err()
        && let Some(why) = gate.stopped()
    {
        return Err(ConformStop::Stop(Stop::Memory(why)));
    }
    let worker = std::thread::Builder::new()
        .name("warpspec-interp-conform".into())
        .stack_size(stack)
        .spawn(move || {
            let prog = load::load(&spec, &cfg, &opts, load::LoadMode::Conform)
                .map_err(ConformStop::Stop)?;
            let host = capability::RunHost::of(opts.effects.clone());
            let result = conform::run(&prog, host.authority(), &conform, limits, stack);
            prog.interner
                .check_order()
                .map_err(|why| ConformStop::Stop(Stop::Unsupported(why)))?;
            result
        });
    match worker {
        Ok(h) => h.join().unwrap_or_else(|_| {
            Err(ConformStop::Stop(Stop::Unsupported(
                "the interpreter panicked during conformance, which is a bug in it".into(),
            )))
        }),
        Err(e) => Err(ConformStop::Stop(Stop::Memory(format!(
            "the interpreter's thread did not get its {} MiB stack: {e}",
            stack >> 20
        )))),
    }
}
