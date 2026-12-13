//! Single-writer ownership of a check's external effects: TLC's prints, the files its IOUtils,
//! CBOR, CSV and Json operators write, and the processes IOUtils starts
//!
//! TLC evaluates its startup (constant definitions and `ASSUME`s) once, so each of startup's
//! effects happens once. warpspec may evaluate the same spec several times: a speculative
//! generation beside the GPU probe, a cold tier-0 check racing the compiled pipeline, the
//! compiled pipeline after tier 0 is promoted, a retry, the interpreter after the compiled
//! pipeline gives the spec up, and the evaluations after the search (an ALIAS or VIEW over a
//! trace, the cfg's `POSTCONDITION`s). This module keeps what those runs may do apart from
//! what the one authoritative run does:
//!
//! - [`StartupPhase`] holds what startup evaluation (constant definitions, `ASSUME`s, initial
//!   `TLCSet` register writes) emitted and read, and commits it once. An owner that takes over
//!   after the commit is told so ([`StartupDirective::AlreadyCommitted`]) and can record no
//!   startup effect again
//! - [`LiveExecutionPhase`] holds which engine owns the check. Its [`LiveAuthority`] names
//!   the gate that issued it, is neither `Clone` nor `Copy`, and is consumed by every handoff
//!   and by the run's end, so two owners never coexist
//! - A [`SpeculativeLedger`] is all a speculative or cancellable run gets: it writes registers
//!   privately, captures prints into its own output, skips every file write and process, and
//!   has no way to emit an effect. Completing it consumes it, and only
//!   [`can_reuse_speculative`] turns the completed ledger into a [`SpeculativeReuseProof`],
//!   and only when nothing was skipped, so the check never adopts a run that left out an
//!   effect
//! - Every re-evaluation of startup (a handoff's new owner, an adopted recheck, the trace
//!   replay, the postcondition) is refused when it could read differently from startup:
//!   one predicate, [`StartupEffectSummary::divergent_reads`], decides that everywhere
//! - The evaluations after the search ([`EffectGate::ordered_replay`],
//!   [`EffectGate::run_postcondition`]) run at most once each, in TLC's order, and only after
//!   the authoritative run reached a verdict
//!
//! A ledger records nothing once completed, and a proof cannot be copied:
//!
//! ```compile_fail,E0382
//! use warpspec_abi::effect_gate::*;
//! let gate = EffectGate::new(AfterSearch::Nothing);
//! let mut ledger = gate.speculative_ledger().unwrap();
//! let done = ledger.complete(StartupOutcome::Evaluated);
//! ledger.record(EffectEvent::External(ExternalEffect::Print));
//! ```
//!
//! ```compile_fail,E0599
//! use warpspec_abi::effect_gate::*;
//! let gate = EffectGate::new(AfterSearch::Nothing);
//! let ledger = gate.speculative_ledger().unwrap();
//! let proof = can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).unwrap();
//! let copy = proof.clone();
//! ```

use core::fmt;
use core::num::NonZeroU32;
use core::sync::atomic::{AtomicU32, Ordering};

/// A count of effects that saturates at `u32::MAX` rather than wrapping, so a run with more
/// effects than the field holds never reads as one with none
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct EffectCount(u32);

impl EffectCount {
    /// No effect
    pub const ZERO: Self = Self(0);

    /// The value at which the count stops growing
    pub const SATURATED: Self = Self(u32::MAX);

    /// The count, `u32::MAX` once saturated
    #[inline]
    pub const fn get(self) -> u32 {
        self.0
    }

    /// Whether no effect was counted
    #[inline]
    pub const fn is_zero(self) -> bool {
        self.0 == 0
    }

    /// Whether the count reached `u32::MAX` and may stand for more effects than it says
    #[inline]
    pub const fn is_saturated(self) -> bool {
        self.0 == u32::MAX
    }

    /// The count plus one, staying at [`EffectCount::SATURATED`] once there
    #[inline]
    #[must_use]
    pub const fn incremented(self) -> Self {
        Self(self.0.saturating_add(1))
    }

    /// The sum of two counts, saturating
    #[inline]
    #[must_use]
    pub const fn saturating_add(self, other: Self) -> Self {
        Self(self.0.saturating_add(other.0))
    }
}

impl fmt::Display for EffectCount {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_saturated() {
            write!(f, "at least {}", self.0)
        } else {
            write!(f, "{}", self.0)
        }
    }
}

/// An effect another process or person sees
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExternalEffect {
    /// A line printed through `Print` or `PrintT`
    Print,
    /// A file written by an IOUtils, CBOR, CSV or Json operator
    FileWrite,
    /// A process started by IOUtils (`IOExec`, `IOEnvExec`)
    ProcessRun,
}

impl ExternalEffect {
    /// Whether it changes what a later read of the environment or a file sees
    pub const fn changes_world(self) -> bool {
        match self {
            ExternalEffect::Print => false,
            ExternalEffect::FileWrite | ExternalEffect::ProcessRun => true,
        }
    }
}

/// A read of something outside the spec and cfg
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Observation {
    /// A read whose value a record keeps, which every later evaluation replays, so they see
    /// what this one saw
    Recorded,
    /// An unrecorded read of the environment or a file, which a later evaluation makes again
    /// and sees the same unless the check changed the world after it
    World,
    /// An unrecorded read of the clock or a random draw, which a later evaluation makes again
    /// and may see differently
    Nondeterministic,
}

/// One thing an evaluation did that the gate accounts for
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectEvent {
    /// A `TLCSet` register write, which stays inside the run that makes it
    RegisterWrite,
    /// An effect outside the process
    External(ExternalEffect),
    /// A read of something outside the spec and cfg
    Observe(Observation),
}

/// What an evaluation wrote, printed, changed and read, in the counts that decide whether
/// re-evaluating it reads the same
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StartupEffectSummary {
    register_writes: EffectCount,
    prints: EffectCount,
    file_writes: EffectCount,
    process_runs: EffectCount,
    recorded_reads: EffectCount,
    world_reads: EffectCount,
    nondeterministic_reads: EffectCount,
    stale_world_reads: EffectCount,
}

impl StartupEffectSummary {
    /// A summary with nothing counted
    pub const EMPTY: Self = Self {
        register_writes: EffectCount::ZERO,
        prints: EffectCount::ZERO,
        file_writes: EffectCount::ZERO,
        process_runs: EffectCount::ZERO,
        recorded_reads: EffectCount::ZERO,
        world_reads: EffectCount::ZERO,
        nondeterministic_reads: EffectCount::ZERO,
        stale_world_reads: EffectCount::ZERO,
    };

    /// `TLCSet` register writes
    pub const fn register_writes(&self) -> EffectCount {
        self.register_writes
    }

    /// `Print` and `PrintT` lines
    pub const fn prints(&self) -> EffectCount {
        self.prints
    }

    /// Files written
    pub const fn file_writes(&self) -> EffectCount {
        self.file_writes
    }

    /// Processes started
    pub const fn process_runs(&self) -> EffectCount {
        self.process_runs
    }

    /// Reads a record keeps for later evaluations
    pub const fn recorded_reads(&self) -> EffectCount {
        self.recorded_reads
    }

    /// Unrecorded reads of the environment or a file
    pub const fn world_reads(&self) -> EffectCount {
        self.world_reads
    }

    /// Unrecorded reads of the clock and random draws
    pub const fn nondeterministic_reads(&self) -> EffectCount {
        self.nondeterministic_reads
    }

    /// Every external effect: prints, file writes and process runs
    pub const fn external_effects(&self) -> EffectCount {
        self.prints
            .saturating_add(self.file_writes)
            .saturating_add(self.process_runs)
    }

    /// Whether a file was written or a process started
    pub const fn changed_world(&self) -> bool {
        !self.file_writes.is_zero() || !self.process_runs.is_zero()
    }

    /// Reads a re-evaluation could see differently, as no record keeps them: every
    /// unrecorded clock read and random draw, and every unrecorded world read made before a
    /// later file write or process changed what it read. Zero means re-evaluating reads the
    /// same. Every engine and every transition asks this one question
    pub const fn divergent_reads(&self) -> EffectCount {
        self.nondeterministic_reads
            .saturating_add(self.stale_world_reads)
    }

    /// The summary with `event` counted
    const fn counted(mut self, event: EffectEvent) -> Self {
        match event {
            EffectEvent::RegisterWrite => self.register_writes = self.register_writes.incremented(),
            EffectEvent::External(effect) => {
                match effect {
                    ExternalEffect::Print => self.prints = self.prints.incremented(),
                    ExternalEffect::FileWrite => self.file_writes = self.file_writes.incremented(),
                    ExternalEffect::ProcessRun => {
                        self.process_runs = self.process_runs.incremented();
                    }
                }
                // every world read so far came before this change, so a re-evaluation would
                // read past it
                if effect.changes_world() {
                    self.stale_world_reads = self.world_reads;
                }
            }
            EffectEvent::Observe(Observation::Recorded) => {
                self.recorded_reads = self.recorded_reads.incremented();
            }
            EffectEvent::Observe(Observation::World) => {
                self.world_reads = self.world_reads.incremented();
            }
            EffectEvent::Observe(Observation::Nondeterministic) => {
                self.nondeterministic_reads = self.nondeterministic_reads.incremented();
            }
        }
        self
    }
}

/// How startup evaluation ended, as an engine that finished it commits it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StartupOutcome {
    /// Every constant definition and `ASSUME` evaluated, so the search may start
    Evaluated,
    /// TLC's error at startup (a failed `ASSUME`, an evaluation error), which is the check's
    /// verdict, so no search follows
    Failed,
}

/// How startup evaluation ended, including a run that stopped during it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StartupStatus {
    /// Every constant definition and `ASSUME` evaluated
    Evaluated,
    /// TLC's error at startup
    Failed,
    /// The run stopped during startup, which is committed as it stood so nothing repeats it
    Unresolved,
}

impl From<StartupOutcome> for StartupStatus {
    fn from(outcome: StartupOutcome) -> Self {
        match outcome {
            StartupOutcome::Evaluated => StartupStatus::Evaluated,
            StartupOutcome::Failed => StartupStatus::Failed,
        }
    }
}

/// What startup evaluation emitted and read, and how it ended
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StartupRecord {
    /// How it ended
    pub status: StartupStatus,
    /// What it emitted, wrote and read
    pub summary: StartupEffectSummary,
}

/// Where the check's startup inputs and observations stand
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StartupPhase {
    /// No authoritative run has started startup evaluation
    #[default]
    Pending,
    /// The authoritative run is evaluating startup, having done this much so far
    InProgress(StartupEffectSummary),
    /// Startup's effects happened once, as recorded here, and never happen again
    Committed(StartupRecord),
}

/// What a new authoritative owner does about startup
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StartupDirective {
    /// Evaluate startup, performing its effects through [`EffectGate::record_startup`], then
    /// [`EffectGate::commit_startup`]
    Perform,
    /// An earlier owner or an adopted run committed startup: evaluate it with every effect
    /// withheld, reading what the record keeps, and record none of it
    AlreadyCommitted(StartupRecord),
}

/// Whether anything evaluates the spec again after the search: an ALIAS over a trace, a VIEW
/// for `-view`, or a `POSTCONDITION`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AfterSearch {
    /// Nothing does
    Nothing,
    /// Something does, so startup may make no read it could see differently, and the gate
    /// refuses such an event when it happens rather than after the search
    Reevaluates,
}

/// The engine that owns the check's live execution
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LiveOwner {
    /// The tier-0 interpreter checking the spec itself: the interpreter alone, or a cold or
    /// racing check whose speculative run the check adopted
    Tier0,
    /// The compiled pipeline: the generated model on the CPU or a GPU
    Compiled,
    /// The interpreter checking a spec the compiled pipeline gave up
    InterpFallback,
}

/// An engine that may own the check first; the interpreter fallback only takes over from the
/// compiled pipeline
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FirstOwner {
    /// The tier-0 interpreter
    Tier0,
    /// The compiled pipeline
    Compiled,
}

impl From<FirstOwner> for LiveOwner {
    fn from(owner: FirstOwner) -> Self {
        match owner {
            FirstOwner::Tier0 => LiveOwner::Tier0,
            FirstOwner::Compiled => LiveOwner::Compiled,
        }
    }
}

/// A change of authoritative owner that restarts the search under the new one
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Handoff {
    /// The compiled pipeline hands the check to the interpreter outright, whose verdict
    /// replaces its own whatever it is
    FallbackToInterp,
    /// The same engine starts the check again
    Retry,
}

impl Handoff {
    /// The owner this handoff leaves the check with when `from` owns it, `None` where it does
    /// not apply to `from`
    pub const fn target(self, from: LiveOwner) -> Option<LiveOwner> {
        match (self, from) {
            (Handoff::FallbackToInterp, LiveOwner::Compiled) => Some(LiveOwner::InterpFallback),
            (Handoff::FallbackToInterp, LiveOwner::Tier0 | LiveOwner::InterpFallback) => None,
            (Handoff::Retry, owner) => Some(owner),
        }
    }
}

/// Whether TLC follows a verdict with its finalizers (`POSTCONDITION` and `_POSSIBLE`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Finalizers {
    /// TLC runs them, as after a passed check, a violation or a deadlock
    Follow,
    /// TLC skips them, as after an evaluation error
    Skip,
}

/// How the authoritative run ended
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RunEnding {
    /// A verdict TLC would give
    Verdict(Finalizers),
    /// Stopped or unresolved, with no TLC verdict, so nothing after the search runs
    Unresolved,
}

/// Whether the trace replay after the search ran
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayState {
    /// Not yet
    NotRun,
    /// Once, as it may
    Ran,
}

/// Where the check's live execution stands
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum LiveExecutionPhase {
    /// No authoritative owner yet: only speculative runs, which emit nothing
    #[default]
    Unowned,
    /// `owner` runs the check under the authority with this epoch
    Running {
        /// The engine running it
        owner: LiveOwner,
        /// The epoch its [`LiveAuthority`] carries
        epoch: u32,
    },
    /// The authoritative run reached a verdict
    Finished {
        /// The engine that reached it
        owner: LiveOwner,
        /// Whether TLC follows the verdict with its finalizers
        finalizers: Finalizers,
        /// Whether the trace replay after the search ran
        replay: ReplayState,
    },
    /// The authoritative run stopped with no verdict
    Stopped {
        /// The engine that stopped
        owner: LiveOwner,
    },
    /// The postcondition ran after a verdict, which ends the check
    Finalized {
        /// The engine that reached the verdict
        owner: LiveOwner,
    },
}

/// What the authoritative run's search emitted after startup
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SearchEffects {
    emitted: EffectCount,
    world_changes: EffectCount,
}

impl SearchEffects {
    /// External effects the search emitted
    pub const fn emitted(&self) -> EffectCount {
        self.emitted
    }

    /// File writes and processes among them
    pub const fn world_changes(&self) -> EffectCount {
        self.world_changes
    }
}

/// Identifies one gate, so an authority, ledger or proof from another is refused
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct GateId(NonZeroU32);

/// The next gate's id; never wraps, so no two gates in a process share one
static NEXT_GATE_ID: AtomicU32 = AtomicU32::new(1);

impl GateId {
    /// A fresh id, `None` once every `u32` was handed out
    fn allocate() -> Option<Self> {
        // a compare-exchange loop, as newer toolchains deprecate `fetch_update`
        let mut current = NEXT_GATE_ID.load(Ordering::Relaxed);
        loop {
            let next = current.checked_add(1)?;
            match NEXT_GATE_ID.compare_exchange_weak(
                current,
                next,
                Ordering::Relaxed,
                Ordering::Relaxed,
            ) {
                Ok(_) => return NonZeroU32::new(current).map(GateId),
                Err(seen) => current = seen,
            }
        }
    }
}

/// The right to emit the check's external effects, held by exactly one run. Neither `Clone`
/// nor `Copy`: a handoff or the run's end consumes it
#[derive(Debug, PartialEq, Eq)]
pub struct LiveAuthority {
    gate: GateId,
    owner: LiveOwner,
    epoch: u32,
}

impl LiveAuthority {
    /// The engine holding it
    pub const fn owner(&self) -> LiveOwner {
        self.owner
    }

    /// The epoch the gate issued it under
    pub const fn epoch(&self) -> u32 {
        self.epoch
    }
}

/// A new authoritative owner's authority, and what it does about startup
#[derive(Debug, PartialEq, Eq)]
pub struct LiveGrant {
    /// The right to emit the check's external effects
    pub authority: LiveAuthority,
    /// What the owner does about startup
    pub startup: StartupDirective,
}

/// How a run may treat external effects, chosen when it starts
#[derive(Debug, PartialEq, Eq)]
pub enum EffectPermission {
    /// A cancellable probe, a background compilation, a speculative generation or a fallback
    /// recheck whose verdict may be set aside: it writes registers privately, captures prints
    /// into its own output, emits nothing, and accounts for what it skipped in its ledger
    SpeculativePrivate(SpeculativeLedger),
    /// The check's unique owner, which emits its external effects and may reach the verdict
    /// that the finalizers follow
    LiveAuthoritative(LiveGrant),
}

/// How a speculative run handled one effect
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpeculativeEffect {
    /// The register write applied to the run's own registers only
    PrivateRegisterWrite,
    /// The print went into the run's own output, which the check publishes once if it adopts
    /// the run and drops otherwise
    CapturedPrint,
    /// The external effect did not happen, and the ledger counts it as skipped
    Skipped(ExternalEffect),
    /// The read happened, as evaluating needs its value
    Observed(Observation),
}

/// What a running speculative run did in place of effects. Neither `Clone` nor `Copy`, and
/// with no way to emit an effect; [`SpeculativeLedger::complete`] consumes it, so nothing is
/// recorded after the run says it is done
#[derive(Debug, PartialEq, Eq)]
pub struct SpeculativeLedger {
    gate: GateId,
    summary: StartupEffectSummary,
    skipped: EffectCount,
}

impl SpeculativeLedger {
    /// Accounts for `event`, never emitting an external effect: a print, file write or process
    /// is skipped. A run that keeps its prints in its own output uses
    /// [`SpeculativeLedger::capture_print`] instead
    pub fn record(&mut self, event: EffectEvent) -> SpeculativeEffect {
        match event {
            EffectEvent::RegisterWrite => {
                self.summary = self.summary.counted(event);
                SpeculativeEffect::PrivateRegisterWrite
            }
            EffectEvent::External(effect) => {
                self.skipped = self.skipped.incremented();
                SpeculativeEffect::Skipped(effect)
            }
            EffectEvent::Observe(observation) => {
                self.summary = self.summary.counted(event);
                SpeculativeEffect::Observed(observation)
            }
        }
    }

    /// Accounts for a print the run keeps in its own output rather than emitting
    pub fn capture_print(&mut self) -> SpeculativeEffect {
        self.summary = self
            .summary
            .counted(EffectEvent::External(ExternalEffect::Print));
        SpeculativeEffect::CapturedPrint
    }

    /// External effects the run skipped
    pub const fn skipped_external_effects(&self) -> EffectCount {
        self.skipped
    }

    /// Everything else the run counted: its private register writes, captured prints and
    /// reads
    pub const fn summary(&self) -> StartupEffectSummary {
        self.summary
    }

    /// Ends the run with startup ending as `outcome`. A run that stops before it knows is
    /// dropped instead, as is a cancelled one: it emitted nothing, so dropping it loses no
    /// effect another run must make
    pub fn complete(self, outcome: StartupOutcome) -> CompletedLedger {
        CompletedLedger {
            gate: self.gate,
            summary: self.summary,
            skipped: self.skipped,
            outcome,
        }
    }
}

/// A completed speculative run's ledger, to which nothing more is recorded
#[derive(Debug, PartialEq, Eq)]
pub struct CompletedLedger {
    gate: GateId,
    summary: StartupEffectSummary,
    skipped: EffectCount,
    outcome: StartupOutcome,
}

impl CompletedLedger {
    /// How the run's startup ended
    pub const fn outcome(&self) -> StartupOutcome {
        self.outcome
    }

    /// `TLCSet` register writes the run applied privately
    pub const fn private_register_writes(&self) -> EffectCount {
        self.summary.register_writes
    }

    /// External effects the run skipped
    pub const fn skipped_external_effects(&self) -> EffectCount {
        self.skipped
    }

    /// Reads a re-evaluation could see differently ([`StartupEffectSummary::divergent_reads`])
    pub const fn observed_nondeterminism(&self) -> EffectCount {
        self.summary.divergent_reads()
    }

    /// Everything else the run counted
    pub const fn summary(&self) -> StartupEffectSummary {
        self.summary
    }
}

/// Why a speculative run's outcome cannot stand for the authoritative run's
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReuseBlockedReason {
    /// The run skipped external effects the authoritative run must make
    SkippedExternalEffect {
        /// How many it skipped
        skipped: EffectCount,
    },
    /// The run made reads no record keeps that a re-evaluation could see differently
    ObservedNondeterminism {
        /// How many such reads it made
        observations: EffectCount,
    },
}

impl fmt::Display for ReuseBlockedReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SkippedExternalEffect { skipped } => {
                write!(f, "the speculative run skipped {skipped} external effects")
            }
            Self::ObservedNondeterminism { observations } => write!(
                f,
                "the speculative run made {observations} reads that no record keeps"
            ),
        }
    }
}

impl core::error::Error for ReuseBlockedReason {}

/// Evidence that a completed speculative run skipped no external effect and made no read a
/// re-evaluation could see differently, so adopting it leaves no effect undone. Only
/// [`can_reuse_speculative`] makes one, and adopting it consumes it
#[derive(Debug, PartialEq, Eq)]
pub struct SpeculativeReuseProof {
    gate: GateId,
    record: StartupRecord,
}

impl SpeculativeReuseProof {
    /// What the speculative run did, which adoption commits; its prints are the captured ones
    /// the check publishes once
    pub const fn record(&self) -> StartupRecord {
        self.record
    }
}

/// Whether a completed speculative run's outcome may stand for the authoritative run's: only
/// with no external effect skipped and no read a re-evaluation could see differently
pub fn can_reuse_speculative(
    ledger: CompletedLedger,
) -> Result<SpeculativeReuseProof, ReuseBlockedReason> {
    if !ledger.skipped.is_zero() {
        return Err(ReuseBlockedReason::SkippedExternalEffect {
            skipped: ledger.skipped,
        });
    }
    let observations = ledger.summary.divergent_reads();
    if !observations.is_zero() {
        return Err(ReuseBlockedReason::ObservedNondeterminism { observations });
    }
    Ok(SpeculativeReuseProof {
        gate: ledger.gate,
        record: StartupRecord {
            status: ledger.outcome.into(),
            summary: ledger.summary,
        },
    })
}

/// The live owner's permission to emit one external effect now, numbered in the order the
/// gate granted it. Only the gate makes one
#[must_use = "the effect was accounted for and must now be emitted"]
#[derive(Debug, PartialEq, Eq)]
pub struct EmitPermit {
    effect: ExternalEffect,
    sequence: EffectCount,
}

impl EmitPermit {
    /// The effect to emit
    pub const fn effect(&self) -> ExternalEffect {
        self.effect
    }

    /// Its position among the effects of its stage (startup, search, replay or
    /// postcondition), from 1
    pub const fn sequence(&self) -> EffectCount {
        self.sequence
    }
}

/// How the authoritative run's startup handled one [`EffectEvent`]
#[derive(Debug, PartialEq, Eq)]
pub enum LiveStartupEffect {
    /// The register write applied, and becomes the search's initial register value
    RegisterWrite,
    /// The external effect is to be emitted now
    Emit(EmitPermit),
    /// The read happened
    Observed(Observation),
}

/// Startup's commit, which no later owner repeats
#[derive(Debug, PartialEq, Eq)]
pub struct StartupCommitted {
    record: StartupRecord,
}

impl StartupCommitted {
    /// What startup did
    pub const fn record(&self) -> StartupRecord {
        self.record
    }
}

/// Permission for the trace replay after the search (an ALIAS or VIEW over every trace the
/// verdict holds, in order): it evaluates startup with every effect withheld, reading what
/// the record keeps, and emits only its own effects, through [`OrderedReplay::emit`]
#[derive(Debug, PartialEq, Eq)]
pub struct OrderedReplay {
    startup: StartupRecord,
    emitted: EffectCount,
}

impl OrderedReplay {
    /// What startup did, which the replay reads from
    pub const fn startup(&self) -> StartupRecord {
        self.startup
    }

    /// Permits the replay to emit `effect`
    pub fn emit(&mut self, effect: ExternalEffect) -> EmitPermit {
        self.emitted = self.emitted.incremented();
        EmitPermit {
            effect,
            sequence: self.emitted,
        }
    }
}

/// Permission to evaluate the cfg's `POSTCONDITION`s, once, after a verdict TLC follows with
/// its finalizers: it evaluates startup with every effect withheld, reading what the record
/// keeps, and emits only its own effects, through [`PostconditionRun::emit`]
#[derive(Debug, PartialEq, Eq)]
pub struct PostconditionRun {
    startup: StartupRecord,
    emitted: EffectCount,
}

impl PostconditionRun {
    /// What startup did, which the postcondition reads from
    pub const fn startup(&self) -> StartupRecord {
        self.startup
    }

    /// Permits the postcondition to emit `effect`
    pub fn emit(&mut self, effect: ExternalEffect) -> EmitPermit {
        self.emitted = self.emitted.incremented();
        EmitPermit {
            effect,
            sequence: self.emitted,
        }
    }
}

/// A transition the gate refused, leaving its state as it was
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectGateError {
    /// Every gate id a `u32` holds was handed out in this process
    GateIdsExhausted,
    /// The authority, ledger or proof came from another gate
    ForeignGate,
    /// An authoritative owner already runs the check
    LiveAlreadyOwned,
    /// The authoritative run already ended, so no owner takes over
    RunAlreadyEnded,
    /// No authoritative owner runs the check
    NoLiveOwner,
    /// The authority is not the one the gate issued to the current owner
    StaleAuthority,
    /// Startup's effects were committed already, and never happen twice
    StartupAlreadyCommitted,
    /// Startup evaluation emitted effects that are not committed, which a handoff or
    /// adoption now would repeat or lose
    StartupInProgress,
    /// Startup has not been committed, so the search may not emit or end with a verdict
    StartupNotCommitted,
    /// Startup ended as given, which allows no search effect or verdict that needs one
    StartupDidNotEvaluate {
        /// How startup ended
        status: StartupStatus,
    },
    /// The handoff does not apply to the current owner
    InvalidHandoff {
        /// The current owner
        from: LiveOwner,
        /// The refused handoff
        handoff: Handoff,
    },
    /// The current owner emitted search effects, which a restarted search would emit again
    SearchEffectsEmitted {
        /// How many it emitted
        emitted: EffectCount,
    },
    /// The gate issued every epoch a `u32` holds
    EpochExhausted,
    /// Re-evaluating startup could read differently from startup, as it made reads no record
    /// keeps ([`StartupEffectSummary::divergent_reads`])
    ReevaluationWouldDiverge {
        /// How many such reads
        divergent_reads: EffectCount,
    },
    /// No authoritative run has reached a verdict yet
    NotFinished,
    /// The authoritative run stopped with no verdict, so nothing after the search runs
    RunStopped,
    /// The verdict is one TLC does not follow with its finalizers
    FinalizersSkipped,
    /// The trace replay already ran
    ReplayAlreadyRun,
    /// The postcondition ran already, and TLC replays the trace before it
    ReplayAfterPostcondition,
    /// The postcondition already ran
    PostconditionAlreadyRun,
}

impl fmt::Display for EffectGateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::GateIdsExhausted => f.write_str("every effect gate id was handed out"),
            Self::ForeignGate => f.write_str("the authority or proof belongs to another check"),
            Self::LiveAlreadyOwned => f.write_str("an authoritative run already owns the check"),
            Self::RunAlreadyEnded => f.write_str("the authoritative run already ended"),
            Self::NoLiveOwner => f.write_str("no authoritative run owns the check"),
            Self::StaleAuthority => f.write_str("the authority is not the current owner's"),
            Self::StartupAlreadyCommitted => f.write_str("startup's effects were committed"),
            Self::StartupInProgress => f.write_str("startup evaluation is under way"),
            Self::StartupNotCommitted => f.write_str("startup has not been committed"),
            Self::StartupDidNotEvaluate { status } => f.write_str(match status {
                StartupStatus::Evaluated => "startup evaluated",
                StartupStatus::Failed => "startup failed, so no search follows",
                StartupStatus::Unresolved => "startup did not finish",
            }),
            Self::InvalidHandoff { from, handoff } => {
                let from = match from {
                    LiveOwner::Tier0 => "tier 0",
                    LiveOwner::Compiled => "the compiled pipeline",
                    LiveOwner::InterpFallback => "the interpreter fallback",
                };
                let handoff = match handoff {
                    Handoff::FallbackToInterp => "a fallback to the interpreter",
                    Handoff::Retry => "a retry",
                };
                write!(f, "{from} cannot make {handoff}")
            }
            Self::SearchEffectsEmitted { emitted } => write!(
                f,
                "the search emitted {emitted} external effects a restart would repeat"
            ),
            Self::EpochExhausted => f.write_str("the gate issued every epoch"),
            Self::ReevaluationWouldDiverge { divergent_reads } => write!(
                f,
                "startup made {divergent_reads} reads no record keeps, which a re-evaluation \
                 could see differently"
            ),
            Self::NotFinished => f.write_str("no authoritative run reached a verdict"),
            Self::RunStopped => f.write_str("the authoritative run stopped with no verdict"),
            Self::FinalizersSkipped => f.write_str("TLC runs no finalizer after this verdict"),
            Self::ReplayAlreadyRun => f.write_str("the trace replay already ran"),
            Self::ReplayAfterPostcondition => {
                f.write_str("the trace replay comes before the postcondition")
            }
            Self::PostconditionAlreadyRun => f.write_str("the postcondition already ran"),
        }
    }
}

impl core::error::Error for EffectGateError {}

/// A refused transition that consumed something, given back unchanged with the reason
#[derive(Debug, PartialEq, Eq)]
pub struct Refused<T> {
    /// What the transition would have consumed
    pub kept: T,
    /// Why it was refused
    pub error: EffectGateError,
}

/// The single writer of one check's external effects: what startup did, which engine owns
/// the check, and what runs after the search. Neither `Clone` nor `Copy`, as a copy would be
/// a second writer
#[derive(Debug, PartialEq, Eq)]
pub struct EffectGate {
    id: Option<GateId>,
    after: AfterSearch,
    startup: StartupPhase,
    live: LiveExecutionPhase,
    search: SearchEffects,
    last_epoch: u32,
}

impl EffectGate {
    /// A gate for one check, with startup pending and no owner. `after` says whether anything
    /// evaluates the spec again after the search
    pub fn new(after: AfterSearch) -> Self {
        Self {
            id: GateId::allocate(),
            after,
            startup: StartupPhase::Pending,
            live: LiveExecutionPhase::Unowned,
            search: SearchEffects::default(),
            last_epoch: 0,
        }
    }

    /// Where startup stands
    pub const fn startup(&self) -> StartupPhase {
        self.startup
    }

    /// Where live execution stands
    pub const fn live(&self) -> LiveExecutionPhase {
        self.live
    }

    /// What the authoritative run's search emitted
    pub const fn search(&self) -> SearchEffects {
        self.search
    }

    /// Whether anything evaluates the spec again after the search
    pub const fn after_search(&self) -> AfterSearch {
        self.after
    }

    /// This gate's id
    fn id(&self) -> Result<GateId, EffectGateError> {
        self.id.ok_or(EffectGateError::GateIdsExhausted)
    }

    /// Refuses `gate` unless it is this one
    fn own(&self, gate: GateId) -> Result<(), EffectGateError> {
        if self.id()? == gate {
            Ok(())
        } else {
            Err(EffectGateError::ForeignGate)
        }
    }

    /// A ledger for a speculative run of this check, which the check may later adopt
    pub fn speculative_ledger(&self) -> Result<SpeculativeLedger, EffectGateError> {
        Ok(SpeculativeLedger {
            gate: self.id()?,
            summary: StartupEffectSummary::EMPTY,
            skipped: EffectCount::ZERO,
        })
    }

    /// Refuses startup as committed when a re-evaluation of it could read differently
    fn reevaluable(record: StartupRecord) -> Result<StartupRecord, EffectGateError> {
        let divergent_reads = record.summary.divergent_reads();
        if divergent_reads.is_zero() {
            Ok(record)
        } else {
            Err(EffectGateError::ReevaluationWouldDiverge { divergent_reads })
        }
    }

    /// What a new owner does about startup, as it stands. A startup that emitted nothing yet
    /// starts over, as the new owner evaluates it anew
    fn directive(&self) -> Result<(StartupPhase, StartupDirective), EffectGateError> {
        match self.startup {
            StartupPhase::Pending => Ok((StartupPhase::Pending, StartupDirective::Perform)),
            StartupPhase::InProgress(summary) if summary.external_effects().is_zero() => {
                Ok((StartupPhase::Pending, StartupDirective::Perform))
            }
            StartupPhase::InProgress(_) => Err(EffectGateError::StartupInProgress),
            StartupPhase::Committed(record) => Ok((
                self.startup,
                StartupDirective::AlreadyCommitted(Self::reevaluable(record)?),
            )),
        }
    }

    /// The next epoch, which no earlier authority carries
    fn next_epoch(&self) -> Result<u32, EffectGateError> {
        self.last_epoch
            .checked_add(1)
            .ok_or(EffectGateError::EpochExhausted)
    }

    /// Makes `owner` the running owner under `epoch` and returns its grant
    fn install(
        &mut self,
        gate: GateId,
        owner: LiveOwner,
        epoch: u32,
        startup: StartupPhase,
        directive: StartupDirective,
    ) -> LiveGrant {
        self.last_epoch = epoch;
        self.startup = startup;
        self.live = LiveExecutionPhase::Running { owner, epoch };
        self.search = SearchEffects::default();
        LiveGrant {
            authority: LiveAuthority { gate, owner, epoch },
            startup: directive,
        }
    }

    /// Refuses a new first owner unless none ever ran
    fn unowned(&self) -> Result<(), EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned => Ok(()),
            LiveExecutionPhase::Running { .. } => Err(EffectGateError::LiveAlreadyOwned),
            LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Finalized { .. } => Err(EffectGateError::RunAlreadyEnded),
        }
    }

    /// Refuses `authority` unless it is the running owner's
    fn running(&self, authority: &LiveAuthority) -> Result<(), EffectGateError> {
        self.own(authority.gate)?;
        match self.live {
            LiveExecutionPhase::Running { owner, epoch }
                if epoch == authority.epoch && owner == authority.owner =>
            {
                Ok(())
            }
            LiveExecutionPhase::Running { .. } => Err(EffectGateError::StaleAuthority),
            LiveExecutionPhase::Unowned
            | LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Finalized { .. } => Err(EffectGateError::NoLiveOwner),
        }
    }

    /// Makes `owner` the check's first authoritative owner
    pub fn grant_live(&mut self, owner: FirstOwner) -> Result<LiveGrant, EffectGateError> {
        let gate = self.id()?;
        self.unowned()?;
        let (startup, directive) = self.directive()?;
        let epoch = self.next_epoch()?;
        Ok(self.install(gate, owner.into(), epoch, startup, directive))
    }

    /// Promotes tier 0: its speculative cold or racing check gave the spec up, and is dropped
    /// with what it captured, and the compiled pipeline becomes the first owner. Tier 0
    /// emitted nothing, so the compiled pipeline performs startup itself
    pub fn promote_tier0(
        &mut self,
        tier0: SpeculativeLedger,
    ) -> Result<LiveGrant, Refused<SpeculativeLedger>> {
        if let Err(error) = self.own(tier0.gate) {
            return Err(Refused { kept: tier0, error });
        }
        self.grant_live(FirstOwner::Compiled)
            .map_err(|error| Refused { kept: tier0, error })
    }

    /// Makes `owner` the check's first authoritative owner with a completed speculative run's
    /// outcome, committing that run's startup: it skipped nothing, so nothing is left to emit
    /// but the prints it captured, which the check publishes once
    pub fn adopt_speculative(
        &mut self,
        proof: SpeculativeReuseProof,
        owner: FirstOwner,
    ) -> Result<LiveGrant, Refused<SpeculativeReuseProof>> {
        match self.adoption(&proof) {
            Ok((gate, epoch)) => {
                let committed = StartupPhase::Committed(proof.record);
                let directive = StartupDirective::AlreadyCommitted(proof.record);
                Ok(self.install(gate, owner.into(), epoch, committed, directive))
            }
            Err(error) => Err(Refused { kept: proof, error }),
        }
    }

    /// The gate id and epoch adopting `proof` as the first owner gives
    fn adoption(&self, proof: &SpeculativeReuseProof) -> Result<(GateId, u32), EffectGateError> {
        let gate = self.id()?;
        self.own(proof.gate)?;
        self.unowned()?;
        match self.startup {
            StartupPhase::Pending => {}
            StartupPhase::InProgress(_) => return Err(EffectGateError::StartupInProgress),
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        }
        Ok((gate, self.next_epoch()?))
    }

    /// Accounts for one event of the authoritative run's startup evaluation, permitting an
    /// external effect to be emitted now. Refused once startup is committed, so no later owner
    /// performs startup's effects again, and, where something evaluates the spec after the
    /// search, refused for an event that would leave startup with a read a re-evaluation could
    /// see differently: the engine then refuses the spec, before the effect happens
    pub fn record_startup(
        &mut self,
        authority: &LiveAuthority,
        event: EffectEvent,
    ) -> Result<LiveStartupEffect, EffectGateError> {
        self.running(authority)?;
        let summary = match self.startup {
            StartupPhase::Pending => StartupEffectSummary::EMPTY,
            StartupPhase::InProgress(summary) => summary,
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        }
        .counted(event);
        let divergent_reads = summary.divergent_reads();
        if self.after == AfterSearch::Reevaluates && !divergent_reads.is_zero() {
            return Err(EffectGateError::ReevaluationWouldDiverge { divergent_reads });
        }
        self.startup = StartupPhase::InProgress(summary);
        Ok(match event {
            EffectEvent::RegisterWrite => LiveStartupEffect::RegisterWrite,
            EffectEvent::External(effect) => LiveStartupEffect::Emit(EmitPermit {
                effect,
                sequence: summary.external_effects(),
            }),
            EffectEvent::Observe(observation) => LiveStartupEffect::Observed(observation),
        })
    }

    /// Commits the authoritative run's startup as ending with `outcome`, with what
    /// [`EffectGate::record_startup`] accounted for. It happens once per check
    pub fn commit_startup(
        &mut self,
        authority: &LiveAuthority,
        outcome: StartupOutcome,
    ) -> Result<StartupCommitted, EffectGateError> {
        self.running(authority)?;
        let summary = match self.startup {
            StartupPhase::Pending => StartupEffectSummary::EMPTY,
            StartupPhase::InProgress(summary) => summary,
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        };
        let record = StartupRecord {
            status: outcome.into(),
            summary,
        };
        self.startup = StartupPhase::Committed(record);
        Ok(StartupCommitted { record })
    }

    /// Permits the authoritative run's search to emit `effect`, once startup evaluated. Where
    /// something evaluates the spec after the search, a file write or process is refused when
    /// startup made an unrecorded world read, which the re-evaluation would read past it
    pub fn emit(
        &mut self,
        authority: &LiveAuthority,
        effect: ExternalEffect,
    ) -> Result<EmitPermit, EffectGateError> {
        self.running(authority)?;
        let record = match self.startup {
            StartupPhase::Pending | StartupPhase::InProgress(_) => {
                return Err(EffectGateError::StartupNotCommitted);
            }
            StartupPhase::Committed(
                record @ StartupRecord {
                    status: StartupStatus::Evaluated,
                    ..
                },
            ) => record,
            StartupPhase::Committed(StartupRecord {
                status: status @ (StartupStatus::Failed | StartupStatus::Unresolved),
                ..
            }) => return Err(EffectGateError::StartupDidNotEvaluate { status }),
        };
        let world_reads = record.summary.world_reads;
        if self.after == AfterSearch::Reevaluates
            && effect.changes_world()
            && !world_reads.is_zero()
        {
            return Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: world_reads,
            });
        }
        self.search.emitted = self.search.emitted.incremented();
        if effect.changes_world() {
            self.search.world_changes = self.search.world_changes.incremented();
        }
        Ok(EmitPermit {
            effect,
            sequence: self.search.emitted,
        })
    }

    /// Refuses a restart of the search under a successor of `authority`'s owner
    fn restartable(&self, authority: &LiveAuthority) -> Result<GateId, EffectGateError> {
        self.running(authority)?;
        let emitted = self.search.emitted;
        if !emitted.is_zero() {
            return Err(EffectGateError::SearchEffectsEmitted { emitted });
        }
        self.id()
    }

    /// Hands the check from the current owner to the one `handoff` names, which restarts the
    /// search and re-evaluates startup. Refused once startup emitted effects it has not
    /// committed, once the search emitted an effect (the restarted search would emit it
    /// again), and when re-evaluating startup could read differently. A committed startup
    /// stays committed, and the new owner is told to perform none of it
    pub fn hand_off(
        &mut self,
        authority: LiveAuthority,
        handoff: Handoff,
    ) -> Result<LiveGrant, Refused<LiveAuthority>> {
        match self.handoff_target(&authority, handoff) {
            Ok((gate, to, startup, directive, epoch)) => {
                Ok(self.install(gate, to, epoch, startup, directive))
            }
            Err(error) => Err(Refused {
                kept: authority,
                error,
            }),
        }
    }

    /// Where `handoff` leaves the check
    fn handoff_target(
        &self,
        authority: &LiveAuthority,
        handoff: Handoff,
    ) -> Result<(GateId, LiveOwner, StartupPhase, StartupDirective, u32), EffectGateError> {
        let gate = self.restartable(authority)?;
        let from = authority.owner;
        let to = handoff
            .target(from)
            .ok_or(EffectGateError::InvalidHandoff { from, handoff })?;
        let (startup, directive) = self.directive()?;
        Ok((gate, to, startup, directive, self.next_epoch()?))
    }

    /// Hands the check from the compiled pipeline to the interpreter whose recheck ran beside
    /// it with a speculative ledger: the caller adopts it where the recheck agrees with the
    /// compiled pipeline, or where its verdict replaces the compiled pipeline's whatever it
    /// is. A recheck the caller sets aside is dropped, and the compiled pipeline keeps the
    /// check. Refused as [`EffectGate::hand_off`] is; a startup still pending is committed
    /// from the recheck's
    pub fn adopt_fallback(
        &mut self,
        compiled: LiveAuthority,
        recheck: SpeculativeReuseProof,
    ) -> Result<LiveGrant, Refused<(LiveAuthority, SpeculativeReuseProof)>> {
        match self.fallback_target(&compiled, &recheck) {
            Ok((gate, startup, directive, epoch)) => {
                Ok(self.install(gate, LiveOwner::InterpFallback, epoch, startup, directive))
            }
            Err(error) => Err(Refused {
                kept: (compiled, recheck),
                error,
            }),
        }
    }

    /// Where adopting `recheck` in place of `compiled` leaves the check
    fn fallback_target(
        &self,
        compiled: &LiveAuthority,
        recheck: &SpeculativeReuseProof,
    ) -> Result<(GateId, StartupPhase, StartupDirective, u32), EffectGateError> {
        let gate = self.restartable(compiled)?;
        self.own(recheck.gate)?;
        let handoff = Handoff::FallbackToInterp;
        handoff
            .target(compiled.owner)
            .ok_or(EffectGateError::InvalidHandoff {
                from: compiled.owner,
                handoff,
            })?;
        let (startup, directive) = match self.directive()? {
            (StartupPhase::Pending, StartupDirective::Perform) => (
                StartupPhase::Committed(recheck.record),
                StartupDirective::AlreadyCommitted(recheck.record),
            ),
            committed => committed,
        };
        Ok((gate, startup, directive, self.next_epoch()?))
    }

    /// Ends the authoritative run. A verdict needs startup committed, and a verdict TLC
    /// follows with its finalizers needs startup evaluated. A run that stops mid-startup
    /// commits what startup did as unresolved, so nothing performs it again
    pub fn finish(
        &mut self,
        authority: LiveAuthority,
        ending: RunEnding,
    ) -> Result<(), Refused<LiveAuthority>> {
        match self.ending_phases(&authority, ending) {
            Ok((startup, live)) => {
                self.startup = startup;
                self.live = live;
                Ok(())
            }
            Err(error) => Err(Refused {
                kept: authority,
                error,
            }),
        }
    }

    /// The startup and live phases `ending` leaves the check in
    fn ending_phases(
        &self,
        authority: &LiveAuthority,
        ending: RunEnding,
    ) -> Result<(StartupPhase, LiveExecutionPhase), EffectGateError> {
        self.running(authority)?;
        let owner = authority.owner;
        match ending {
            RunEnding::Unresolved => {
                let startup = match self.startup {
                    StartupPhase::InProgress(summary) => StartupPhase::Committed(StartupRecord {
                        status: StartupStatus::Unresolved,
                        summary,
                    }),
                    phase @ (StartupPhase::Pending | StartupPhase::Committed(_)) => phase,
                };
                Ok((startup, LiveExecutionPhase::Stopped { owner }))
            }
            RunEnding::Verdict(finalizers) => {
                let status = match self.startup {
                    StartupPhase::Pending => return Err(EffectGateError::StartupNotCommitted),
                    StartupPhase::InProgress(_) => return Err(EffectGateError::StartupInProgress),
                    StartupPhase::Committed(record) => record.status,
                };
                match (status, finalizers) {
                    (StartupStatus::Evaluated, Finalizers::Follow | Finalizers::Skip)
                    | (StartupStatus::Failed, Finalizers::Skip) => {}
                    (StartupStatus::Failed, Finalizers::Follow)
                    | (StartupStatus::Unresolved, _) => {
                        return Err(EffectGateError::StartupDidNotEvaluate { status });
                    }
                }
                Ok((
                    self.startup,
                    LiveExecutionPhase::Finished {
                        owner,
                        finalizers,
                        replay: ReplayState::NotRun,
                    },
                ))
            }
        }
    }

    /// The startup record an evaluation after the search reads, refusing one it could read
    /// differently, including world reads the search's file writes or processes changed
    fn post_search_startup(&self) -> Result<StartupRecord, EffectGateError> {
        let StartupPhase::Committed(record) = self.startup else {
            // a verdict needs startup committed
            return Err(EffectGateError::StartupNotCommitted);
        };
        let record = Self::reevaluable(record)?;
        let world_reads = record.summary.world_reads;
        if !self.search.world_changes.is_zero() && !world_reads.is_zero() {
            return Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: world_reads,
            });
        }
        Ok(record)
    }

    /// Permits the trace replay after the search, once, after a verdict and before the
    /// postcondition
    pub fn ordered_replay(&mut self) -> Result<OrderedReplay, EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned | LiveExecutionPhase::Running { .. } => {
                Err(EffectGateError::NotFinished)
            }
            LiveExecutionPhase::Stopped { .. } => Err(EffectGateError::RunStopped),
            LiveExecutionPhase::Finalized { .. } => Err(EffectGateError::ReplayAfterPostcondition),
            LiveExecutionPhase::Finished {
                replay: ReplayState::Ran,
                ..
            } => Err(EffectGateError::ReplayAlreadyRun),
            LiveExecutionPhase::Finished {
                owner,
                finalizers,
                replay: ReplayState::NotRun,
            } => {
                let startup = self.post_search_startup()?;
                self.live = LiveExecutionPhase::Finished {
                    owner,
                    finalizers,
                    replay: ReplayState::Ran,
                };
                Ok(OrderedReplay {
                    startup,
                    emitted: EffectCount::ZERO,
                })
            }
        }
    }

    /// Permits evaluating the cfg's `POSTCONDITION`s, once, after a verdict TLC follows with
    /// its finalizers, which ends the check
    pub fn run_postcondition(&mut self) -> Result<PostconditionRun, EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned | LiveExecutionPhase::Running { .. } => {
                Err(EffectGateError::NotFinished)
            }
            LiveExecutionPhase::Stopped { .. } => Err(EffectGateError::RunStopped),
            LiveExecutionPhase::Finalized { .. } => Err(EffectGateError::PostconditionAlreadyRun),
            LiveExecutionPhase::Finished {
                finalizers: Finalizers::Skip,
                ..
            } => Err(EffectGateError::FinalizersSkipped),
            LiveExecutionPhase::Finished {
                owner,
                finalizers: Finalizers::Follow,
                replay: ReplayState::NotRun | ReplayState::Ran,
            } => {
                let startup = self.post_search_startup()?;
                self.live = LiveExecutionPhase::Finalized { owner };
                Ok(PostconditionRun {
                    startup,
                    emitted: EffectCount::ZERO,
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::vec::Vec;

    use super::*;

    const PRINT: EffectEvent = EffectEvent::External(ExternalEffect::Print);
    const WRITE: EffectEvent = EffectEvent::External(ExternalEffect::FileWrite);
    const RUN: EffectEvent = EffectEvent::External(ExternalEffect::ProcessRun);
    const WORLD_READ: EffectEvent = EffectEvent::Observe(Observation::World);
    const RANDOM: EffectEvent = EffectEvent::Observe(Observation::Nondeterministic);
    const RECORDED: EffectEvent = EffectEvent::Observe(Observation::Recorded);

    /// A gate whose first owner performed startup with one register write and one print and
    /// committed it as evaluated
    fn committed(owner: FirstOwner, after: AfterSearch) -> (EffectGate, LiveAuthority) {
        let mut gate = EffectGate::new(after);
        let grant = gate.grant_live(owner).unwrap();
        assert_eq!(grant.startup, StartupDirective::Perform);
        let auth = grant.authority;
        gate.record_startup(&auth, EffectEvent::RegisterWrite)
            .unwrap();
        let _ = gate.record_startup(&auth, PRINT).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        (gate, auth)
    }

    /// A clean completed speculative run of `gate` with one captured print
    fn clean_proof(gate: &EffectGate) -> SpeculativeReuseProof {
        let mut ledger = gate.speculative_ledger().unwrap();
        ledger.record(EffectEvent::RegisterWrite);
        ledger.capture_print();
        ledger.record(RECORDED);
        can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).unwrap()
    }

    fn committed_record(gate: &EffectGate) -> StartupRecord {
        match gate.startup() {
            StartupPhase::Committed(record) => record,
            other => panic!("startup is {other:?}, not committed"),
        }
    }

    #[test]
    fn speculative_runs_write_registers_privately_capture_prints_and_skip_the_rest() {
        let gate = EffectGate::new(AfterSearch::Nothing);
        let EffectPermission::SpeculativePrivate(mut ledger) =
            EffectPermission::SpeculativePrivate(gate.speculative_ledger().unwrap())
        else {
            panic!("a speculative permission holds a ledger");
        };
        assert_eq!(
            ledger.record(EffectEvent::RegisterWrite),
            SpeculativeEffect::PrivateRegisterWrite
        );
        assert_eq!(ledger.capture_print(), SpeculativeEffect::CapturedPrint);
        assert_eq!(
            ledger.record(PRINT),
            SpeculativeEffect::Skipped(ExternalEffect::Print)
        );
        assert_eq!(
            ledger.record(WRITE),
            SpeculativeEffect::Skipped(ExternalEffect::FileWrite)
        );
        assert_eq!(
            ledger.record(RUN),
            SpeculativeEffect::Skipped(ExternalEffect::ProcessRun)
        );
        assert_eq!(
            ledger.record(WORLD_READ),
            SpeculativeEffect::Observed(Observation::World)
        );
        assert_eq!(ledger.skipped_external_effects().get(), 3);
        let summary = ledger.summary();
        assert_eq!(summary.register_writes().get(), 1);
        assert_eq!(summary.prints().get(), 1);
        assert!(!summary.changed_world());
        assert_eq!(summary.world_reads().get(), 1);
        // the gate saw none of it
        assert_eq!(gate.live(), LiveExecutionPhase::Unowned);
        assert_eq!(gate.startup(), StartupPhase::Pending);
    }

    #[test]
    fn any_skipped_external_effect_blocks_reuse() {
        let gate = EffectGate::new(AfterSearch::Nothing);
        for event in [PRINT, WRITE, RUN] {
            let mut ledger = gate.speculative_ledger().unwrap();
            ledger.record(EffectEvent::RegisterWrite);
            ledger.record(event);
            assert_eq!(
                can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)),
                Err(ReuseBlockedReason::SkippedExternalEffect {
                    skipped: EffectCount(1)
                })
            );
        }
    }

    #[test]
    fn a_saturated_skip_count_still_blocks_reuse() {
        let gate = EffectGate::new(AfterSearch::Nothing);
        let mut ledger = gate.speculative_ledger().unwrap();
        ledger.skipped = EffectCount(u32::MAX - 1);
        ledger.record(PRINT);
        ledger.record(PRINT);
        assert!(ledger.skipped_external_effects().is_saturated());
        assert_eq!(
            can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)),
            Err(ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount::SATURATED
            })
        );
    }

    #[test]
    fn unrecorded_nondeterministic_reads_block_reuse_and_world_reads_do_not() {
        let gate = EffectGate::new(AfterSearch::Nothing);
        let mut random = gate.speculative_ledger().unwrap();
        random.record(RANDOM);
        let random = random.complete(StartupOutcome::Evaluated);
        assert_eq!(random.observed_nondeterminism().get(), 1);
        assert_eq!(
            can_reuse_speculative(random),
            Err(ReuseBlockedReason::ObservedNondeterminism {
                observations: EffectCount(1)
            })
        );

        // a speculative run changes nothing, so rereading the environment sees the same
        let mut env = gate.speculative_ledger().unwrap();
        env.record(WORLD_READ);
        env.record(WRITE);
        let env = env.complete(StartupOutcome::Evaluated);
        assert_eq!(env.observed_nondeterminism(), EffectCount::ZERO);
        assert_eq!(
            can_reuse_speculative(env),
            Err(ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount(1)
            })
        );
        let mut env = gate.speculative_ledger().unwrap();
        env.record(WORLD_READ);
        let proof = can_reuse_speculative(env.complete(StartupOutcome::Failed)).unwrap();
        assert_eq!(proof.record().status, StartupStatus::Failed);
        assert_eq!(proof.record().summary.world_reads().get(), 1);
    }

    #[test]
    fn a_clean_speculative_run_is_adopted_and_commits_startup_once() {
        let mut gate = EffectGate::new(AfterSearch::Reevaluates);
        let proof = clean_proof(&gate);
        let record = proof.record();
        assert_eq!(record.status, StartupStatus::Evaluated);
        assert_eq!(record.summary.register_writes().get(), 1);
        assert_eq!(record.summary.prints().get(), 1);
        assert_eq!(record.summary.recorded_reads().get(), 1);

        let grant = gate.adopt_speculative(proof, FirstOwner::Tier0).unwrap();
        assert_eq!(grant.startup, StartupDirective::AlreadyCommitted(record));
        assert_eq!(committed_record(&gate), record);
        let auth = grant.authority;
        assert_eq!(auth.owner(), LiveOwner::Tier0);

        // the adopted owner cannot perform startup again
        assert_eq!(
            gate.record_startup(&auth, PRINT),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(
            gate.commit_startup(&auth, StartupOutcome::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );

        // a second clean run finds the check owned and gets its proof back
        let again = clean_proof(&gate);
        let refused = gate
            .adopt_speculative(again, FirstOwner::Compiled)
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::LiveAlreadyOwned);
        assert_eq!(refused.kept.record(), record);
        assert_eq!(committed_record(&gate), record);
    }

    #[test]
    fn a_proof_or_ledger_from_another_gate_is_refused() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let other = EffectGate::new(AfterSearch::Nothing);
        let refused = gate
            .adopt_speculative(clean_proof(&other), FirstOwner::Compiled)
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        let refused = gate
            .promote_tier0(other.speculative_ledger().unwrap())
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        assert_eq!(gate.live(), LiveExecutionPhase::Unowned);
    }

    #[test]
    fn adoption_is_refused_once_a_live_owner_ran() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let _ = gate.record_startup(&auth, PRINT).unwrap();
        let refused = gate
            .adopt_speculative(clean_proof(&gate), FirstOwner::Compiled)
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::LiveAlreadyOwned);
        // the live owner's stop commits its startup, so nothing adopts afterwards
        gate.finish(auth, RunEnding::Unresolved).unwrap();
        let refused = gate
            .adopt_speculative(clean_proof(&gate), FirstOwner::Compiled)
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::RunAlreadyEnded);
        assert_eq!(
            gate.grant_live(FirstOwner::Tier0).unwrap_err(),
            EffectGateError::RunAlreadyEnded
        );
        assert_eq!(committed_record(&gate).summary.prints().get(), 1);
    }

    #[test]
    fn live_startup_effects_are_numbered_and_commit_once() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
        assert_eq!(
            gate.record_startup(&auth, EffectEvent::RegisterWrite),
            Ok(LiveStartupEffect::RegisterWrite)
        );
        let LiveStartupEffect::Emit(first) = gate.record_startup(&auth, PRINT).unwrap() else {
            panic!("a live print is emitted");
        };
        assert_eq!(
            (first.effect(), first.sequence()),
            (ExternalEffect::Print, EffectCount(1))
        );
        let LiveStartupEffect::Emit(second) = gate.record_startup(&auth, WRITE).unwrap() else {
            panic!("a live write is emitted");
        };
        assert_eq!(
            (second.effect(), second.sequence()),
            (ExternalEffect::FileWrite, EffectCount(2))
        );
        // the search emits nothing before startup commits
        assert_eq!(
            gate.emit(&auth, ExternalEffect::Print),
            Err(EffectGateError::StartupNotCommitted)
        );
        let committed = gate
            .commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let summary = committed.record().summary;
        assert_eq!(summary.prints().get(), 1);
        assert_eq!(summary.file_writes().get(), 1);
        assert_eq!(summary.register_writes().get(), 1);
        assert_eq!(
            gate.commit_startup(&auth, StartupOutcome::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(
            gate.record_startup(&auth, PRINT),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        let search = gate.emit(&auth, ExternalEffect::Print).unwrap();
        assert_eq!(search.sequence(), EffectCount(1));
        assert_eq!(gate.search().emitted(), EffectCount(1));
        assert_eq!(committed_record(&gate), committed.record());
    }

    #[test]
    fn tier0_promotion_drops_its_ledger_and_the_compiled_pipeline_performs_startup() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let mut tier0 = gate.speculative_ledger().unwrap();
        tier0.capture_print();
        tier0.record(WRITE);
        let grant = gate.promote_tier0(tier0).unwrap();
        assert_eq!(grant.authority.owner(), LiveOwner::Compiled);
        assert_eq!(grant.startup, StartupDirective::Perform);
        let _ = gate.record_startup(&grant.authority, PRINT).unwrap();
        let _ = gate.record_startup(&grant.authority, WRITE).unwrap();
        let record = gate
            .commit_startup(&grant.authority, StartupOutcome::Evaluated)
            .unwrap()
            .record();
        // what tier 0 captured or skipped is not in the check's startup
        assert_eq!(record.summary.prints().get(), 1);
        assert_eq!(record.summary.file_writes().get(), 1);

        // a second promotion finds the compiled pipeline running
        let refused = gate
            .promote_tier0(gate.speculative_ledger().unwrap())
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::LiveAlreadyOwned);
    }

    #[test]
    fn fallback_and_retries_never_replay_committed_startup() {
        for first in [FirstOwner::Tier0, FirstOwner::Compiled] {
            let (mut gate, auth) = committed(first, AfterSearch::Nothing);
            let record = committed_record(&gate);
            let retried = gate.hand_off(auth, Handoff::Retry).unwrap();
            assert_eq!(retried.authority.owner(), LiveOwner::from(first));
            assert_eq!(retried.startup, StartupDirective::AlreadyCommitted(record));
            assert_eq!(
                gate.record_startup(&retried.authority, PRINT),
                Err(EffectGateError::StartupAlreadyCommitted)
            );
            assert_eq!(committed_record(&gate), record);
        }

        let (mut gate, compiled) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        let record = committed_record(&gate);
        let fallback = gate.hand_off(compiled, Handoff::FallbackToInterp).unwrap();
        assert_eq!(fallback.authority.owner(), LiveOwner::InterpFallback);
        assert_eq!(fallback.startup, StartupDirective::AlreadyCommitted(record));
        assert_eq!(
            gate.commit_startup(&fallback.authority, StartupOutcome::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        let retried = gate.hand_off(fallback.authority, Handoff::Retry).unwrap();
        assert_eq!(retried.authority.owner(), LiveOwner::InterpFallback);
        assert_eq!(retried.authority.epoch(), 3);
        assert_eq!(committed_record(&gate), record);
    }

    #[test]
    fn a_handoff_before_any_startup_effect_lets_the_new_owner_perform_it() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, EffectEvent::RegisterWrite)
            .unwrap();
        gate.record_startup(&auth, WORLD_READ).unwrap();
        let grant = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap();
        assert_eq!(grant.startup, StartupDirective::Perform);
        assert_eq!(gate.startup(), StartupPhase::Pending);
        let _ = gate.record_startup(&grant.authority, PRINT).unwrap();
        let record = gate
            .commit_startup(&grant.authority, StartupOutcome::Evaluated)
            .unwrap()
            .record();
        assert_eq!(record.summary.register_writes(), EffectCount::ZERO);
        assert_eq!(record.summary.prints().get(), 1);
    }

    #[test]
    fn handoffs_are_refused_mid_startup_after_search_effects_and_off_their_owner() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
        let _ = gate.record_startup(&auth, PRINT).unwrap();
        let refused = gate.hand_off(auth, Handoff::Retry).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        let auth = refused.kept;

        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let refused = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::InvalidHandoff {
                from: LiveOwner::Tier0,
                handoff: Handoff::FallbackToInterp
            }
        );
        let auth = refused.kept;

        let _ = gate.emit(&auth, ExternalEffect::Print).unwrap();
        let refused = gate.hand_off(auth, Handoff::Retry).unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::SearchEffectsEmitted {
                emitted: EffectCount(1)
            }
        );
        // a refused handoff leaves the owner running with its authority
        assert_eq!(
            gate.live(),
            LiveExecutionPhase::Running {
                owner: LiveOwner::Tier0,
                epoch: 1
            }
        );
        gate.finish(refused.kept, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        assert_eq!(Handoff::FallbackToInterp.target(LiveOwner::Tier0), None);
        assert_eq!(
            Handoff::FallbackToInterp.target(LiveOwner::InterpFallback),
            None
        );
    }

    #[test]
    fn a_handoff_whose_startup_reevaluation_could_diverge_is_refused() {
        // a startup read a file, unrecorded, then wrote it: a new owner re-reading it would
        // see the write
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
        gate.record_startup(&auth, WORLD_READ).unwrap();
        let _ = gate.record_startup(&auth, WRITE).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let refused = gate.hand_off(auth, Handoff::Retry).unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            }
        );

        // a random draw no record keeps diverges as well
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, RANDOM).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let refused = gate.adopt_fallback(auth, clean_proof(&gate)).unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            }
        );

        // a write before the read leaves the read the same on re-evaluation
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let _ = gate.record_startup(&auth, WRITE).unwrap();
        gate.record_startup(&auth, WORLD_READ).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        gate.hand_off(auth, Handoff::FallbackToInterp).unwrap();
    }

    #[test]
    fn an_adopted_fallback_recheck_takes_over_and_a_refused_one_leaves_the_compiled_owner() {
        let (mut gate, compiled) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        let record = committed_record(&gate);
        let mut recheck = gate.speculative_ledger().unwrap();
        recheck.record(PRINT);
        assert_eq!(
            can_reuse_speculative(recheck.complete(StartupOutcome::Evaluated)).unwrap_err(),
            ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount(1)
            }
        );

        let other = EffectGate::new(AfterSearch::Nothing);
        let refused = gate
            .adopt_fallback(compiled, clean_proof(&other))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        let (compiled, _) = refused.kept;
        assert!(matches!(
            gate.live(),
            LiveExecutionPhase::Running {
                owner: LiveOwner::Compiled,
                ..
            }
        ));

        let grant = gate.adopt_fallback(compiled, clean_proof(&gate)).unwrap();
        assert_eq!(grant.authority.owner(), LiveOwner::InterpFallback);
        assert_eq!(grant.startup, StartupDirective::AlreadyCommitted(record));
        // the recheck's own startup does not replace the committed one
        assert_eq!(committed_record(&gate), record);
        gate.finish(grant.authority, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        assert_eq!(
            gate.live(),
            LiveExecutionPhase::Finished {
                owner: LiveOwner::InterpFallback,
                finalizers: Finalizers::Follow,
                replay: ReplayState::NotRun
            }
        );

        // a tier-0 owner has no fallback
        let (mut gate, tier0) = committed(FirstOwner::Tier0, AfterSearch::Nothing);
        let refused = gate.adopt_fallback(tier0, clean_proof(&gate)).unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::InvalidHandoff {
                from: LiveOwner::Tier0,
                handoff: Handoff::FallbackToInterp
            }
        );
    }

    #[test]
    fn a_fallback_recheck_commits_a_startup_the_compiled_pipeline_never_reached() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let compiled = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let proof = clean_proof(&gate);
        let record = proof.record();
        let grant = gate.adopt_fallback(compiled, proof).unwrap();
        assert_eq!(grant.startup, StartupDirective::AlreadyCommitted(record));
        assert_eq!(committed_record(&gate), record);
    }

    #[test]
    fn an_authority_from_another_gate_with_the_same_owner_and_epoch_is_refused() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let mine = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let mut other = EffectGate::new(AfterSearch::Nothing);
        let theirs = other.grant_live(FirstOwner::Compiled).unwrap().authority;
        assert_eq!(
            (mine.owner(), mine.epoch()),
            (theirs.owner(), theirs.epoch())
        );
        assert_eq!(
            gate.record_startup(&theirs, PRINT),
            Err(EffectGateError::ForeignGate)
        );
        let refused = gate.finish(theirs, RunEnding::Unresolved).unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        assert!(matches!(gate.live(), LiveExecutionPhase::Running { .. }));
        gate.finish(mine, RunEnding::Unresolved).unwrap();
    }

    #[test]
    fn epoch_exhaustion_is_refused_rather_than_wrapping() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.last_epoch = u32::MAX;
        gate.live = LiveExecutionPhase::Running {
            owner: LiveOwner::Compiled,
            epoch: u32::MAX,
        };
        let auth = LiveAuthority {
            epoch: u32::MAX,
            ..auth
        };
        let refused = gate.hand_off(auth, Handoff::Retry).unwrap_err();
        assert_eq!(refused.error, EffectGateError::EpochExhausted);
    }

    #[test]
    fn replay_and_postcondition_run_once_in_order_after_a_verdict() {
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        assert_eq!(gate.ordered_replay(), Err(EffectGateError::NotFinished));
        assert_eq!(gate.run_postcondition(), Err(EffectGateError::NotFinished));
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();

        let mut replay = gate.ordered_replay().unwrap();
        assert_eq!(replay.startup().summary.prints().get(), 1);
        assert_eq!(
            replay.emit(ExternalEffect::Print).sequence(),
            EffectCount(1)
        );
        assert_eq!(
            replay.emit(ExternalEffect::Print).sequence(),
            EffectCount(2)
        );
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayAlreadyRun)
        );

        let mut post = gate.run_postcondition().unwrap();
        assert_eq!(post.startup(), replay.startup());
        let write = post.emit(ExternalEffect::FileWrite);
        assert_eq!(
            (write.effect(), write.sequence()),
            (ExternalEffect::FileWrite, EffectCount(1))
        );
        assert_eq!(
            gate.live(),
            LiveExecutionPhase::Finalized {
                owner: LiveOwner::Compiled
            }
        );
        assert_eq!(
            gate.run_postcondition(),
            Err(EffectGateError::PostconditionAlreadyRun)
        );
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayAfterPostcondition)
        );
    }

    #[test]
    fn postcondition_without_replay_still_runs_once_and_closes_replay() {
        let (mut gate, compiled) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        let auth = gate
            .hand_off(compiled, Handoff::FallbackToInterp)
            .unwrap()
            .authority;
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        gate.run_postcondition().unwrap();
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayAfterPostcondition)
        );
    }

    #[test]
    fn no_postcondition_during_speculation_after_a_stop_or_after_skipped_finalizers() {
        // only a speculative run: nothing authoritative finished
        let mut gate = EffectGate::new(AfterSearch::Reevaluates);
        let mut ledger = gate.speculative_ledger().unwrap();
        ledger.capture_print();
        assert_eq!(gate.run_postcondition(), Err(EffectGateError::NotFinished));
        assert_eq!(gate.ordered_replay(), Err(EffectGateError::NotFinished));

        let (mut stopped, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        stopped.finish(auth, RunEnding::Unresolved).unwrap();
        assert_eq!(
            stopped.run_postcondition(),
            Err(EffectGateError::RunStopped)
        );
        assert_eq!(stopped.ordered_replay(), Err(EffectGateError::RunStopped));

        // an evaluation error, which TLC follows with no finalizer, still replays its trace
        let (mut errored, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        errored
            .finish(auth, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        assert_eq!(
            errored.run_postcondition(),
            Err(EffectGateError::FinalizersSkipped)
        );
        errored.ordered_replay().unwrap();
    }

    #[test]
    fn verdicts_need_a_committed_startup_and_finalizers_an_evaluated_one() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let refused = gate
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupNotCommitted);
        let auth = refused.kept;

        let _ = gate.record_startup(&auth, PRINT).unwrap();
        let refused = gate
            .finish(auth, RunEnding::Verdict(Finalizers::Skip))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        let auth = refused.kept;

        // a failed ASSUME is a verdict TLC follows with no finalizer and no search
        gate.commit_startup(&auth, StartupOutcome::Failed).unwrap();
        let failed = EffectGateError::StartupDidNotEvaluate {
            status: StartupStatus::Failed,
        };
        assert_eq!(gate.emit(&auth, ExternalEffect::Print), Err(failed));
        let refused = gate
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap_err();
        assert_eq!(refused.error, failed);
        gate.finish(refused.kept, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        assert_eq!(
            gate.run_postcondition(),
            Err(EffectGateError::FinalizersSkipped)
        );
    }

    #[test]
    fn a_stop_mid_startup_commits_it_as_unresolved() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let _ = gate.record_startup(&auth, WRITE).unwrap();
        gate.finish(auth, RunEnding::Unresolved).unwrap();
        let record = committed_record(&gate);
        assert_eq!(record.status, StartupStatus::Unresolved);
        assert_eq!(record.summary.file_writes().get(), 1);
        assert_eq!(
            gate.live(),
            LiveExecutionPhase::Stopped {
                owner: LiveOwner::Compiled
            }
        );
    }

    #[test]
    fn a_reevaluating_check_refuses_a_divergent_startup_event_before_it_happens() {
        let mut gate = EffectGate::new(AfterSearch::Reevaluates);
        let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
        gate.record_startup(&auth, WORLD_READ).unwrap();
        let before = gate.startup();
        assert_eq!(
            gate.record_startup(&auth, WRITE),
            Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            })
        );
        assert_eq!(
            gate.record_startup(&auth, RANDOM),
            Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            })
        );
        // the refused events left startup as it was
        assert_eq!(gate.startup(), before);
        // a recorded read, a print and a write before any unrecorded world read are fine
        let mut clean = EffectGate::new(AfterSearch::Reevaluates);
        let auth = clean.grant_live(FirstOwner::Compiled).unwrap().authority;
        let _ = clean.record_startup(&auth, WRITE).unwrap();
        clean.record_startup(&auth, RECORDED).unwrap();
        clean.record_startup(&auth, WORLD_READ).unwrap();
        let _ = clean.record_startup(&auth, PRINT).unwrap();
        clean
            .commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        // but the search may not then write what startup read
        assert_eq!(
            clean.emit(&auth, ExternalEffect::FileWrite),
            Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            })
        );
        let _ = clean.emit(&auth, ExternalEffect::Print).unwrap();
        clean
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        clean.ordered_replay().unwrap();
        clean.run_postcondition().unwrap();
    }

    #[test]
    fn post_search_evaluations_refuse_reads_the_search_changed() {
        let mut gate = EffectGate::new(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, WORLD_READ).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let _ = gate.emit(&auth, ExternalEffect::ProcessRun).unwrap();
        assert_eq!(gate.search().world_changes(), EffectCount(1));
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let diverges = EffectGateError::ReevaluationWouldDiverge {
            divergent_reads: EffectCount(1),
        };
        assert_eq!(gate.ordered_replay(), Err(diverges));
        assert_eq!(gate.run_postcondition(), Err(diverges));
        // the refusals left the verdict standing
        assert_eq!(
            gate.live(),
            LiveExecutionPhase::Finished {
                owner: LiveOwner::Compiled,
                finalizers: Finalizers::Follow,
                replay: ReplayState::NotRun
            }
        );
    }

    #[test]
    fn a_finished_authority_is_consumed_and_the_check_takes_no_new_owner() {
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        let epoch = auth.epoch();
        let gate_id = auth.gate;
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        assert_eq!(
            gate.grant_live(FirstOwner::Compiled).unwrap_err(),
            EffectGateError::RunAlreadyEnded
        );
        // even a copy of the old authority finds no running owner
        let forged = LiveAuthority {
            gate: gate_id,
            owner: LiveOwner::Compiled,
            epoch,
        };
        assert_eq!(
            gate.emit(&forged, ExternalEffect::Print),
            Err(EffectGateError::NoLiveOwner)
        );
    }

    #[test]
    fn effect_counts_saturate_instead_of_wrapping() {
        assert_eq!(EffectCount::SATURATED.incremented(), EffectCount::SATURATED);
        assert_eq!(
            EffectCount(u32::MAX - 1).saturating_add(EffectCount(5)),
            EffectCount::SATURATED
        );
        assert!(!EffectCount::SATURATED.is_zero());
    }

    /// One step a driver of the gate may take
    #[derive(Clone, Copy, Debug)]
    enum Op {
        Grant(FirstOwner),
        Adopt,
        Promote,
        Startup(EffectEvent),
        Commit(StartupOutcome),
        Emit(ExternalEffect),
        HandOff(Handoff),
        Fallback,
        Finish(RunEnding),
        Replay,
        Postcondition,
    }

    const OPS: [Op; 17] = [
        Op::Grant(FirstOwner::Tier0),
        Op::Grant(FirstOwner::Compiled),
        Op::Adopt,
        Op::Promote,
        Op::Startup(PRINT),
        Op::Startup(WRITE),
        Op::Startup(WORLD_READ),
        Op::Commit(StartupOutcome::Evaluated),
        Op::Commit(StartupOutcome::Failed),
        Op::Emit(ExternalEffect::FileWrite),
        Op::HandOff(Handoff::Retry),
        Op::HandOff(Handoff::FallbackToInterp),
        Op::Fallback,
        Op::Finish(RunEnding::Verdict(Finalizers::Follow)),
        Op::Finish(RunEnding::Unresolved),
        Op::Replay,
        Op::Postcondition,
    ];

    /// What a driver saw of one sequence, to check the gate's guarantees against
    #[derive(Default)]
    struct Seen {
        startup_permits: u32,
        committed: Option<StartupRecord>,
        replays: u32,
        postconditions: u32,
        finished_with_finalizers: bool,
    }

    /// Runs `ops` against a fresh gate, asserting the invariants after every step
    fn drive(after: AfterSearch, ops: &[Op]) {
        let mut gate = EffectGate::new(after);
        let mut auth: Option<LiveAuthority> = None;
        let mut seen = Seen::default();
        for &op in ops {
            match op {
                Op::Grant(owner) => {
                    if let Ok(grant) = gate.grant_live(owner) {
                        assert!(auth.is_none(), "a second owner was granted");
                        auth = Some(grant.authority);
                    }
                }
                Op::Adopt => {
                    if let Ok(grant) = gate.adopt_speculative(clean_proof(&gate), FirstOwner::Tier0)
                    {
                        assert!(
                            auth.is_none(),
                            "a speculative run was adopted over an owner"
                        );
                        auth = Some(grant.authority);
                    }
                }
                Op::Promote => {
                    if let Ok(grant) = gate.promote_tier0(gate.speculative_ledger().unwrap()) {
                        assert!(auth.is_none(), "tier 0 was promoted over an owner");
                        auth = Some(grant.authority);
                    }
                }
                Op::Startup(event) => {
                    if let Some(a) = &auth
                        && let Ok(LiveStartupEffect::Emit(_)) = gate.record_startup(a, event)
                    {
                        assert!(seen.committed.is_none(), "startup emitted after its commit");
                        seen.startup_permits += 1;
                    }
                }
                Op::Commit(outcome) => {
                    if let Some(a) = &auth
                        && gate.commit_startup(a, outcome).is_ok()
                    {
                        assert!(seen.committed.is_none(), "startup committed twice");
                    }
                }
                Op::Emit(effect) => {
                    if let Some(a) = &auth
                        && gate.emit(a, effect).is_ok()
                    {
                        let record = committed_record(&gate);
                        assert_eq!(record.status, StartupStatus::Evaluated);
                    }
                }
                Op::HandOff(handoff) => {
                    if let Some(a) = auth.take() {
                        auth = Some(match gate.hand_off(a, handoff) {
                            Ok(grant) => grant.authority,
                            Err(refused) => refused.kept,
                        });
                    }
                }
                Op::Fallback => {
                    if let Some(a) = auth.take() {
                        auth = Some(match gate.adopt_fallback(a, clean_proof(&gate)) {
                            Ok(grant) => grant.authority,
                            Err(refused) => refused.kept.0,
                        });
                    }
                }
                Op::Finish(ending) => {
                    if let Some(a) = auth.take() {
                        match gate.finish(a, ending) {
                            Ok(()) => {
                                seen.finished_with_finalizers =
                                    ending == RunEnding::Verdict(Finalizers::Follow);
                            }
                            Err(refused) => auth = Some(refused.kept),
                        }
                    }
                }
                Op::Replay => {
                    if gate.ordered_replay().is_ok() {
                        seen.replays += 1;
                        assert_eq!(seen.postconditions, 0, "replay after the postcondition");
                    }
                }
                Op::Postcondition => {
                    if gate.run_postcondition().is_ok() {
                        seen.postconditions += 1;
                        assert!(seen.finished_with_finalizers);
                    }
                }
            }
            // one owner at a time, and only while live execution runs
            assert_eq!(
                auth.is_some(),
                matches!(gate.live(), LiveExecutionPhase::Running { .. }),
                "{ops:?}"
            );
            assert!(seen.replays <= 1 && seen.postconditions <= 1, "{ops:?}");
            // a committed startup never changes, and holds every startup effect emitted
            match (gate.startup(), seen.committed) {
                (StartupPhase::Committed(now), Some(before)) => assert_eq!(now, before, "{ops:?}"),
                (StartupPhase::Committed(now), None) => {
                    assert!(now.summary.external_effects().get() >= seen.startup_permits);
                    seen.committed = Some(now);
                }
                (StartupPhase::Pending | StartupPhase::InProgress(_), Some(_)) => {
                    panic!("a committed startup was reopened: {ops:?}")
                }
                (StartupPhase::Pending | StartupPhase::InProgress(_), None) => {}
            }
            if after == AfterSearch::Reevaluates
                && let StartupPhase::InProgress(summary)
                | StartupPhase::Committed(StartupRecord { summary, .. }) = gate.startup()
            {
                assert!(summary.divergent_reads().is_zero(), "{ops:?}");
            }
        }
    }

    #[test]
    fn every_sequence_of_five_steps_keeps_the_gate_guarantees() {
        let mut ops = Vec::new();
        fn walk(after: AfterSearch, ops: &mut Vec<Op>, depth: usize) {
            drive(after, ops);
            if depth == 0 {
                return;
            }
            for op in OPS {
                ops.push(op);
                walk(after, ops, depth - 1);
                ops.pop();
            }
        }
        for after in [AfterSearch::Nothing, AfterSearch::Reevaluates] {
            walk(after, &mut ops, 5);
        }
    }
}
