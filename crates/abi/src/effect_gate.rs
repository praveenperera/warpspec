//! Single-writer ownership of a check's external effects: TLC's prints, the files its IOUtils,
//! CBOR, CSV and Json operators write, and the processes IOUtils starts
//!
//! TLC performs each of these once. warpspec may evaluate the same spec several times: a
//! speculative generation beside the GPU probe, a cold tier-0 check racing the compiled
//! pipeline, a promotion from tier 0, a fallback to the interpreter, a retry, and the
//! evaluations after the search (an ALIAS or VIEW over a trace, a `POSTCONDITION`). This module
//! keeps what those runs may do apart from what the one authoritative run does:
//!
//! - [`StartupPhase`] holds what startup evaluation (constant definitions, `ASSUME`s, initial
//!   `TLCSet` register writes) emitted and observed, and commits it once. An owner that takes
//!   over after the commit is told so ([`StartupDirective::AlreadyCommitted`]) and can record
//!   no startup effect again
//! - [`LiveExecutionPhase`] holds which engine owns the check, through a [`LiveAuthority`] that
//!   is neither `Clone` nor `Copy` and is consumed by every handoff and by the run's end, so
//!   two owners never coexist
//! - [`SpeculativeLedger`] is all a speculative or cancellable run gets: it applies register
//!   writes privately, counts every external effect it skipped and every read no record
//!   replays, and has no way to emit one. Only [`can_reuse_speculative`] turns a ledger into a
//!   [`SpeculativeReuseProof`], and only when nothing was skipped, so the check never adopts a
//!   run that left out an effect
//! - The evaluations after the search ([`EffectGate::ordered_replay`],
//!   [`EffectGate::run_postcondition`]) run at most once each, in TLC's order, and only after
//!   the authoritative run reached a verdict

use core::fmt;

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

/// An effect another process or person sees, which TLC performs exactly once
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExternalEffect {
    /// A line printed through `Print` or `PrintT`
    Print,
    /// A file written by an IOUtils, CBOR, CSV or Json operator
    FileWrite,
    /// A process started by IOUtils (`IOExec`, `IOEnvExec`)
    ProcessRun,
}

/// A read of something outside the spec and cfg: the environment, the clock, a file or a
/// random draw
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Observation {
    /// A read whose value is kept in a record that later evaluations replay, so they see what
    /// this one saw
    Recorded,
    /// A read no record keeps, which a later evaluation would make again and may see
    /// differently
    Unrecorded,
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

/// What startup evaluation, or a speculative run, wrote, emitted or skipped, and read
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StartupEffectSummary {
    register_writes: EffectCount,
    prints: EffectCount,
    file_writes: EffectCount,
    process_runs: EffectCount,
    recorded_reads: EffectCount,
    unrecorded_reads: EffectCount,
}

impl StartupEffectSummary {
    /// A summary with nothing counted
    pub const EMPTY: Self = Self {
        register_writes: EffectCount::ZERO,
        prints: EffectCount::ZERO,
        file_writes: EffectCount::ZERO,
        process_runs: EffectCount::ZERO,
        recorded_reads: EffectCount::ZERO,
        unrecorded_reads: EffectCount::ZERO,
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

    /// Reads no record keeps
    pub const fn unrecorded_reads(&self) -> EffectCount {
        self.unrecorded_reads
    }

    /// Every external effect: prints, file writes and process runs
    pub const fn external_effects(&self) -> EffectCount {
        self.prints
            .saturating_add(self.file_writes)
            .saturating_add(self.process_runs)
    }

    /// Whether a file was written or a process started, which a later evaluation reading the
    /// world anew would see past
    pub const fn changed_world(&self) -> bool {
        !self.file_writes.is_zero() || !self.process_runs.is_zero()
    }

    /// Whether an evaluation after the search, reading what startup read, could see something
    /// other than startup saw: a read no record keeps, after startup changed the world
    pub const fn replay_diverges(&self) -> bool {
        !self.unrecorded_reads.is_zero() && self.changed_world()
    }

    /// Counts `event` in its field
    pub(crate) fn count(&mut self, event: EffectEvent) {
        let field = match event {
            EffectEvent::RegisterWrite => &mut self.register_writes,
            EffectEvent::External(ExternalEffect::Print) => &mut self.prints,
            EffectEvent::External(ExternalEffect::FileWrite) => &mut self.file_writes,
            EffectEvent::External(ExternalEffect::ProcessRun) => &mut self.process_runs,
            EffectEvent::Observe(Observation::Recorded) => &mut self.recorded_reads,
            EffectEvent::Observe(Observation::Unrecorded) => &mut self.unrecorded_reads,
        };
        *field = field.incremented();
    }
}

/// How startup evaluation ended
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StartupStatus {
    /// Every constant definition and `ASSUME` evaluated, so the search may start
    Evaluated,
    /// TLC's error at startup (a failed `ASSUME`, an evaluation error), which is the check's
    /// verdict, so no search follows
    Failed,
    /// Stopped before naming every effect, so what it emitted or skipped is not fully known
    Unresolved,
}

/// What startup evaluation emitted and observed, and how it ended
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
    /// An earlier owner or an adopted speculative run committed startup: take its values and
    /// reads from its record and perform none of its effects
    AlreadyCommitted(StartupRecord),
}

/// The engine that owns the check's live execution
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LiveOwner {
    /// The tier-0 interpreter checking the spec itself
    Tier0,
    /// The compiled pipeline: the generated model on the CPU or a GPU
    Compiled,
    /// The interpreter checking a spec the compiled pipeline gave up
    InterpFallback,
}

/// A change of authoritative owner, which restarts the search under the new one
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Handoff {
    /// Tier 0 hands the check to the compiled pipeline
    Tier0Promoted,
    /// The compiled pipeline hands the check to the interpreter
    FallbackToInterp,
    /// The same engine starts the check again
    Retry,
}

impl Handoff {
    /// The owner this handoff leaves the check with when `from` owns it, `None` where it does
    /// not apply to `from`
    pub const fn target(self, from: LiveOwner) -> Option<LiveOwner> {
        match (self, from) {
            (Handoff::Tier0Promoted, LiveOwner::Tier0) => Some(LiveOwner::Compiled),
            (Handoff::FallbackToInterp, LiveOwner::Compiled) => Some(LiveOwner::InterpFallback),
            (Handoff::Retry, owner) => Some(owner),
            (Handoff::Tier0Promoted, LiveOwner::Compiled | LiveOwner::InterpFallback)
            | (Handoff::FallbackToInterp, LiveOwner::Tier0 | LiveOwner::InterpFallback) => None,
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
        /// External effects it emitted during the search, after startup
        search_effects: EffectCount,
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

/// The right to emit the check's external effects, held by exactly one run. Neither `Clone`
/// nor `Copy`: a handoff or the run's end consumes it
#[derive(Debug, PartialEq, Eq)]
pub struct LiveAuthority {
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
    /// A cancellable probe, a background compilation or a speculative generation: it writes
    /// registers privately, emits nothing, and accounts for what it skipped in its ledger
    SpeculativePrivate(SpeculativeLedger),
    /// The check's unique owner, which emits its external effects and may reach the verdict
    /// that the finalizers follow
    LiveAuthoritative(LiveGrant),
}

impl EffectPermission {
    /// A speculative run's permission, with an empty ledger
    pub const fn speculative() -> Self {
        EffectPermission::SpeculativePrivate(SpeculativeLedger::new())
    }
}

/// Where a speculative run stands
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LedgerStatus {
    /// Still evaluating, so its ledger may not yet name everything it skips
    Running,
    /// Done, with startup ending as given
    Completed(StartupStatus),
    /// Cancelled, so its outcome is dropped
    Cancelled,
}

/// What a speculative run did in place of effects: the registers it wrote privately, the
/// external effects it skipped and the reads no record replays. It has no way to emit one
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SpeculativeLedger {
    summary: StartupEffectSummary,
    status: LedgerStatus,
}

/// How a speculative run handled one [`EffectEvent`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpeculativeEffect {
    /// The register write applied to the run's own registers only
    PrivateRegisterWrite,
    /// The external effect did not happen, and the ledger counts it as skipped
    Skipped(ExternalEffect),
    /// The read happened, as evaluating needs its value
    Observed(Observation),
}

impl Default for SpeculativeLedger {
    fn default() -> Self {
        Self::new()
    }
}

impl SpeculativeLedger {
    /// A running speculative run's ledger, with nothing counted
    pub const fn new() -> Self {
        Self {
            summary: StartupEffectSummary::EMPTY,
            status: LedgerStatus::Running,
        }
    }

    /// Accounts for `event`, never emitting an external effect. An event after completion
    /// returns the ledger to [`LedgerStatus::Running`], as the run did more than it reported;
    /// a cancelled ledger stays cancelled
    pub fn record(&mut self, event: EffectEvent) -> SpeculativeEffect {
        self.summary.count(event);
        if let LedgerStatus::Completed(_) = self.status {
            self.status = LedgerStatus::Running;
        }
        match event {
            EffectEvent::RegisterWrite => SpeculativeEffect::PrivateRegisterWrite,
            EffectEvent::External(effect) => SpeculativeEffect::Skipped(effect),
            EffectEvent::Observe(observation) => SpeculativeEffect::Observed(observation),
        }
    }

    /// Marks the run done, with startup ending as `status`. A cancelled ledger stays cancelled
    pub fn complete(&mut self, status: StartupStatus) {
        if let LedgerStatus::Running | LedgerStatus::Completed(_) = self.status {
            self.status = LedgerStatus::Completed(status);
        }
    }

    /// Marks the run cancelled, which no later call undoes. It emitted nothing, so dropping
    /// it loses no effect another run must make
    pub fn cancel(&mut self) {
        self.status = LedgerStatus::Cancelled;
    }

    /// Where the run stands
    pub const fn status(&self) -> LedgerStatus {
        self.status
    }

    /// `TLCSet` register writes applied privately
    pub const fn private_register_writes(&self) -> EffectCount {
        self.summary.register_writes
    }

    /// External effects the run skipped
    pub const fn skipped_external_effects(&self) -> EffectCount {
        self.summary.external_effects()
    }

    /// Reads no record replays, which a later evaluation may see differently
    pub const fn observed_nondeterminism(&self) -> EffectCount {
        self.summary.unrecorded_reads
    }

    /// Everything the run counted
    pub const fn summary(&self) -> StartupEffectSummary {
        self.summary
    }
}

/// Why a speculative run's outcome cannot stand for the authoritative run's
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReuseBlockedReason {
    /// The run has not completed, so its ledger may not name everything it skips
    StillRunning,
    /// The run was cancelled
    Cancelled,
    /// Startup stopped before naming every effect
    Unresolved,
    /// The run skipped external effects the authoritative run must make
    SkippedExternalEffect {
        /// How many it skipped
        skipped: EffectCount,
    },
    /// The run read something no record replays, so the evaluations after the search could
    /// see what it did not
    ObservedNondeterminism {
        /// How many such reads it made
        observations: EffectCount,
    },
}

impl fmt::Display for ReuseBlockedReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StillRunning => f.write_str("the speculative run has not completed"),
            Self::Cancelled => f.write_str("the speculative run was cancelled"),
            Self::Unresolved => {
                f.write_str("the speculative run stopped before naming every effect")
            }
            Self::SkippedExternalEffect { skipped } => {
                write!(f, "the speculative run skipped {skipped} external effects")
            }
            Self::ObservedNondeterminism { observations } => write!(
                f,
                "the speculative run made {observations} reads no record replays"
            ),
        }
    }
}

/// Evidence that a completed speculative run skipped no external effect and made no read a
/// record does not replay, so adopting it leaves no effect undone. Only
/// [`can_reuse_speculative`] makes one, and [`EffectGate::adopt_speculative`] consumes it
#[derive(Debug, PartialEq, Eq)]
pub struct SpeculativeReuseProof {
    record: StartupRecord,
}

impl SpeculativeReuseProof {
    /// What the speculative run's startup did, which adoption commits
    pub const fn record(&self) -> StartupRecord {
        self.record
    }
}

/// Whether a speculative run's outcome may stand for the authoritative run's: only once it
/// completed, with startup resolved, no external effect skipped and no read left unrecorded
pub fn can_reuse_speculative(
    ledger: &SpeculativeLedger,
) -> Result<SpeculativeReuseProof, ReuseBlockedReason> {
    let status = match ledger.status {
        LedgerStatus::Running => return Err(ReuseBlockedReason::StillRunning),
        LedgerStatus::Cancelled => return Err(ReuseBlockedReason::Cancelled),
        LedgerStatus::Completed(StartupStatus::Unresolved) => {
            return Err(ReuseBlockedReason::Unresolved);
        }
        LedgerStatus::Completed(status @ (StartupStatus::Evaluated | StartupStatus::Failed)) => {
            status
        }
    };
    let skipped = ledger.skipped_external_effects();
    if !skipped.is_zero() {
        return Err(ReuseBlockedReason::SkippedExternalEffect { skipped });
    }
    let observations = ledger.observed_nondeterminism();
    if !observations.is_zero() {
        return Err(ReuseBlockedReason::ObservedNondeterminism { observations });
    }
    Ok(SpeculativeReuseProof {
        record: StartupRecord {
            status,
            summary: ledger.summary,
        },
    })
}

/// The live owner's permission to emit one external effect, numbered in the order the gate
/// granted it
#[must_use = "the effect was accounted for and must now be emitted"]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct EmitPermit {
    /// The effect to emit
    pub effect: ExternalEffect,
    /// Its position among the effects of its phase (startup or search), from 1
    pub sequence: EffectCount,
}

/// How the authoritative run's startup handled one [`EffectEvent`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LiveStartupEffect {
    /// The register write applied, and becomes the search's initial register value
    RegisterWrite,
    /// The external effect is to be emitted now
    Emit(EmitPermit),
    /// The read happened
    Observed(Observation),
}

/// Startup's commit, which no later owner repeats
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StartupCommitted {
    /// What startup did
    pub record: StartupRecord,
}

/// Permission to replay the trace after the search (an ALIAS or VIEW over it): it reads
/// startup's values and reads from `startup` and performs none of startup's effects
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct OrderedReplay {
    /// What startup did, which the replay reads from
    pub startup: StartupRecord,
}

/// Permission to evaluate the cfg's `POSTCONDITION`s, once, after a verdict TLC follows with
/// its finalizers: it reads startup's values from `startup` and performs none of its effects
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PostconditionRun {
    /// What startup did, which the postcondition reads from
    pub startup: StartupRecord,
}

/// A transition the gate refused, leaving its state as it was
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectGateError {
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
    /// Startup evaluation is under way, and a handoff or adoption now would repeat or lose
    /// the effects it made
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
    /// Startup changed the world and made reads no record keeps, so an evaluation after the
    /// search would read past startup's writes where TLC reads what startup saw
    ReplayWouldDiverge,
}

impl fmt::Display for EffectGateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::LiveAlreadyOwned => f.write_str("an authoritative run already owns the check"),
            Self::RunAlreadyEnded => f.write_str("the authoritative run already ended"),
            Self::NoLiveOwner => f.write_str("no authoritative run owns the check"),
            Self::StaleAuthority => f.write_str("the authority is not the current owner's"),
            Self::StartupAlreadyCommitted => f.write_str("startup's effects were committed"),
            Self::StartupInProgress => f.write_str("startup evaluation is under way"),
            Self::StartupNotCommitted => f.write_str("startup has not been committed"),
            Self::StartupDidNotEvaluate { status } => {
                write!(f, "startup ended as {status:?}")
            }
            Self::InvalidHandoff { from, handoff } => {
                write!(f, "{handoff:?} does not apply to {from:?}")
            }
            Self::SearchEffectsEmitted { emitted } => write!(
                f,
                "the search emitted {emitted} external effects a restart would repeat"
            ),
            Self::EpochExhausted => f.write_str("the gate issued every epoch"),
            Self::NotFinished => f.write_str("no authoritative run reached a verdict"),
            Self::RunStopped => f.write_str("the authoritative run stopped with no verdict"),
            Self::FinalizersSkipped => f.write_str("TLC runs no finalizer after this verdict"),
            Self::ReplayAlreadyRun => f.write_str("the trace replay already ran"),
            Self::ReplayAfterPostcondition => {
                f.write_str("the trace replay comes before the postcondition")
            }
            Self::PostconditionAlreadyRun => f.write_str("the postcondition already ran"),
            Self::ReplayWouldDiverge => {
                f.write_str("startup changed the world and its reads were not recorded")
            }
        }
    }
}

/// The single writer of a check's external effects: what startup did, which engine owns the
/// check, and what runs after the search
#[derive(Debug, Default, PartialEq, Eq)]
pub struct EffectGate {
    startup: StartupPhase,
    live: LiveExecutionPhase,
    last_epoch: u32,
}

impl EffectGate {
    /// A gate with startup pending and no owner
    pub const fn new() -> Self {
        Self {
            startup: StartupPhase::Pending,
            live: LiveExecutionPhase::Unowned,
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

    /// What a new owner does about startup, as it stands
    fn directive(&self) -> Result<StartupDirective, EffectGateError> {
        match self.startup {
            StartupPhase::Pending => Ok(StartupDirective::Perform),
            StartupPhase::InProgress(_) => Err(EffectGateError::StartupInProgress),
            StartupPhase::Committed(record) => Ok(StartupDirective::AlreadyCommitted(record)),
        }
    }

    /// The next epoch, which no earlier authority carries
    fn next_epoch(&self) -> Result<u32, EffectGateError> {
        self.last_epoch
            .checked_add(1)
            .ok_or(EffectGateError::EpochExhausted)
    }

    /// Makes `owner` the running owner under `epoch` and returns its grant
    fn install(&mut self, owner: LiveOwner, epoch: u32, startup: StartupDirective) -> LiveGrant {
        self.last_epoch = epoch;
        self.live = LiveExecutionPhase::Running {
            owner,
            epoch,
            search_effects: EffectCount::ZERO,
        };
        LiveGrant {
            authority: LiveAuthority { owner, epoch },
            startup,
        }
    }

    /// Refuses a new owner unless none ever ran
    fn unowned(&self) -> Result<(), EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned => Ok(()),
            LiveExecutionPhase::Running { .. } => Err(EffectGateError::LiveAlreadyOwned),
            LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Finalized { .. } => Err(EffectGateError::RunAlreadyEnded),
        }
    }

    /// The running owner's search effects, when `authority` is its authority
    fn running(&self, authority: &LiveAuthority) -> Result<EffectCount, EffectGateError> {
        match self.live {
            LiveExecutionPhase::Running {
                owner,
                epoch,
                search_effects,
            } if epoch == authority.epoch && owner == authority.owner => Ok(search_effects),
            LiveExecutionPhase::Running { .. } => Err(EffectGateError::StaleAuthority),
            LiveExecutionPhase::Unowned
            | LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Finalized { .. } => Err(EffectGateError::NoLiveOwner),
        }
    }

    /// Makes `owner` the check's first authoritative owner
    pub fn grant_live(&mut self, owner: LiveOwner) -> Result<LiveGrant, EffectGateError> {
        self.unowned()?;
        let startup = self.directive()?;
        let epoch = self.next_epoch()?;
        Ok(self.install(owner, epoch, startup))
    }

    /// Makes `owner` the check's first authoritative owner with a completed speculative run's
    /// outcome, committing that run's startup: it skipped nothing, so nothing is left to emit
    pub fn adopt_speculative(
        &mut self,
        proof: SpeculativeReuseProof,
        owner: LiveOwner,
    ) -> Result<LiveGrant, EffectGateError> {
        self.unowned()?;
        match self.startup {
            StartupPhase::Pending => {}
            StartupPhase::InProgress(_) => return Err(EffectGateError::StartupInProgress),
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        }
        let epoch = self.next_epoch()?;
        self.startup = StartupPhase::Committed(proof.record);
        Ok(self.install(
            owner,
            epoch,
            StartupDirective::AlreadyCommitted(proof.record),
        ))
    }

    /// Accounts for one event of the authoritative run's startup evaluation, permitting an
    /// external effect to be emitted now. Refused once startup is committed, so no later owner
    /// performs startup's effects again
    pub fn record_startup(
        &mut self,
        authority: &LiveAuthority,
        event: EffectEvent,
    ) -> Result<LiveStartupEffect, EffectGateError> {
        self.running(authority)?;
        let mut summary = match self.startup {
            StartupPhase::Pending => StartupEffectSummary::EMPTY,
            StartupPhase::InProgress(summary) => summary,
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        };
        summary.count(event);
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

    /// Commits the authoritative run's startup as ending with `status`, with what
    /// [`EffectGate::record_startup`] accounted for. It happens once per check
    pub fn commit_startup(
        &mut self,
        authority: &LiveAuthority,
        status: StartupStatus,
    ) -> Result<StartupCommitted, EffectGateError> {
        self.running(authority)?;
        let summary = match self.startup {
            StartupPhase::Pending => StartupEffectSummary::EMPTY,
            StartupPhase::InProgress(summary) => summary,
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        };
        let record = StartupRecord { status, summary };
        self.startup = StartupPhase::Committed(record);
        Ok(StartupCommitted { record })
    }

    /// Permits the authoritative run's search to emit `effect`, once startup evaluated
    pub fn emit(
        &mut self,
        authority: &LiveAuthority,
        effect: ExternalEffect,
    ) -> Result<EmitPermit, EffectGateError> {
        let emitted = self.running(authority)?;
        match self.startup {
            StartupPhase::Pending | StartupPhase::InProgress(_) => {
                return Err(EffectGateError::StartupNotCommitted);
            }
            StartupPhase::Committed(StartupRecord {
                status: StartupStatus::Evaluated,
                ..
            }) => {}
            StartupPhase::Committed(StartupRecord {
                status: status @ (StartupStatus::Failed | StartupStatus::Unresolved),
                ..
            }) => return Err(EffectGateError::StartupDidNotEvaluate { status }),
        }
        let sequence = emitted.incremented();
        if let LiveExecutionPhase::Running { search_effects, .. } = &mut self.live {
            *search_effects = sequence;
        }
        Ok(EmitPermit { effect, sequence })
    }

    /// Hands the check from the current owner to the one `handoff` names, which restarts the
    /// search. Refused while startup evaluation is under way, and once the search emitted an
    /// effect, as the restarted search would emit it again. A startup already committed stays
    /// committed, and the new owner is told to perform none of it. A refusal gives the
    /// authority back, unchanged
    pub fn hand_off(
        &mut self,
        authority: LiveAuthority,
        handoff: Handoff,
    ) -> Result<LiveGrant, (LiveAuthority, EffectGateError)> {
        match self.handoff_target(&authority, handoff) {
            Ok((to, startup, epoch)) => Ok(self.install(to, epoch, startup)),
            Err(e) => Err((authority, e)),
        }
    }

    /// The owner, startup directive and epoch `handoff` leaves the check with
    fn handoff_target(
        &self,
        authority: &LiveAuthority,
        handoff: Handoff,
    ) -> Result<(LiveOwner, StartupDirective, u32), EffectGateError> {
        let emitted = self.running(authority)?;
        let from = authority.owner;
        let to = handoff
            .target(from)
            .ok_or(EffectGateError::InvalidHandoff { from, handoff })?;
        if !emitted.is_zero() {
            return Err(EffectGateError::SearchEffectsEmitted { emitted });
        }
        Ok((to, self.directive()?, self.next_epoch()?))
    }

    /// Ends the authoritative run. A verdict needs startup committed, and a verdict TLC
    /// follows with its finalizers needs startup evaluated. A run that stops mid-startup
    /// commits what startup did as unresolved, so nothing performs it again. A refusal gives
    /// the authority back, unchanged
    pub fn finish(
        &mut self,
        authority: LiveAuthority,
        ending: RunEnding,
    ) -> Result<(), (LiveAuthority, EffectGateError)> {
        match self.ending_phases(&authority, ending) {
            Ok((startup, live)) => {
                self.startup = startup;
                self.live = live;
                Ok(())
            }
            Err(e) => Err((authority, e)),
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

    /// The startup record evaluations after the search read, refusing one that would read
    /// past what startup's writes changed
    fn replayable_startup(&self) -> Result<StartupRecord, EffectGateError> {
        match self.startup {
            StartupPhase::Committed(record) if record.summary.replay_diverges() => {
                Err(EffectGateError::ReplayWouldDiverge)
            }
            StartupPhase::Committed(record) => Ok(record),
            // a verdict needs startup committed, so a finished run never gets here
            StartupPhase::Pending | StartupPhase::InProgress(_) => {
                Err(EffectGateError::StartupNotCommitted)
            }
        }
    }

    /// Permits the trace replay after the search (an ALIAS or VIEW over the trace), once,
    /// after a verdict and before the postcondition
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
                let startup = self.replayable_startup()?;
                self.live = LiveExecutionPhase::Finished {
                    owner,
                    finalizers,
                    replay: ReplayState::Ran,
                };
                Ok(OrderedReplay { startup })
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
                let startup = self.replayable_startup()?;
                self.live = LiveExecutionPhase::Finalized { owner };
                Ok(PostconditionRun { startup })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const PRINT: EffectEvent = EffectEvent::External(ExternalEffect::Print);
    const WRITE: EffectEvent = EffectEvent::External(ExternalEffect::FileWrite);
    const RUN: EffectEvent = EffectEvent::External(ExternalEffect::ProcessRun);

    /// A gate whose owner performed startup with one print and one register write and
    /// committed it as evaluated
    fn committed(owner: LiveOwner) -> (EffectGate, LiveAuthority) {
        let mut gate = EffectGate::new();
        let grant = gate.grant_live(owner).unwrap();
        assert_eq!(grant.startup, StartupDirective::Perform);
        let auth = grant.authority;
        gate.record_startup(&auth, EffectEvent::RegisterWrite)
            .unwrap();
        gate.record_startup(&auth, PRINT).unwrap();
        gate.commit_startup(&auth, StartupStatus::Evaluated)
            .unwrap();
        (gate, auth)
    }

    #[test]
    fn speculative_runs_write_registers_privately_and_skip_every_external_effect() {
        let EffectPermission::SpeculativePrivate(mut ledger) = EffectPermission::speculative()
        else {
            panic!("a speculative permission holds a ledger");
        };
        assert_eq!(
            ledger.record(EffectEvent::RegisterWrite),
            SpeculativeEffect::PrivateRegisterWrite
        );
        assert_eq!(
            ledger.record(EffectEvent::RegisterWrite),
            SpeculativeEffect::PrivateRegisterWrite
        );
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
            ledger.record(EffectEvent::Observe(Observation::Recorded)),
            SpeculativeEffect::Observed(Observation::Recorded)
        );
        assert_eq!(ledger.private_register_writes().get(), 2);
        assert_eq!(ledger.skipped_external_effects().get(), 3);
        assert_eq!(ledger.observed_nondeterminism().get(), 0);
        assert_eq!(ledger.summary().recorded_reads().get(), 1);
        assert_eq!(ledger.status(), LedgerStatus::Running);
    }

    #[test]
    fn any_skipped_external_effect_blocks_reuse() {
        for event in [PRINT, WRITE, RUN] {
            let mut ledger = SpeculativeLedger::new();
            ledger.record(EffectEvent::RegisterWrite);
            ledger.record(event);
            ledger.complete(StartupStatus::Evaluated);
            assert_eq!(
                can_reuse_speculative(&ledger),
                Err(ReuseBlockedReason::SkippedExternalEffect {
                    skipped: EffectCount(1)
                })
            );
        }
    }

    #[test]
    fn a_saturated_skip_count_still_blocks_reuse() {
        let mut ledger = SpeculativeLedger::new();
        ledger.summary.prints = EffectCount(u32::MAX - 1);
        ledger.record(PRINT);
        ledger.record(PRINT);
        ledger.complete(StartupStatus::Evaluated);
        assert!(ledger.skipped_external_effects().is_saturated());
        assert_eq!(
            can_reuse_speculative(&ledger),
            Err(ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount::SATURATED
            })
        );
    }

    #[test]
    fn unrecorded_reads_unfinished_and_cancelled_runs_block_reuse() {
        let mut ledger = SpeculativeLedger::new();
        assert_eq!(
            can_reuse_speculative(&ledger),
            Err(ReuseBlockedReason::StillRunning)
        );

        ledger.record(EffectEvent::Observe(Observation::Unrecorded));
        ledger.complete(StartupStatus::Evaluated);
        assert_eq!(
            can_reuse_speculative(&ledger),
            Err(ReuseBlockedReason::ObservedNondeterminism {
                observations: EffectCount(1)
            })
        );

        let mut unresolved = SpeculativeLedger::new();
        unresolved.complete(StartupStatus::Unresolved);
        assert_eq!(
            can_reuse_speculative(&unresolved),
            Err(ReuseBlockedReason::Unresolved)
        );

        let mut cancelled = SpeculativeLedger::new();
        cancelled.cancel();
        cancelled.complete(StartupStatus::Evaluated);
        assert_eq!(cancelled.status(), LedgerStatus::Cancelled);
        assert_eq!(
            can_reuse_speculative(&cancelled),
            Err(ReuseBlockedReason::Cancelled)
        );
    }

    #[test]
    fn an_event_after_completion_reopens_the_ledger() {
        let mut ledger = SpeculativeLedger::new();
        ledger.complete(StartupStatus::Evaluated);
        assert!(can_reuse_speculative(&ledger).is_ok());
        ledger.record(EffectEvent::RegisterWrite);
        assert_eq!(ledger.status(), LedgerStatus::Running);
        assert_eq!(
            can_reuse_speculative(&ledger),
            Err(ReuseBlockedReason::StillRunning)
        );
    }

    #[test]
    fn a_clean_speculative_run_is_adopted_and_commits_startup_once() {
        let mut ledger = SpeculativeLedger::new();
        ledger.record(EffectEvent::RegisterWrite);
        ledger.record(EffectEvent::Observe(Observation::Recorded));
        ledger.complete(StartupStatus::Evaluated);
        let proof = can_reuse_speculative(&ledger).unwrap();
        let record = proof.record();
        assert_eq!(record.status, StartupStatus::Evaluated);
        assert_eq!(record.summary.register_writes().get(), 1);
        assert_eq!(record.summary.recorded_reads().get(), 1);
        assert!(record.summary.external_effects().is_zero());

        let mut gate = EffectGate::new();
        let grant = gate.adopt_speculative(proof, LiveOwner::Compiled).unwrap();
        assert_eq!(grant.startup, StartupDirective::AlreadyCommitted(record));
        assert_eq!(gate.startup(), StartupPhase::Committed(record));
        let auth = grant.authority;
        assert_eq!(auth.owner(), LiveOwner::Compiled);

        // the adopted owner cannot perform startup again
        assert_eq!(
            gate.record_startup(&auth, PRINT),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(
            gate.commit_startup(&auth, StartupStatus::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );

        // a second proof finds the check owned
        let again = can_reuse_speculative(&ledger).unwrap();
        assert_eq!(
            gate.adopt_speculative(again, LiveOwner::Compiled),
            Err(EffectGateError::LiveAlreadyOwned)
        );
    }

    #[test]
    fn adoption_is_refused_once_a_live_owner_has_started_startup() {
        let mut ledger = SpeculativeLedger::new();
        ledger.complete(StartupStatus::Evaluated);
        let mut gate = EffectGate::new();
        let auth = gate.grant_live(LiveOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, PRINT).unwrap();
        assert_eq!(
            gate.adopt_speculative(can_reuse_speculative(&ledger).unwrap(), LiveOwner::Compiled),
            Err(EffectGateError::LiveAlreadyOwned)
        );
        // the live owner's stop leaves startup committed, so nothing adopts it afterwards
        gate.finish(auth, RunEnding::Unresolved).unwrap();
        assert_eq!(
            gate.adopt_speculative(can_reuse_speculative(&ledger).unwrap(), LiveOwner::Compiled),
            Err(EffectGateError::RunAlreadyEnded)
        );
        assert_eq!(
            gate.grant_live(LiveOwner::Tier0).unwrap_err(),
            EffectGateError::RunAlreadyEnded
        );
    }

    #[test]
    fn live_startup_effects_are_numbered_and_commit_once() {
        let mut gate = EffectGate::new();
        let auth = gate.grant_live(LiveOwner::Tier0).unwrap().authority;
        assert_eq!(
            gate.record_startup(&auth, EffectEvent::RegisterWrite),
            Ok(LiveStartupEffect::RegisterWrite)
        );
        assert_eq!(
            gate.record_startup(&auth, PRINT),
            Ok(LiveStartupEffect::Emit(EmitPermit {
                effect: ExternalEffect::Print,
                sequence: EffectCount(1)
            }))
        );
        assert_eq!(
            gate.record_startup(&auth, WRITE),
            Ok(LiveStartupEffect::Emit(EmitPermit {
                effect: ExternalEffect::FileWrite,
                sequence: EffectCount(2)
            }))
        );
        // the search emits nothing before startup commits
        assert_eq!(
            gate.emit(&auth, ExternalEffect::Print),
            Err(EffectGateError::StartupNotCommitted)
        );
        let committed = gate
            .commit_startup(&auth, StartupStatus::Evaluated)
            .unwrap();
        assert_eq!(committed.record.summary.prints().get(), 1);
        assert_eq!(committed.record.summary.file_writes().get(), 1);
        assert_eq!(committed.record.summary.register_writes().get(), 1);
        assert_eq!(
            gate.commit_startup(&auth, StartupStatus::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(
            gate.record_startup(&auth, PRINT),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(
            gate.emit(&auth, ExternalEffect::Print),
            Ok(EmitPermit {
                effect: ExternalEffect::Print,
                sequence: EffectCount(1)
            })
        );
    }

    #[test]
    fn tier0_promotion_never_replays_committed_startup() {
        let (mut gate, tier0) = committed(LiveOwner::Tier0);
        let StartupPhase::Committed(record) = gate.startup() else {
            panic!("startup is committed");
        };
        let grant = gate.hand_off(tier0, Handoff::Tier0Promoted).unwrap();
        assert_eq!(grant.authority.owner(), LiveOwner::Compiled);
        assert_eq!(grant.startup, StartupDirective::AlreadyCommitted(record));
        assert_eq!(
            gate.record_startup(&grant.authority, PRINT),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(gate.startup(), StartupPhase::Committed(record));
        assert_eq!(record.summary.prints().get(), 1);
    }

    #[test]
    fn fallback_and_retry_never_replay_committed_startup() {
        let (mut gate, compiled) = committed(LiveOwner::Compiled);
        let retried = gate.hand_off(compiled, Handoff::Retry).unwrap();
        assert_eq!(retried.authority.owner(), LiveOwner::Compiled);
        assert!(matches!(
            retried.startup,
            StartupDirective::AlreadyCommitted(_)
        ));
        let fallback = gate
            .hand_off(retried.authority, Handoff::FallbackToInterp)
            .unwrap();
        assert_eq!(fallback.authority.owner(), LiveOwner::InterpFallback);
        assert!(matches!(
            fallback.startup,
            StartupDirective::AlreadyCommitted(_)
        ));
        assert_eq!(
            gate.commit_startup(&fallback.authority, StartupStatus::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
    }

    #[test]
    fn a_handoff_before_startup_lets_the_new_owner_perform_it() {
        let mut gate = EffectGate::new();
        let tier0 = gate.grant_live(LiveOwner::Tier0).unwrap().authority;
        let grant = gate.hand_off(tier0, Handoff::Tier0Promoted).unwrap();
        assert_eq!(grant.startup, StartupDirective::Perform);
        gate.record_startup(&grant.authority, PRINT).unwrap();
        gate.commit_startup(&grant.authority, StartupStatus::Evaluated)
            .unwrap();
    }

    #[test]
    fn handoffs_are_refused_mid_startup_after_search_effects_and_off_their_owner() {
        let mut gate = EffectGate::new();
        let auth = gate.grant_live(LiveOwner::Tier0).unwrap().authority;
        gate.record_startup(&auth, PRINT).unwrap();
        let (auth, e) = gate.hand_off(auth, Handoff::Tier0Promoted).unwrap_err();
        assert_eq!(e, EffectGateError::StartupInProgress);

        gate.commit_startup(&auth, StartupStatus::Evaluated)
            .unwrap();
        let (auth, e) = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap_err();
        assert_eq!(
            e,
            EffectGateError::InvalidHandoff {
                from: LiveOwner::Tier0,
                handoff: Handoff::FallbackToInterp
            }
        );

        let _ = gate.emit(&auth, ExternalEffect::FileWrite).unwrap();
        let (auth, e) = gate.hand_off(auth, Handoff::Retry).unwrap_err();
        assert_eq!(
            e,
            EffectGateError::SearchEffectsEmitted {
                emitted: EffectCount(1)
            }
        );
        // a refused handoff leaves the owner running
        assert!(matches!(
            gate.live(),
            LiveExecutionPhase::Running {
                owner: LiveOwner::Tier0,
                ..
            }
        ));
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();

        assert_eq!(Handoff::Tier0Promoted.target(LiveOwner::Compiled), None);
        assert_eq!(
            Handoff::FallbackToInterp.target(LiveOwner::InterpFallback),
            None
        );
    }

    #[test]
    fn an_authority_from_another_gate_is_refused() {
        let mut gate = EffectGate::new();
        let mine = gate.grant_live(LiveOwner::Compiled).unwrap().authority;
        let mut other = EffectGate::new();
        let theirs = other.grant_live(LiveOwner::Tier0).unwrap().authority;
        assert_eq!(
            gate.record_startup(&theirs, PRINT),
            Err(EffectGateError::StaleAuthority)
        );
        let next = gate.hand_off(mine, Handoff::Retry).unwrap().authority;
        assert_eq!(next.epoch(), 2);
        let (_, e) = gate.finish(theirs, RunEnding::Unresolved).unwrap_err();
        assert_eq!(e, EffectGateError::StaleAuthority);
    }

    #[test]
    fn epoch_exhaustion_is_refused_rather_than_wrapping() {
        let mut gate = EffectGate::new();
        let auth = gate.grant_live(LiveOwner::Compiled).unwrap().authority;
        gate.last_epoch = u32::MAX;
        gate.live = LiveExecutionPhase::Running {
            owner: LiveOwner::Compiled,
            epoch: u32::MAX,
            search_effects: EffectCount::ZERO,
        };
        let auth = LiveAuthority {
            epoch: u32::MAX,
            ..auth
        };
        let (_, e) = gate.hand_off(auth, Handoff::Retry).unwrap_err();
        assert_eq!(e, EffectGateError::EpochExhausted);
    }

    #[test]
    fn replay_and_postcondition_run_once_in_order_after_a_verdict() {
        let (mut gate, auth) = committed(LiveOwner::Compiled);
        assert_eq!(gate.ordered_replay(), Err(EffectGateError::NotFinished));
        assert_eq!(gate.run_postcondition(), Err(EffectGateError::NotFinished));
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();

        let replay = gate.ordered_replay().unwrap();
        assert_eq!(replay.startup.summary.prints().get(), 1);
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayAlreadyRun)
        );

        let post = gate.run_postcondition().unwrap();
        assert_eq!(post.startup, replay.startup);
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
    fn postcondition_without_replay_still_runs_once() {
        let (mut gate, auth) = committed(LiveOwner::InterpFallback);
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        gate.run_postcondition().unwrap();
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayAfterPostcondition)
        );
    }

    #[test]
    fn no_postcondition_during_speculation_or_after_a_stop_or_skipped_finalizers() {
        // only speculative runs: nothing authoritative finished
        let mut gate = EffectGate::new();
        let mut ledger = SpeculativeLedger::new();
        ledger.record(PRINT);
        assert_eq!(gate.run_postcondition(), Err(EffectGateError::NotFinished));
        assert_eq!(gate.ordered_replay(), Err(EffectGateError::NotFinished));

        // a stopped run
        let (mut stopped, auth) = committed(LiveOwner::Compiled);
        stopped.finish(auth, RunEnding::Unresolved).unwrap();
        assert_eq!(
            stopped.run_postcondition(),
            Err(EffectGateError::RunStopped)
        );
        assert_eq!(stopped.ordered_replay(), Err(EffectGateError::RunStopped));

        // an evaluation error, which TLC follows with no finalizer, may still replay its trace
        let (mut errored, auth) = committed(LiveOwner::Compiled);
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
    fn verdicts_need_a_committed_evaluated_startup() {
        let mut gate = EffectGate::new();
        let auth = gate.grant_live(LiveOwner::Compiled).unwrap().authority;
        let (auth, e) = gate
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap_err();
        assert_eq!(e, EffectGateError::StartupNotCommitted);

        gate.record_startup(&auth, PRINT).unwrap();
        let (auth, e) = gate
            .finish(auth, RunEnding::Verdict(Finalizers::Skip))
            .unwrap_err();
        assert_eq!(e, EffectGateError::StartupInProgress);

        // a failed ASSUME is a verdict TLC follows with no finalizer and no search effect
        gate.commit_startup(&auth, StartupStatus::Failed).unwrap();
        assert_eq!(
            gate.emit(&auth, ExternalEffect::Print),
            Err(EffectGateError::StartupDidNotEvaluate {
                status: StartupStatus::Failed
            })
        );
        let (auth, e) = gate
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap_err();
        assert_eq!(
            e,
            EffectGateError::StartupDidNotEvaluate {
                status: StartupStatus::Failed
            }
        );
        gate.finish(auth, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        assert_eq!(
            gate.run_postcondition(),
            Err(EffectGateError::FinalizersSkipped)
        );
    }

    #[test]
    fn a_stop_mid_startup_commits_it_as_unresolved() {
        let mut gate = EffectGate::new();
        let auth = gate.grant_live(LiveOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, WRITE).unwrap();
        gate.finish(auth, RunEnding::Unresolved).unwrap();
        let StartupPhase::Committed(record) = gate.startup() else {
            panic!("a stop mid-startup commits it");
        };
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
    fn replays_that_would_read_past_startup_writes_are_refused() {
        let mut gate = EffectGate::new();
        let auth = gate.grant_live(LiveOwner::Tier0).unwrap().authority;
        gate.record_startup(&auth, EffectEvent::Observe(Observation::Unrecorded))
            .unwrap();
        gate.record_startup(&auth, WRITE).unwrap();
        gate.commit_startup(&auth, StartupStatus::Evaluated)
            .unwrap();
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayWouldDiverge)
        );
        assert_eq!(
            gate.run_postcondition(),
            Err(EffectGateError::ReplayWouldDiverge)
        );
        // the refusals left the verdict standing
        assert!(matches!(
            gate.live(),
            LiveExecutionPhase::Finished {
                replay: ReplayState::NotRun,
                ..
            }
        ));
    }

    #[test]
    fn a_finished_authority_is_consumed_and_the_check_takes_no_new_owner() {
        let (mut gate, auth) = committed(LiveOwner::Compiled);
        let epoch = auth.epoch();
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        assert_eq!(
            gate.grant_live(LiveOwner::InterpFallback).unwrap_err(),
            EffectGateError::RunAlreadyEnded
        );
        // an authority forged with the old epoch finds no running owner
        let forged = LiveAuthority {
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
}
