//! Single-writer ownership of a check's external effects: TLC's prints, the files its IOUtils,
//! CBOR, CSV and Json operators write, and the processes IOUtils starts
//!
//! TLC evaluates its startup (constant definitions and `ASSUME`s) once, so each of startup's
//! effects happens once. warpspec may evaluate the same spec several times: a speculative
//! generation beside the GPU probe, a cold tier-0 check racing the compiled pipeline, the
//! compiled pipeline after tier 0 is promoted, a retry, the interpreter's recheck after the
//! compiled pipeline gives the spec up, and the evaluations after the search (an ALIAS or VIEW
//! over a trace, the cfg's `POSTCONDITION`s). The gate tells apart two kinds of effect:
//!
//! - Output: the lines `Print` and `PrintT` give. Every run keeps its own, and the check
//!   publishes exactly one run's, once, after a verdict ([`EffectGate::publish_output`]). A run
//!   that is handed off, set aside or cancelled has its output dropped, so a print is never
//!   shown twice and never shown for a run whose verdict does not stand
//! - World effects ([`WorldEffect`]): file writes and processes. Only the authoritative run
//!   may cause them, each once. Replay and postcondition writes wait for publication. [`StartupPhase`]
//!   commits startup's once; an owner that takes over after the commit is told so
//!   ([`StartupDirective::AlreadyCommitted`]) and withholds them
//!
//! The rest of the state follows from that:
//!
//! - [`LiveExecutionPhase`] holds which engine owns the check. Its [`LiveAuthority`] names
//!   the gate that issued it, is neither `Clone` nor `Copy`, and is consumed by every handoff
//!   and by the run's end, so two owners never coexist
//! - A [`ProbeLedger`] can only record refusals. A [`SpeculativeLedger`] can also record
//!   private register writes, buffered prints and successful observations. Neither can
//!   cause world effects. Completion consumes either ledger, and only [`can_reuse_speculative`] turns the
//!   completed ledger into a [`SpeculativeReuseProof`], and only when nothing was skipped, so
//!   the check never adopts a run that left out an effect
//! - Every re-evaluation of startup (a handoff's new owner, an adopted recheck, the trace
//!   replay, the postcondition) is refused when it could read differently from startup:
//!   one predicate, [`StartupEffectSummary::divergent_reads`], decides that everywhere
//! - The evaluations after the search run at most once each and in TLC's order: the trace
//!   replay ([`EffectGate::ordered_replay`], which the gate holds until
//!   [`EffectGate::finish_replay`] returns it), then the postcondition
//!   ([`EffectGate::run_postcondition`], held until [`EffectGate::finish_postcondition`]), and
//!   only after the authoritative run reached a verdict. A verdict a later pass does not let
//!   stand is revoked ([`EffectGate::revoke_verdict`]), and its output is never published
//!
//! A ledger records nothing once completed, and a proof cannot be copied:
//!
//! ```compile_fail,E0382
//! use warpspec_abi::effect_gate::*;
//! let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
//! let mut ledger = gate.speculative_ledger(SpeculativeRun::Generation);
//! let done = ledger.complete(StartupOutcome::Evaluated);
//! ledger.record(EffectEvent::External(ExternalEffect::Print));
//! ```
//!
//! ```compile_fail,E0599
//! use warpspec_abi::effect_gate::*;
//! let gate = EffectGate::new(AfterSearch::Nothing).unwrap();
//! let ledger = gate.speculative_ledger(SpeculativeRun::Generation);
//! let proof = can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).unwrap();
//! let copy = proof.clone();
//! ```

use core::fmt;
use core::marker::PhantomData;
use core::num::NonZeroU32;
use core::sync::atomic::{AtomicU32, Ordering};

use crate::effect::DeniedEffect;

impl PrintPermit<'_> {
    /// Transfer one line to the running evaluator's private output
    pub fn buffer<T>(self, output: &mut impl Extend<T>, line: T) {
        output.extend(core::iter::once(line));
    }
}

/// Permission for one file write by the running owner
///
/// ```compile_fail,E0423
/// use warpspec_abi::effect_gate::*;
/// let _ = WorldWritePermit(core::marker::PhantomData);
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: WorldWritePermit<'_>) { let _ = p.clone(); }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: WorldWritePermit<'_>) { let _pair = (p, p); }
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn speculative(l: &mut SpeculativeLedger) { let _ = l.authorize_write(); }
/// ```
///
/// ```compile_fail,E0277
/// use warpspec_abi::effect_gate::*;
/// fn speculative(g: &mut EffectGate, l: &SpeculativeLedger) { let _ = g.authorize_write(l); }
/// ```
#[must_use]
#[derive(Debug)]
pub struct WorldWritePermit<'a>(PhantomData<&'a mut EffectGate>);

/// Permission for one process launch by the running owner
///
/// ```compile_fail,E0423
/// use warpspec_abi::effect_gate::*;
/// let _ = ProcessPermit(core::marker::PhantomData);
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: ProcessPermit<'_>) { let _ = p.clone(); }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: ProcessPermit<'_>) { let _pair = (p, p); }
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn speculative(l: &mut SpeculativeLedger) { let _ = l.authorize_process(); }
/// ```
///
/// ```compile_fail,E0277
/// use warpspec_abi::effect_gate::*;
/// fn speculative(g: &mut EffectGate, l: &SpeculativeLedger) { let _ = g.authorize_process(l); }
/// ```
#[must_use]
#[derive(Debug)]
pub struct ProcessPermit<'a>(PhantomData<&'a mut EffectGate>);

/// Destination for prints that a handoff or a stopped check can still discard
#[derive(Debug)]
pub enum BufferedOutput {}

/// Permission for one print, with its destination fixed by the issuer
///
/// ```compile_fail,E0423
/// use warpspec_abi::effect_gate::*;
/// let _: PrintPermit<'_> = PrintPermit(core::marker::PhantomData);
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: PrintPermit<'_>) { let _ = p.clone(); }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: PrintPermit<'_>) { let _pair = (p, p); }
/// ```
#[must_use]
#[derive(Debug)]
pub struct PrintPermit<'a, Destination = BufferedOutput>(PhantomData<&'a mut Destination>);

/// Permission for one clock read already accounted for by the issuer
///
/// ```compile_fail,E0423
/// use warpspec_abi::effect_gate::*;
/// let _: ClockPermit<'_> = ClockPermit(core::marker::PhantomData);
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: ClockPermit<'_>) { let _ = p.clone(); }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(p: ClockPermit<'_>) { let _pair = (p, p); }
/// ```
#[must_use]
#[derive(Debug)]
pub struct ClockPermit<'a>(PhantomData<&'a mut ()>);

/// The startup action selected by the gate for a live owner
///
/// A grant alone cannot issue a permit. Use [`EffectGate::begin_startup`] to receive
/// the handle, then consume it to enter the search or return the owner for handoff
///
/// ```compile_fail,E0277
/// use warpspec_abi::effect_gate::*;
/// fn skip(gate: &mut EffectGate, grant: LiveGrant) {
///     let _ = gate.authorize_write(&grant.authority);
/// }
/// ```
#[must_use]
#[derive(Debug, PartialEq, Eq)]
pub enum StartupHandle {
    /// Evaluate startup for the first time
    Perform(LiveStartup),
    /// Rebuild private output while withholding committed world effects
    AlreadyCommitted(StartupReplay),
}

/// A live owner evaluating startup before its commit
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn twice(startup: LiveStartup, gate: &mut EffectGate) {
///     let _search = startup.report_startup(gate, &[]).unwrap();
///     let _again = startup.commit_startup(gate);
/// }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn abandoned(startup: LiveStartup, gate: &mut EffectGate) {
///     let _owner = startup.into_authority();
///     startup.register_write(gate).unwrap();
/// }
/// ```
#[must_use]
#[derive(Debug, PartialEq, Eq)]
pub struct LiveStartup(LiveAuthority);

/// A successor rebuilding startup output, with no authority to repeat world effects
///
/// ```compile_fail,E0277
/// use warpspec_abi::effect_gate::*;
/// fn duplicate(gate: &mut EffectGate, replay: StartupReplay) {
///     let _ = gate.authorize_write(&replay);
/// }
/// ```
///
/// ```compile_fail,E0277
/// use warpspec_abi::effect_gate::*;
/// fn repeat(gate: &mut EffectGate, replay: StartupReplay) {
///     let _ = gate.authorize_process(&replay);
/// }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn overlap(gate: &mut EffectGate, mut replay: StartupReplay) {
///     let search = replay.finish_startup_replay(gate).unwrap();
///     let _line = replay.authorize_print();
///     let _write = gate.authorize_write(&search);
/// }
/// ```
#[must_use]
#[derive(Debug, PartialEq, Eq)]
pub struct StartupReplay(LiveAuthority);

/// An owner that has completed startup or its replay
#[must_use]
#[derive(Debug, PartialEq, Eq)]
pub struct SearchAuthority(LiveAuthority);

/// The current phase of a live evaluation, including a failed or interrupted startup
#[derive(Debug)]
pub enum RunHandle {
    /// Performing or replaying startup
    Startup(StartupHandle),
    /// Ready to search
    Search(SearchAuthority),
    /// A startup that cannot enter search
    Stopped(LiveAuthority),
}

impl RunHandle {
    /// Enter the required startup phase of a new grant
    pub fn begin(gate: &mut EffectGate, grant: LiveGrant) -> Result<Self, EffectGateError> {
        gate.begin_startup(grant.authority)
            .map(Self::Startup)
            .map_err(|r| r.error)
    }

    /// Continue the startup and search already evaluated by the adopted run
    pub fn adopted(gate: &mut EffectGate, grant: LiveGrant) -> Result<Self, EffectGateError> {
        match gate.startup() {
            StartupPhase::Committed(record) if record.status == StartupStatus::Failed => {
                gate.running(&grant.authority)?;
                gate.complete_adoption()?;
                Ok(Self::Stopped(grant.authority))
            }
            _ => gate
                .resume_adopted(grant.authority)
                .map(Self::Search)
                .map_err(|r| r.error),
        }
    }

    fn authority(&self) -> &LiveAuthority {
        match self {
            Self::Startup(StartupHandle::Perform(s)) => &s.0,
            Self::Startup(StartupHandle::AlreadyCommitted(s)) => &s.0,
            Self::Search(s) => &s.0,
            Self::Stopped(a) => a,
        }
    }

    /// Check whether another owner may take over
    pub fn can_hand_off(&self, gate: &EffectGate, to: Handoff) -> Result<(), EffectGateError> {
        gate.can_hand_off(self.authority(), to)
    }

    /// Give the next owner its required startup action
    pub fn hand_off(self, gate: &mut EffectGate, to: Handoff) -> Result<LiveGrant, Refused<Self>> {
        match gate.handoff_target(self.authority(), to) {
            Ok((owner, startup, epoch)) => Ok(gate.install(owner, epoch, startup, None)),
            Err(error) => Err(Refused { kept: self, error }),
        }
    }

    /// Replace this run only when the recheck can reproduce its startup
    pub fn adopt_fallback(
        self,
        gate: &mut EffectGate,
        proof: SpeculativeReuseProof,
    ) -> Result<LiveGrant, Refused<Self>> {
        match gate.fallback_target(self.authority(), &proof) {
            Ok((startup, epoch)) => Ok(gate.install(
                LiveOwner::InterpFallback,
                epoch,
                startup,
                Some(proof.searched()),
            )),
            Err(error) => Err(Refused { kept: self, error }),
        }
    }

    /// Complete the interpreter's startup before accepting any search effect
    pub fn evaluated(
        self,
        gate: &mut EffectGate,
        outcome: StartupOutcome,
    ) -> Result<Self, EffectGateError> {
        match self {
            Self::Startup(StartupHandle::Perform(start)) => match outcome {
                StartupOutcome::Evaluated => start
                    .commit_startup(gate)
                    .map(Self::Search)
                    .map_err(|r| r.error),
                StartupOutcome::Failed => {
                    gate.commit_startup(&start.0, outcome)?;
                    Ok(Self::Stopped(start.0))
                }
            },
            Self::Startup(StartupHandle::AlreadyCommitted(replay))
                if outcome == StartupOutcome::Evaluated =>
            {
                replay
                    .finish_startup_replay(gate)
                    .map(Self::Search)
                    .map_err(|r| r.error)
            }
            Self::Search(_) if outcome == StartupOutcome::Evaluated => Ok(self),
            _ => Err(EffectGateError::StartupAlreadyCommitted),
        }
    }

    /// Finish a generator report or its required replay
    pub fn reported(
        self,
        gate: &mut EffectGate,
        events: &[EffectEvent],
        status: StartupStatus,
    ) -> Result<Self, EffectGateError> {
        match self {
            Self::Startup(StartupHandle::Perform(start)) => {
                if status == StartupStatus::Evaluated {
                    start
                        .report_startup(gate, events)
                        .map(Self::Search)
                        .map_err(|r| r.error)
                } else {
                    gate.report_startup(&start.0, events, status)?;
                    Ok(Self::Stopped(start.0))
                }
            }
            Self::Startup(StartupHandle::AlreadyCommitted(_))
                if status == StartupStatus::Evaluated =>
            {
                self.evaluated(gate, StartupOutcome::Evaluated)
            }
            Self::Startup(StartupHandle::AlreadyCommitted(_)) => Ok(self),
            _ => Err(EffectGateError::StartupAlreadyCommitted),
        }
    }

    /// End this run without letting a pending replay produce a verdict
    pub fn end(self, gate: &mut EffectGate, ending: RunEnding) -> Result<(), EffectGateError> {
        let (startup, live) = gate.ending_phases(self.authority(), ending)?;
        gate.startup = startup;
        gate.live = live;
        Ok(())
    }
}

impl LiveStartup {
    /// Account for a read without surrendering the startup handle
    pub fn observe(
        &self,
        gate: &mut EffectGate,
        observation: Observation,
    ) -> Result<(), EffectGateError> {
        gate.record_startup(&self.0, EffectEvent::Observe(observation))?;
        Ok(())
    }

    /// Account for a TLCSet during startup
    pub fn register_write(&self, gate: &mut EffectGate) -> Result<(), EffectGateError> {
        gate.record_startup(&self.0, EffectEvent::RegisterWrite)?;
        Ok(())
    }

    /// Authorize a clock value that the engine saves for subsequent replay
    pub fn authorize_recorded_clock<'a>(
        &'a self,
        gate: &'a mut EffectGate,
    ) -> Result<ClockPermit<'a>, EffectGateError> {
        self.observe(gate, Observation::Recorded)?;
        Ok(ClockPermit(PhantomData))
    }

    /// Report a successfully evaluated startup as a batch and enter search directly
    /// without re-evaluating the reported observations
    pub fn report_startup(
        self,
        gate: &mut EffectGate,
        events: &[EffectEvent],
    ) -> Result<SearchAuthority, Refused<Self>> {
        match gate.report_startup(&self.0, events, StartupStatus::Evaluated) {
            Ok(_) => Ok(SearchAuthority(self.0)),
            Err(error) => Err(Refused { kept: self, error }),
        }
    }

    /// Commit successful startup once and transfer the running owner to the search
    pub fn commit_startup(self, gate: &mut EffectGate) -> Result<SearchAuthority, Refused<Self>> {
        match gate.commit_startup(&self.0, StartupOutcome::Evaluated) {
            Ok(_) => Ok(SearchAuthority(self.0)),
            Err(error) => Err(Refused { kept: self, error }),
        }
    }

    /// Return the owner to report a failed or interrupted startup
    pub fn into_authority(self) -> LiveAuthority {
        self.0
    }
}

impl StartupReplay {
    /// Rebuild the successor's private output without counting another search print
    pub fn authorize_print(&mut self) -> PrintPermit<'_> {
        PrintPermit(PhantomData)
    }

    /// Transfer the owner to the search after replaying committed startup
    pub fn finish_startup_replay(
        self,
        gate: &mut EffectGate,
    ) -> Result<SearchAuthority, Refused<Self>> {
        match gate.search_startup(&self.0) {
            Ok(_) => {
                gate.entry = EpochEntry::Complete;
                Ok(SearchAuthority(self.0))
            }
            Err(error) => Err(Refused { kept: self, error }),
        }
    }

    /// Return the owner to stop or hand off an interrupted replay
    pub fn into_authority(self) -> LiveAuthority {
        self.0
    }
}

impl SearchAuthority {
    /// Reserve one search write for publication under this check's final verdict
    pub fn reserve_write(&self, gate: &mut EffectGate) -> Result<PendingWrite, EffectGateError> {
        let reads = gate.replay_reads(&self.0)?;
        gate.search.reserve(self.0.gate, self.0.epoch, reads)
    }

    /// Return the running owner for handoff or completion
    pub fn into_authority(self) -> LiveAuthority {
        self.0
    }
}

mod sealed {
    use super::{EffectGate, EffectGateError, ExternalEffect};

    pub trait Account {
        fn external(
            &self,
            gate: &mut EffectGate,
            effect: ExternalEffect,
        ) -> Result<(), EffectGateError>;
        fn clock(&self, gate: &mut EffectGate) -> Result<(), EffectGateError>;
    }
}

/// Only fresh startup and a search that completed startup can request live effects
pub trait LiveEffects: sealed::Account {}

impl LiveEffects for LiveStartup {}
impl LiveEffects for SearchAuthority {}

impl sealed::Account for LiveStartup {
    fn external(
        &self,
        gate: &mut EffectGate,
        effect: ExternalEffect,
    ) -> Result<(), EffectGateError> {
        gate.record_startup(&self.0, EffectEvent::External(effect))?;
        Ok(())
    }

    fn clock(&self, gate: &mut EffectGate) -> Result<(), EffectGateError> {
        self.observe(gate, Observation::Nondeterministic)
    }
}

impl sealed::Account for SearchAuthority {
    fn external(
        &self,
        gate: &mut EffectGate,
        effect: ExternalEffect,
    ) -> Result<(), EffectGateError> {
        gate.emit(&self.0, effect)?;
        Ok(())
    }

    fn clock(&self, gate: &mut EffectGate) -> Result<(), EffectGateError> {
        gate.search_startup(&self.0)?;
        gate.search.clock_reads = gate.search.clock_reads.incremented();
        Ok(())
    }
}

impl SpeculativeLedger {
    /// Account for a private read
    pub fn observe(&mut self, observation: Observation) {
        self.record(EffectEvent::Observe(observation));
    }

    /// Account for a private TLCSet
    pub fn register_write(&mut self) {
        self.record(EffectEvent::RegisterWrite);
    }

    /// Authorize a clock value saved in the speculative run's replay record
    pub fn authorize_recorded_clock(&mut self) -> ClockPermit<'_> {
        self.clock(Observation::Recorded)
    }

    /// Record the observation before the caller can read the clock
    pub fn authorize_clock(&mut self) -> ClockPermit<'_> {
        self.clock(Observation::Nondeterministic)
    }

    fn clock(&mut self, observation: Observation) -> ClockPermit<'_> {
        self.observe(observation);
        if let LedgerStage::Search { clock_reads, .. } = &mut self.stage {
            *clock_reads = clock_reads.incremented();
        }
        ClockPermit(PhantomData)
    }
}

impl EffectGate {
    /// Continue an adopted evaluation with its existing startup output and observations
    ///
    /// ```
    /// use warpspec_abi::effect_gate::*;
    /// warpspec_abi::effect_io!();
    /// for after in [AfterSearch::Nothing, AfterSearch::ExplainOnError] {
    ///     let mut gate = EffectGate::new(after).unwrap();
    ///     let mut run = effect_io::Capture::new(gate.speculative_ledger(SpeculativeRun::Tier0));
    ///     let _time = effect_io::now(run.authorize_clock());
    ///     let (grant, _) = run.adopt(&mut gate, StartupOutcome::Evaluated).unwrap();
    ///     let search = gate.resume_adopted(grant.authority).unwrap();
    ///     let _print = gate.authorize_print(&search).unwrap();
    ///     assert_eq!(gate.search().prints().get(), 1);
    /// }
    /// ```
    ///
    /// ```
    /// use warpspec_abi::effect_gate::*;
    /// warpspec_abi::effect_io!();
    /// let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
    /// let mut run = effect_io::Capture::new(gate.speculative_ledger(SpeculativeRun::Generation));
    /// run.print("startup".into());
    /// let (grant, mut lines) = run.adopt(&mut gate, StartupOutcome::Evaluated).unwrap();
    /// let refused = gate.begin_startup(grant.authority).unwrap_err();
    /// assert_eq!(refused.error, EffectGateError::StartupAlreadyCommitted);
    /// let search = gate.resume_adopted(refused.kept).unwrap();
    /// lines.push(gate.authorize_print(&search).unwrap(), "search".into());
    /// assert_eq!(lines.into_lines(), ["startup", "search"]);
    /// ```
    pub fn resume_adopted(
        &mut self,
        authority: LiveAuthority,
    ) -> Result<SearchAuthority, Refused<LiveAuthority>> {
        let checked = self
            .search_startup(&authority)
            .and_then(|_| self.complete_adoption());
        if let Err(error) = checked {
            return Err(Refused {
                kept: authority,
                error,
            });
        }
        Ok(SearchAuthority(authority))
    }

    fn complete_adoption(&mut self) -> Result<(), EffectGateError> {
        match self.entry {
            EpochEntry::Adopted => {
                self.entry = EpochEntry::Complete;
                Ok(())
            }
            EpochEntry::Ready | EpochEntry::Entered => Err(EffectGateError::StartupInProgress),
            EpochEntry::Complete => Err(EffectGateError::StartupAlreadyCommitted),
        }
    }

    /// Move the live owner into the only startup action allowed by this gate
    pub fn begin_startup(
        &mut self,
        authority: LiveAuthority,
    ) -> Result<StartupHandle, Refused<LiveAuthority>> {
        let entry = self.running(&authority).and_then(|()| match self.entry {
            EpochEntry::Ready => self.directive().map(|(_, directive)| directive),
            EpochEntry::Entered => Err(EffectGateError::StartupInProgress),
            EpochEntry::Adopted | EpochEntry::Complete => {
                Err(EffectGateError::StartupAlreadyCommitted)
            }
        });
        let directive = match entry {
            Ok(directive) => directive,
            Err(error) => {
                return Err(Refused {
                    kept: authority,
                    error,
                });
            }
        };
        self.entry = EpochEntry::Entered;
        Ok(match directive {
            StartupDirective::Perform(_) => StartupHandle::Perform(LiveStartup(authority)),
            StartupDirective::AlreadyCommitted(_) => {
                StartupHandle::AlreadyCommitted(StartupReplay(authority))
            }
        })
    }

    /// Account for one file write and borrow the owner until the write
    pub fn authorize_write<'a>(
        &'a mut self,
        authority: &'a impl LiveEffects,
    ) -> Result<WorldWritePermit<'a>, EffectGateError> {
        authority.external(self, ExternalEffect::FILE_WRITE)?;
        Ok(WorldWritePermit(PhantomData))
    }

    /// Account for one process and borrow the owner until launch
    pub fn authorize_process<'a>(
        &'a mut self,
        authority: &'a impl LiveEffects,
    ) -> Result<ProcessPermit<'a>, EffectGateError> {
        authority.external(self, ExternalEffect::PROCESS_RUN)?;
        Ok(ProcessPermit(PhantomData))
    }

    /// Account for one print to the running owner's output
    pub fn authorize_print<'a>(
        &'a mut self,
        authority: &'a impl LiveEffects,
    ) -> Result<PrintPermit<'a>, EffectGateError> {
        authority.external(self, ExternalEffect::Print)?;
        Ok(PrintPermit(PhantomData))
    }

    /// Record a nondeterministic observation before the caller can read the clock
    pub fn authorize_clock<'a>(
        &'a mut self,
        authority: &'a impl LiveEffects,
    ) -> Result<ClockPermit<'a>, EffectGateError> {
        authority.clock(self)?;
        Ok(ClockPermit(PhantomData))
    }
}

/// Define the standard-library boundary in a consumer that links std
///
/// Each operation consumes its token. No file handle or command builder escapes
///
/// Only a published verdict can send lines to stdout. The runner form defines only
/// the framed protocol for the parent process, which captures the runner's output
///
/// ```
/// use warpspec_abi::effect_gate::*;
/// warpspec_abi::effect_io!();
/// let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
/// let mut capture = effect_io::Capture::new(gate.speculative_ledger(SpeculativeRun::Tier0));
/// capture.print("startup".into());
/// capture.begin_search();
/// let _clock = capture.authorize_clock();
/// capture.print("search".into());
/// let (_grant, output) = capture.adopt(&mut gate, StartupOutcome::Evaluated).unwrap();
/// assert_eq!(output.into_lines(), ["startup", "search"]);
/// assert_eq!(gate.search().prints().get(), 1);
/// assert_eq!(gate.search().clock_reads().get(), 1);
/// let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
/// let mut recheck = effect_io::Capture::new(gate.speculative_ledger(SpeculativeRun::Recheck));
/// assert_eq!(recheck.withhold_committed(WorldEffect::FileWrite), SpeculativeEffect::Withheld(WorldEffect::FileWrite));
/// assert!(!recheck.cannot_replay_reads());
/// let mut tier = effect_io::Capture::new(gate.speculative_ledger(SpeculativeRun::Tier0));
/// tier.print("discarded".into());
/// let ledger = tier.into_ledger();
/// assert_eq!(ledger.skipped_external_effects().get(), 1);
/// let grant = gate.promote_tier0(ledger).unwrap();
/// let StartupHandle::Perform(owner) = gate.begin_startup(grant.authority).unwrap() else { unreachable!() };
/// let path = std::env::temp_dir().join(format!("warpspec-output-{}", std::process::id()));
/// effect_io::write(gate.authorize_write(&owner).unwrap(), &path, b"a").unwrap();
/// effect_io::append(gate.authorize_write(&owner).unwrap(), &path, b"b").unwrap();
/// let bytes = std::fs::read(&path).unwrap();
/// std::fs::remove_file(&path).unwrap();
/// assert_eq!(bytes, b"ab");
/// let mut buffer = effect_io::Buffer::default();
/// buffer.push(gate.authorize_print(&owner).unwrap(), "kept".into());
/// assert_eq!(buffer.into_lines(), ["kept"]);
/// let missing = path.join("missing-program");
/// let command = effect_io::Process { program: missing.as_os_str(), args: &[], cwd: None, env: &[] };
/// let result = effect_io::process(gate.authorize_process(&owner).unwrap(), command);
/// assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::NotFound);
/// assert!(effect_io::now(gate.authorize_clock(&owner).unwrap()) > std::time::UNIX_EPOCH);
/// ```
///
/// ```compile_fail,E0599
/// fn lost(ledger: &mut warpspec_abi::SpeculativeLedger) {
///     let _permit = ledger.authorize_print();
/// }
/// ```
///
/// ```compile_fail,E0308
/// use warpspec_abi::effect_gate::*;
/// warpspec_abi::effect_io!();
/// fn leak(gate: &mut EffectGate, owner: &SearchAuthority) {
///     effect_io::print(gate.authorize_print(owner).unwrap(), b"line");
/// }
/// ```
///
/// ```compile_fail,E0308
/// use warpspec_abi::effect_gate::*;
/// warpspec_abi::effect_io!();
/// fn leak(stage: &mut OrderedReplay) {
///     effect_io::print(stage.authorize_print(), b"line");
/// }
/// ```
///
/// ```compile_fail,E0308
/// use warpspec_abi::effect_gate::*;
/// warpspec_abi::effect_io!();
/// fn leak(stage: &mut PostconditionRun) {
///     effect_io::print(stage.authorize_print(), b"line");
/// }
/// ```
#[macro_export]
macro_rules! effect_io {
    (runner) => {
        mod effect_io {
            use ::std::io::{self, Write};

            /// A single framed message to the parent, which decides whether to publish it
            pub(super) struct RunnerPipe(::std::string::String);

            impl RunnerPipe {
                pub(super) fn frame(text: &str) -> Self {
                    let mut message = ::std::string::String::new();
                    for line in text.split('\n') {
                        message.push_str("print: ");
                        message.push_str(line);
                        message.push('\n');
                    }
                    Self(message)
                }

                pub(super) fn as_bytes(&self) -> &[u8] {
                    self.0.as_bytes()
                }

                pub(super) fn send(self) -> io::Result<()> {
                    let mut pipe = io::stdout().lock();
                    pipe.write_all(self.as_bytes())?;
                    pipe.flush()
                }
            }
        }
    };
    () => {
        /// TLA+ operations authorized by the effect gate
        // consumers use different subsets of the sealed operations
        #[allow(dead_code)]
        pub(crate) mod effect_io {
            use ::std::ffi::{OsStr, OsString};
            use ::std::io::{self, Write};
            use ::std::path::Path;
            use ::std::process::{Command, Output, Stdio};
            use $crate::effect_gate::{ClockPermit, PrintPermit, ProcessPermit, WorldWritePermit};
            use $crate::effect_gate::{
                EffectGate, LiveAuthority, LiveGrant, Observation, SpeculativeLedger,
                SpeculativeReuseProof, StartupOutcome, can_reuse_speculative,
            };

            /// Probe write access without creating, truncating or returning a file
            pub fn probe_write(path: &Path) -> io::Result<()> {
                ::std::fs::OpenOptions::new()
                    .write(true)
                    .open(path)
                    .map(drop)
            }

            /// Replace the contents of a file
            pub fn write(permit: WorldWritePermit<'_>, path: &Path, data: &[u8]) -> io::Result<()> {
                write_with_options(permit, path, data, WriteMode::Replace, false)
            }

            /// Append to a file, creating it if needed
            pub fn append(
                permit: WorldWritePermit<'_>,
                path: &Path,
                data: &[u8],
            ) -> io::Result<()> {
                write_with_options(permit, path, data, WriteMode::Append, false)
            }

            /// Create missing directories only as part of an authorized file operation
            pub fn write_with_options(
                _: WorldWritePermit<'_>,
                path: &Path,
                data: &[u8],
                mode: WriteMode,
                create_parents: bool,
            ) -> io::Result<()> {
                if create_parents
                    && let Some(parent) = path.parent()
                    && !parent.as_os_str().is_empty()
                {
                    ::std::fs::create_dir_all(parent)?;
                }
                match mode {
                    WriteMode::Replace => ::std::fs::write(path, data),
                    WriteMode::Append => ::std::fs::OpenOptions::new()
                        .create(true)
                        .append(true)
                        .open(path)?
                        .write_all(data),
                }
            }

            /// A pending file operation whose bytes and path travel with its single-use token
            #[must_use]
            pub struct DeferredWrite {
                ticket: $crate::effect_gate::PendingWrite,
                path: ::std::path::PathBuf,
                bytes: ::std::vec::Vec<u8>,
                mode: WriteMode,
                create_parents: bool,
            }

            impl AsRef<$crate::effect_gate::PendingWrite> for DeferredWrite {
                fn as_ref(&self) -> &$crate::effect_gate::PendingWrite {
                    &self.ticket
                }
            }

            /// How publication updates the file
            #[derive(Debug, Clone, Copy, PartialEq, Eq)]
            pub enum WriteMode {
                /// Replace the file contents
                Replace,
                /// Add bytes to the end of the file
                Append,
            }

            impl DeferredWrite {
                /// Keep this write in memory until the gate publishes its verdict
                pub fn new(
                    ticket: $crate::effect_gate::PendingWrite,
                    path: ::std::path::PathBuf,
                    bytes: ::std::vec::Vec<u8>,
                    mode: WriteMode,
                ) -> Self {
                    Self {
                        ticket,
                        path,
                        bytes,
                        mode,
                        create_parents: false,
                    }
                }

                /// Request parent creation at publication, leaving the filesystem untouched until then
                pub fn create_parents(mut self, enabled: bool) -> Self {
                    self.create_parents = enabled;
                    self
                }

                /// Make this write, once its batch's tickets are verified
                pub fn apply(&self, permit: WorldWritePermit<'_>) -> io::Result<()> {
                    write_with_options(
                        permit,
                        &self.path,
                        &self.bytes,
                        self.mode,
                        self.create_parents,
                    )
                }

                /// Verify every ticket before touching the filesystem and keep the batch on error
                pub fn commit(
                    gate: &mut EffectGate,
                    writes: &[Self],
                ) -> io::Result<$crate::effect_gate::PublishOutput> {
                    gate.verify_writes(writes)
                        .map_err(io::Error::other)?
                        .commit(|permit, write| write.apply(permit))
                }
            }

            /// Launch data for one TLC process with closed input and captured output
            pub struct Process<'a> {
                /// Program name or path
                pub program: &'a OsStr,
                /// Arguments after the program name
                pub args: &'a [OsString],
                /// Working directory, inherited when absent
                pub cwd: Option<&'a Path>,
                /// Environment overrides in order, removing keys with no value
                pub env: &'a [(OsString, Option<OsString>)],
            }

            /// Build and run the command only after receiving its permit
            pub fn process(permit: ProcessPermit<'_>, data: Process<'_>) -> io::Result<Output> {
                process_with(permit, data, Command::output)
            }

            /// Keep process group tracking and Java's shell retry under one authorization
            pub fn process_with(
                _: ProcessPermit<'_>,
                data: Process<'_>,
                run: fn(&mut Command) -> io::Result<Output>,
            ) -> io::Result<Output> {
                let launch = |shell| {
                    let mut command = if shell {
                        let mut sh = Command::new("/bin/sh");
                        sh.arg(data.program);
                        sh
                    } else {
                        Command::new(data.program)
                    };
                    command.args(data.args).stdin(Stdio::null());
                    if let Some(dir) = data.cwd {
                        command.current_dir(dir);
                    }
                    for (key, value) in data.env {
                        match value {
                            Some(value) => command.env(key, value),
                            None => command.env_remove(key),
                        };
                    }
                    run(&mut command)
                };
                const ENOEXEC: i32 = 8;
                match launch(false) {
                    Err(e) if cfg!(unix) && e.raw_os_error() == Some(ENOEXEC) => launch(true),
                    result => result,
                }
            }

            /// Output owned by one revocable run, discarded with that run
            #[derive(Debug, Default)]
            pub struct Buffer(::std::vec::Vec<::std::string::String>);

            impl Buffer {
                /// Append a live print without publishing it
                pub fn push(
                    &mut self,
                    _: PrintPermit<'_, $crate::effect_gate::BufferedOutput>,
                    line: ::std::string::String,
                ) {
                    self.0.push(line);
                }

                /// Transfer the lines to the owner's private result
                #[must_use]
                pub fn into_lines(self) -> ::std::vec::Vec<::std::string::String> {
                    self.0
                }
            }

            /// Why a captured run could not become authoritative
            #[derive(Debug, PartialEq, Eq)]
            pub enum AdoptionError {
                /// The evaluation skipped an effect or could read differently
                Reuse($crate::effect_gate::ReuseBlockedReason),
                /// The gate refused this owner or this transition
                Gate($crate::effect_gate::EffectGateError),
            }

            impl ::std::fmt::Display for AdoptionError {
                fn fmt(&self, f: &mut ::std::fmt::Formatter<'_>) -> ::std::fmt::Result {
                    match self {
                        Self::Reuse(error) => ::std::fmt::Display::fmt(error, f),
                        Self::Gate(error) => ::std::fmt::Display::fmt(error, f),
                    }
                }
            }

            impl ::std::error::Error for AdoptionError {
                fn source(&self) -> Option<&(dyn ::std::error::Error + 'static)> {
                    match self {
                        Self::Reuse(error) => Some(error),
                        Self::Gate(error) => Some(error),
                    }
                }
            }

            /// A speculative run with private storage supplied by the std consumer
            #[derive(Debug)]
            pub struct Capture {
                ledger: SpeculativeLedger,
                lines: ::std::vec::Vec<::std::string::String>,
            }

            impl Capture {
                /// Keep this ledger and its output together until completion
                pub fn new(ledger: SpeculativeLedger) -> Self {
                    Self {
                        ledger,
                        lines: ::std::vec::Vec::new(),
                    }
                }

                /// Record a line in the private output only
                pub fn print(&mut self, line: ::std::string::String) {
                    self.ledger.buffer_print(&mut self.lines, line);
                }

                /// Record a read without extracting the private ledger
                pub fn observe(&mut self, observation: Observation) {
                    self.ledger.observe(observation);
                }

                /// Account for a private TLCSet
                pub fn register_write(&mut self) {
                    self.ledger.register_write();
                }

                /// Authorize a clock read saved in the private replay record
                pub fn authorize_recorded_clock(&mut self) -> ClockPermit<'_> {
                    self.ledger.authorize_recorded_clock()
                }

                /// Account for a speculative clock read before it happens
                pub fn authorize_clock(&mut self) -> ClockPermit<'_> {
                    self.ledger.authorize_clock()
                }

                /// Start counting search effects separately from startup
                pub fn begin_search(&mut self) {
                    self.ledger.begin_search();
                }

                /// Record an observation, a private register write or a skipped effect
                pub fn record(
                    &mut self,
                    event: $crate::effect_gate::EffectEvent,
                ) -> $crate::effect_gate::SpeculativeEffect {
                    self.ledger.record(event)
                }

                /// Account for a world effect already performed by committed startup
                pub fn withhold_committed(
                    &mut self,
                    effect: $crate::effect_gate::WorldEffect,
                ) -> $crate::effect_gate::SpeculativeEffect {
                    self.ledger.withhold_committed(effect)
                }

                /// Whether the reads already prevent reuse
                pub fn cannot_replay_reads(&self) -> bool {
                    self.ledger.cannot_replay_reads()
                }

                /// Discard the private lines for promotion and prevent reuse of a result missing them
                #[must_use]
                pub fn into_ledger(mut self) -> SpeculativeLedger {
                    for _ in self.lines {
                        self.ledger
                            .record($crate::effect_gate::EffectEvent::External(
                                $crate::effect_gate::ExternalEffect::Print,
                            ));
                    }
                    self.ledger
                }

                fn prepare(
                    self,
                    outcome: StartupOutcome,
                ) -> Result<(SpeculativeReuseProof, Buffer), AdoptionError> {
                    let proof = can_reuse_speculative(self.ledger.complete(outcome))
                        .map_err(AdoptionError::Reuse)?;
                    Ok((proof, Buffer(self.lines)))
                }

                /// Transfer private output only with successful adoption
                pub fn adopt(
                    self,
                    gate: &mut EffectGate,
                    outcome: StartupOutcome,
                ) -> Result<(LiveGrant, Buffer), AdoptionError> {
                    let (proof, lines) = self.prepare(outcome)?;
                    let grant = gate
                        .adopt_speculative(proof)
                        .map_err(|r| AdoptionError::Gate(r.error))?;
                    Ok((grant, lines))
                }

                /// Adopt a recheck with its output, retaining the compiled owner on refusal
                pub fn adopt_fallback(
                    self,
                    gate: &mut EffectGate,
                    owner: LiveAuthority,
                    outcome: StartupOutcome,
                ) -> Result<(LiveGrant, Buffer), (LiveAuthority, AdoptionError)> {
                    let (proof, lines) = match self.prepare(outcome) {
                        Ok(done) => done,
                        Err(error) => return Err((owner, error)),
                    };
                    let grant = gate
                        .adopt_fallback(owner, proof)
                        .map_err(|r| (r.kept.0, AdoptionError::Gate(r.error)))?;
                    Ok((grant, lines))
                }
            }

            /// Read the wall clock once
            pub fn now(_: ClockPermit<'_>) -> ::std::time::SystemTime {
                ::std::time::SystemTime::now()
            }

            /// Publish one print after the verdict stands
            pub fn print(
                _: PrintPermit<'_, $crate::effect_gate::PublishOutput>,
                text: &[u8],
            ) -> io::Result<()> {
                let mut out = io::stdout().lock();
                out.write_all(text)?;
                out.flush()
            }
        }
    };
}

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

/// An effect that changes what a later read of the environment or a file sees, and that
/// happens when it is evaluated
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WorldEffect {
    /// A file written by an IOUtils, CBOR, CSV or Json operator
    FileWrite,
    /// A process started by IOUtils (`IOExec`, `IOEnvExec`). What it gives is a read the
    /// caller records as an [`Observation`]
    ProcessRun,
}

/// An effect another process or person sees
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExternalEffect {
    /// A line printed through `Print` or `PrintT`, which goes into the run's output
    Print,
    /// A file write or a process
    World(WorldEffect),
}

impl ExternalEffect {
    /// A file write
    pub const FILE_WRITE: Self = ExternalEffect::World(WorldEffect::FileWrite);

    /// A process
    pub const PROCESS_RUN: Self = ExternalEffect::World(WorldEffect::ProcessRun);
}

/// A read of something outside the spec and cfg
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Observation {
    /// A read whose value the run's IO record keeps, which every later evaluation replays,
    /// so they see what this one saw
    Recorded,
    /// A draw saved in evaluation order for replay after this search
    RecordedDraw,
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
    /// A print or a world effect
    External(ExternalEffect),
    /// A read of something outside the spec and cfg
    Observe(Observation),
}

/// What an evaluation wrote, printed, changed and read, in the counts that decide whether
/// re-evaluating it reads the same. The values themselves live in the run's IO record
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct StartupEffectSummary {
    register_writes: EffectCount,
    prints: EffectCount,
    file_writes: EffectCount,
    process_runs: EffectCount,
    recorded_reads: EffectCount,
    recorded_draws: EffectCount,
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
        recorded_draws: EffectCount::ZERO,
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

    /// Reads the IO record keeps for later evaluations
    pub const fn recorded_reads(&self) -> EffectCount {
        self.recorded_reads
    }

    /// Random draws retained for after-check replay
    pub const fn recorded_draws(&self) -> EffectCount {
        self.recorded_draws
    }
    /// Unrecorded reads of the environment or a file
    pub const fn world_reads(&self) -> EffectCount {
        self.world_reads
    }

    /// Unrecorded reads of the clock and random draws
    pub const fn nondeterministic_reads(&self) -> EffectCount {
        self.nondeterministic_reads
    }

    /// File writes and processes
    pub const fn world_effects(&self) -> EffectCount {
        self.file_writes.saturating_add(self.process_runs)
    }

    /// Reads a re-evaluation could see differently, as no record keeps them: every
    /// unrecorded clock read and random draw, and every unrecorded world read made before a
    /// later file write or process changed what it read. Zero means re-evaluating reads the
    /// same. Every engine and every transition asks this one question
    pub const fn divergent_reads(&self) -> EffectCount {
        self.nondeterministic_reads
            .saturating_add(self.stale_world_reads)
    }

    /// The summary after a world effect: every world read so far came before the change, so
    /// a re-evaluation would read past it
    const fn world_changed(mut self) -> Self {
        self.stale_world_reads = self.world_reads;
        self
    }

    /// The summary with `event` counted
    const fn counted(mut self, event: EffectEvent) -> Self {
        match event {
            EffectEvent::RegisterWrite => self.register_writes = self.register_writes.incremented(),
            EffectEvent::External(ExternalEffect::Print) => self.prints = self.prints.incremented(),
            EffectEvent::External(ExternalEffect::World(effect)) => {
                match effect {
                    WorldEffect::FileWrite => self.file_writes = self.file_writes.incremented(),
                    WorldEffect::ProcessRun => {
                        self.process_runs = self.process_runs.incremented();
                    }
                }
                self = self.world_changed();
            }
            EffectEvent::Observe(Observation::RecordedDraw) => {
                self.recorded_draws = self.recorded_draws.incremented()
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

/// What startup evaluation did, and how it ended
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StartupRecord {
    /// How it ended
    pub status: StartupStatus,
    /// What it printed, caused and read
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
    /// Startup's world effects happened once, as recorded here, and never happen again
    Committed(StartupRecord),
}

/// Whether anything evaluates the spec again after the search: an ALIAS over a trace, a VIEW
/// for `-view`, the `_POSSIBLE` witnesses, the replay that explains an error, or a
/// `POSTCONDITION`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AfterSearch {
    /// Nothing does, so the gate refuses the trace replay and the postcondition
    Nothing,
    /// Only an error can need explanation. Check replay safety if that error occurs
    ExplainOnError,
    /// Something does, so startup may make no read it could see differently
    Reevaluates,
}

/// What a new authoritative owner does about startup
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StartupDirective {
    /// Evaluate startup, causing its world effects. Under [`AfterSearch::Reevaluates`] the
    /// engine refuses the spec at an event the gate would refuse (an unrecorded clock read or
    /// random draw, or a world effect after an unrecorded world read), before it happens, as
    /// tier 0 does by event ([`EffectGate::record_startup`]). An engine that reports its
    /// effects only afterwards ([`EffectGate::report_startup`]) cannot, and the
    /// re-evaluations after it refuse instead
    Perform(AfterSearch),
    /// An earlier owner or an adopted run committed startup: evaluate it into the new run's
    /// own output, withholding every world effect, reading what the IO record keeps, and
    /// record none of it with the gate
    AlreadyCommitted(StartupRecord),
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

/// What a speculative run is, which decides how the check may adopt it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpeculativeRun {
    /// A cold or racing tier-0 check, which the check adopts as tier 0's or promotes past
    Tier0,
    /// The compiled pipeline's generation beside the GPU probe, which the check adopts as the
    /// compiled pipeline's
    Generation,
    /// The interpreter's recheck of a spec the compiled pipeline gave up, which the check
    /// adopts in the compiled pipeline's place
    Recheck,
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
    /// Stopped or unresolved, with no TLC verdict, so nothing after the search runs and no
    /// output is published
    Unresolved,
}

/// How the trace replay after the search ended
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayOutcome {
    /// It kept the verdict and whether its finalizers follow
    Kept,
    /// It raised an error TLC reports in place of the finalizers, such as an ALIAS that fails
    /// to evaluate, so none follow
    CancelsFinalizers,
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
    /// No authoritative owner yet: only speculative runs, which cause nothing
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
    /// The trace replay is running, and nothing else may until it returns
    Replaying {
        /// The engine that reached the verdict
        owner: LiveOwner,
        /// Whether TLC follows the verdict with its finalizers, as the replay found it
        finalizers: Finalizers,
    },
    /// The authoritative run stopped with no verdict, or a pass after the search revoked it
    Stopped {
        /// The engine that stopped
        owner: LiveOwner,
    },
    /// The postcondition is running, and nothing else may until it returns
    Finalizing {
        /// The engine that reached the verdict
        owner: LiveOwner,
    },
    /// The postcondition ran after a verdict
    Finalized {
        /// The engine that reached the verdict
        owner: LiveOwner,
    },
    /// Publication has started and still needs confirmation of all reserved writes
    Publishing {
        /// The engine releasing its writes
        owner: LiveOwner,
    },
    /// The owner's output was published, which ends the check
    Published {
        /// The engine whose output it was
        owner: LiveOwner,
    },
}

/// What the authoritative run's search, and the evaluations after it, did after startup
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct SearchEffects {
    reserved: u32,
    clock_reads: EffectCount,
    prints: EffectCount,
    world_effects: EffectCount,
}

impl SearchEffects {
    fn reserve(
        &mut self,
        gate: GateId,
        epoch: u32,
        reads: EffectCount,
    ) -> Result<PendingWrite, EffectGateError> {
        let sequence = self
            .reserved
            .checked_add(1)
            .ok_or(EffectGateError::WriteSequenceExhausted)?;
        self.before_replay(ExternalEffect::FILE_WRITE, reads)?;
        self.reserved = sequence;
        Ok(PendingWrite {
            gate,
            epoch,
            sequence,
        })
    }

    fn immediate(
        &mut self,
        effect: ExternalEffect,
        reads: EffectCount,
    ) -> Result<Emission, EffectGateError> {
        if self.reserved != 0 && matches!(effect, ExternalEffect::World(_)) {
            return Err(EffectGateError::DeferredWritePending);
        }
        self.before_replay(effect, reads)
    }

    fn account(&mut self, effect: ExternalEffect) -> Emission {
        match effect {
            ExternalEffect::Print => {
                self.prints = self.prints.incremented();
                Emission::Buffered
            }
            ExternalEffect::World(effect) => {
                self.world_effects = self.world_effects.incremented();
                Emission::Emit(WorldEffectRecord {
                    effect,
                    sequence: self.world_effects,
                })
            }
        }
    }

    fn before_replay(
        &mut self,
        effect: ExternalEffect,
        world_reads: EffectCount,
    ) -> Result<Emission, EffectGateError> {
        if matches!(effect, ExternalEffect::World(_)) && !world_reads.is_zero() {
            return Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: world_reads,
            });
        }
        Ok(self.account(effect))
    }

    /// Clock reads after startup, which do not affect startup replay
    pub const fn clock_reads(&self) -> EffectCount {
        self.clock_reads
    }

    /// Lines in the owner's output
    pub const fn prints(&self) -> EffectCount {
        self.prints
    }

    /// File writes and processes
    pub const fn world_effects(&self) -> EffectCount {
        self.world_effects
    }
}

/// Identifies one gate, so an authority, ledger or proof from another is refused
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct GateId(NonZeroU32);

/// Issues one gate's speculative ledgers to a run that cannot borrow the gate, such as a
/// recorded run whose every machine keeps a ledger of its own. It neither causes an effect nor
/// adopts a run: only the gate does that, with a ledger's proof
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LedgerIssuer {
    gate: GateId,
    after: AfterSearch,
}

impl LedgerIssuer {
    /// A ledger for a speculative run of the issuing gate's check
    pub const fn speculative_ledger(self, run: SpeculativeRun) -> SpeculativeLedger {
        SpeculativeLedger {
            gate: self.gate,
            after: self.after,
            run,
            stage: LedgerStage::Startup,
            summary: StartupEffectSummary::EMPTY,
            skipped: EffectCount::ZERO,
            withheld: WithheldEffects {
                file_writes: EffectCount::ZERO,
                process_runs: EffectCount::ZERO,
            },
        }
    }
}

/// The next gate's id; never wraps, so no two gates in a process share one
static NEXT_GATE_ID: AtomicU32 = AtomicU32::new(1);

impl GateId {
    /// A fresh id, `None` once the counter reached `u32::MAX`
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

/// The right to cause the check's world effects and reach its verdict, held by exactly one
/// run. Neither `Clone` nor `Copy`: a handoff or the run's end consumes it. A run that drops
/// it leaves the check running with no owner, so a run that gives up ends it with
/// [`RunEnding::Unresolved`]
#[must_use = "a dropped authority leaves the check running with no owner"]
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
#[must_use = "a dropped authority leaves the check running with no owner"]
#[derive(Debug, PartialEq, Eq)]
pub struct LiveGrant {
    /// The right to cause the check's world effects
    pub authority: LiveAuthority,
    /// What the owner does about startup
    pub startup: StartupDirective,
}

/// How a run may treat external effects, chosen when it starts
#[derive(Debug, PartialEq, Eq)]
pub enum EffectPermission {
    /// An effect-free probe, which may not even keep private prints or write registers
    NoEffects(ProbeLedger),
    /// A private recording by a background compilation, a speculative generation or a fallback
    /// recheck whose verdict may be set aside: it writes registers privately, keeps prints in
    /// its own output, causes no world effect, and accounts for what it skipped in its ledger
    SpeculativePrivate(SpeculativeLedger),
    /// The check's unique owner, which causes its world effects and may reach the verdict
    /// that the finalizers follow
    LiveAuthoritative(LiveGrant),
}

/// A probe can only report denials, not record successful reads or buffer prints. The first
/// denial consumes the candidate ledger even if the evaluator catches the error and continues
///
/// ```compile_fail,E0599
/// use warpspec_abi::ProbeLedger;
/// fn print(probe: &mut ProbeLedger) { probe.buffer_print(&mut Vec::new(), "x"); }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct ProbeLedger(Result<SpeculativeLedger, DeniedEffect>);

impl ProbeLedger {
    /// Mark a skipped operation before returning control to the evaluator
    pub fn deny(&mut self, effect: DeniedEffect) {
        if self.0.is_ok() {
            self.0 = Err(effect);
        }
    }

    /// The reason a stopped probe lost its candidate, if the evaluator denied an operation
    pub fn refusal(&self) -> Option<ReuseBlockedReason> {
        self.0
            .as_ref()
            .err()
            .copied()
            .map(ReuseBlockedReason::Denied)
    }

    /// Submit the candidate to the same reuse check as a private recording
    pub fn complete(self, outcome: StartupOutcome) -> Result<CompletedLedger, ReuseBlockedReason> {
        self.0
            .map_err(ReuseBlockedReason::Denied)?
            .complete(outcome)
    }
}

impl From<ProbeLedger> for EffectPermission {
    fn from(ledger: ProbeLedger) -> Self {
        Self::NoEffects(ledger)
    }
}

impl From<SpeculativeLedger> for EffectPermission {
    fn from(ledger: SpeculativeLedger) -> Self {
        EffectPermission::SpeculativePrivate(ledger)
    }
}

impl From<LiveGrant> for EffectPermission {
    fn from(grant: LiveGrant) -> Self {
        EffectPermission::LiveAuthoritative(grant)
    }
}

/// How a speculative run handled one effect
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpeculativeEffect {
    /// The register write applied to the run's own registers only
    PrivateRegisterWrite,
    /// The effect did not happen, and the ledger counts it as skipped
    Skipped(ExternalEffect),
    /// The world effect did not happen, as the committed startup caused it already
    Withheld(WorldEffect),
    /// The read happened, as evaluating needs its value
    Observed(Observation),
}

/// World effects a recheck withheld because the committed startup caused them
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct WithheldEffects {
    file_writes: EffectCount,
    process_runs: EffectCount,
}

impl WithheldEffects {
    /// Files not written again
    pub const fn file_writes(&self) -> EffectCount {
        self.file_writes
    }

    /// Processes not started again
    pub const fn process_runs(&self) -> EffectCount {
        self.process_runs
    }

    /// Whether these are exactly the world effects `summary` holds
    const fn match_startup(&self, summary: &StartupEffectSummary) -> bool {
        self.file_writes.get() == summary.file_writes.get()
            && self.process_runs.get() == summary.process_runs.get()
            && !self.file_writes.is_saturated()
            && !self.process_runs.is_saturated()
    }
}

/// Which part of the spec a speculative run is evaluating
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LedgerStage {
    /// Constant definitions and `ASSUME`s, which adoption commits
    Startup,
    /// The search after startup, which never re-evaluates startup
    Search {
        clock_reads: EffectCount,
        register_writes: EffectCount,
        prints: EffectCount,
    },
}

/// What a running speculative run did in place of effects. Neither `Clone` nor `Copy`, and
/// with no way to cause an effect; [`SpeculativeLedger::complete`] consumes it, so nothing is
/// recorded after the run says it is done
#[derive(Debug, PartialEq, Eq)]
pub struct SpeculativeLedger {
    gate: GateId,
    after: AfterSearch,
    run: SpeculativeRun,
    stage: LedgerStage,
    summary: StartupEffectSummary,
    skipped: EffectCount,
    withheld: WithheldEffects,
}

impl SpeculativeLedger {
    /// Whether a startup observation already prevents adoption
    pub fn cannot_replay_reads(&self) -> bool {
        !blocking_reads(self.run, self.after, self.summary).is_zero()
    }

    /// Accounts for `event`, never causing an effect: a print or world effect is skipped. A
    /// run that keeps prints in private output uses [`SpeculativeLedger::buffer_print`]
    /// instead, and a recheck that withholds startup's committed world effects uses
    /// [`SpeculativeLedger::withhold_committed`]. A read during the search counts for
    /// nothing, as no evaluation after the search re-evaluates the search
    pub fn record(&mut self, event: EffectEvent) -> SpeculativeEffect {
        match (event, &mut self.stage) {
            (EffectEvent::RegisterWrite, LedgerStage::Startup) => {
                self.summary = self.summary.counted(event);
                SpeculativeEffect::PrivateRegisterWrite
            }
            (
                EffectEvent::RegisterWrite,
                LedgerStage::Search {
                    register_writes, ..
                },
            ) => {
                *register_writes = register_writes.incremented();
                SpeculativeEffect::PrivateRegisterWrite
            }
            (EffectEvent::External(effect), _) => {
                self.skipped = self.skipped.incremented();
                SpeculativeEffect::Skipped(effect)
            }
            (EffectEvent::Observe(observation), LedgerStage::Startup) => {
                self.summary = self.summary.counted(event);
                SpeculativeEffect::Observed(observation)
            }
            (EffectEvent::Observe(observation), LedgerStage::Search { .. }) => {
                SpeculativeEffect::Observed(observation)
            }
        }
    }

    /// Store one structured line in the evaluator's private output and account for it
    pub fn buffer_print<T>(&mut self, output: &mut impl Extend<T>, line: T) {
        let permit = PrintPermit(PhantomData);
        permit.buffer(output, line);
        match &mut self.stage {
            LedgerStage::Startup => {
                self.summary = self
                    .summary
                    .counted(EffectEvent::External(ExternalEffect::Print));
            }
            LedgerStage::Search { prints, .. } => *prints = prints.incremented(),
        }
    }

    /// Accounts for a startup world effect the run withholds because the check's committed
    /// startup caused it ([`StartupDirective::AlreadyCommitted`]). Adoption checks these
    /// against that startup, so withholding one nobody caused blocks it. The committed
    /// startup changed the world here, so the run's unrecorded world reads before this point
    /// saw it changed, where startup saw it unchanged; they block reuse. During the search
    /// nothing committed is withheld, so the effect is skipped
    pub fn withhold_committed(&mut self, effect: WorldEffect) -> SpeculativeEffect {
        if let LedgerStage::Search { .. } = self.stage {
            return self.record(EffectEvent::External(ExternalEffect::World(effect)));
        }
        match effect {
            WorldEffect::FileWrite => {
                self.withheld.file_writes = self.withheld.file_writes.incremented();
            }
            WorldEffect::ProcessRun => {
                self.withheld.process_runs = self.withheld.process_runs.incremented();
            }
        }
        self.summary = self.summary.world_changed();
        SpeculativeEffect::Withheld(effect)
    }

    /// Marks the end of the run's startup: what it records next is its search's, which keeps
    /// its prints apart from startup's and adds no read to startup's. A run that is already
    /// searching stays so
    pub fn begin_search(&mut self) {
        if let LedgerStage::Startup = self.stage {
            self.stage = LedgerStage::Search {
                clock_reads: EffectCount::ZERO,
                register_writes: EffectCount::ZERO,
                prints: EffectCount::ZERO,
            };
        }
    }

    /// What the run is
    pub const fn run(&self) -> SpeculativeRun {
        self.run
    }

    /// Effects the run skipped
    pub const fn skipped_external_effects(&self) -> EffectCount {
        self.skipped
    }

    /// What the run's startup counted: its private register writes, captured prints and
    /// reads
    pub const fn summary(&self) -> StartupEffectSummary {
        self.summary
    }

    /// Ends the run with startup ending as `outcome`. A run that stops before it knows is
    /// dropped instead, as is a cancelled one: it caused nothing, so dropping it, output and
    /// all, loses no effect another run must make
    pub fn complete(self, outcome: StartupOutcome) -> Result<CompletedLedger, ReuseBlockedReason> {
        if outcome == StartupOutcome::Failed && matches!(self.stage, LedgerStage::Search { .. }) {
            return Err(ReuseBlockedReason::FailedAfterSearch);
        }
        let (search_register_writes, search_prints, search_clock_reads) = match self.stage {
            LedgerStage::Startup => (EffectCount::ZERO, EffectCount::ZERO, EffectCount::ZERO),
            LedgerStage::Search {
                register_writes,
                prints,
                clock_reads,
            } => (register_writes, prints, clock_reads),
        };
        Ok(CompletedLedger {
            gate: self.gate,
            after: self.after,
            run: self.run,
            summary: self.summary,
            search_register_writes,
            search_prints,
            search_clock_reads,
            skipped: self.skipped,
            withheld: self.withheld,
            outcome,
        })
    }
}

/// A completed speculative run's ledger, to which nothing more is recorded
#[derive(Debug, PartialEq, Eq)]
pub struct CompletedLedger {
    gate: GateId,
    after: AfterSearch,
    run: SpeculativeRun,
    summary: StartupEffectSummary,
    search_register_writes: EffectCount,
    search_prints: EffectCount,
    search_clock_reads: EffectCount,
    skipped: EffectCount,
    withheld: WithheldEffects,
    outcome: StartupOutcome,
}

impl CompletedLedger {
    /// What the run is
    pub const fn run(&self) -> SpeculativeRun {
        self.run
    }

    /// How the run's startup ended
    pub const fn outcome(&self) -> StartupOutcome {
        self.outcome
    }

    /// `TLCSet` register writes the run applied privately, in startup and the search
    pub const fn private_register_writes(&self) -> EffectCount {
        self.summary
            .register_writes
            .saturating_add(self.search_register_writes)
    }

    /// Clock reads made during the search after startup
    pub const fn search_clock_reads(&self) -> EffectCount {
        self.search_clock_reads
    }

    /// Lines the run's search kept in its output
    pub const fn search_prints(&self) -> EffectCount {
        self.search_prints
    }

    /// Effects the run skipped
    pub const fn skipped_external_effects(&self) -> EffectCount {
        self.skipped
    }

    /// Reads a re-evaluation could see differently ([`StartupEffectSummary::divergent_reads`])
    pub const fn observed_nondeterminism(&self) -> EffectCount {
        self.summary.divergent_reads()
    }

    /// Startup world effects the run withheld as already committed
    pub const fn withheld(&self) -> WithheldEffects {
        self.withheld
    }

    /// What the run's startup counted
    pub const fn summary(&self) -> StartupEffectSummary {
        self.summary
    }
}

/// Why a speculative run's outcome cannot stand for the authoritative run's
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReuseBlockedReason {
    /// A probe refused this operation, even if evaluation went on to return a value
    Denied(DeniedEffect),
    /// A run that entered search cannot report that startup failed
    FailedAfterSearch,
    /// The run skipped effects the authoritative run must make
    SkippedExternalEffect {
        /// How many it skipped
        skipped: EffectCount,
    },
    /// The run made reads a re-evaluation could see differently
    /// ([`StartupEffectSummary::divergent_reads`]): unrecorded clock reads and random draws,
    /// and unrecorded world reads made before a world effect
    ObservedNondeterminism {
        /// How many such reads it made
        observations: EffectCount,
    },
}

impl fmt::Display for ReuseBlockedReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Denied(effect) => write!(f, "the probe denied {effect:?}"),
            Self::FailedAfterSearch => f.write_str("startup cannot fail after search began"),
            Self::SkippedExternalEffect { skipped } => {
                write!(f, "the speculative run skipped {skipped} external effects")
            }
            Self::ObservedNondeterminism { observations } => write!(
                f,
                "the speculative run made {observations} reads a re-evaluation could see \
                 differently"
            ),
        }
    }
}

impl core::error::Error for ReuseBlockedReason {}

/// Evidence that a completed speculative run skipped no effect and made no read a
/// re-evaluation could see differently, so adopting it leaves no effect undone. Only
/// [`can_reuse_speculative`] makes one, and adopting it consumes it
#[derive(Debug, PartialEq, Eq)]
pub struct SpeculativeReuseProof {
    gate: GateId,
    run: SpeculativeRun,
    record: StartupRecord,
    search_prints: EffectCount,
    search_clock_reads: EffectCount,
    withheld: WithheldEffects,
}

impl SpeculativeReuseProof {
    /// What the run is
    pub const fn run(&self) -> SpeculativeRun {
        self.run
    }

    /// What the run's search left in its output, which the adopting owner's search starts
    /// from; it skipped every world effect, so it caused none
    const fn searched(&self) -> SearchEffects {
        SearchEffects {
            reserved: 0,
            clock_reads: self.search_clock_reads,
            prints: self.search_prints,
            world_effects: EffectCount::ZERO,
        }
    }

    /// What the speculative run did, which adoption commits when no startup is committed yet
    pub const fn record(&self) -> StartupRecord {
        self.record
    }
}

fn blocking_reads(
    run: SpeculativeRun,
    after: AfterSearch,
    summary: StartupEffectSummary,
) -> EffectCount {
    match run {
        SpeculativeRun::Tier0 if after != AfterSearch::Reevaluates => EffectCount::ZERO,
        // a new draw cannot stand in for the previous owner's draw
        SpeculativeRun::Recheck => summary
            .divergent_reads()
            .saturating_add(summary.recorded_draws()),
        SpeculativeRun::Generation | SpeculativeRun::Tier0 => summary.divergent_reads(),
    }
}

/// Whether a completed speculative run's outcome may stand for the authoritative run's: only
/// with no effect skipped. A completed tier-0 search can keep its own draws if no
/// replay is required. Any later request to replay still checks the committed reads
pub fn can_reuse_speculative(
    ledger: Result<CompletedLedger, ReuseBlockedReason>,
) -> Result<SpeculativeReuseProof, ReuseBlockedReason> {
    let ledger = ledger?;
    if !ledger.skipped.is_zero() {
        return Err(ReuseBlockedReason::SkippedExternalEffect {
            skipped: ledger.skipped,
        });
    }
    let observations = blocking_reads(ledger.run, ledger.after, ledger.summary);
    if !observations.is_zero() {
        return Err(ReuseBlockedReason::ObservedNondeterminism { observations });
    }
    Ok(SpeculativeReuseProof {
        gate: ledger.gate,
        run: ledger.run,
        record: StartupRecord {
            status: ledger.outcome.into(),
            summary: ledger.summary,
        },
        search_prints: ledger.search_prints,
        search_clock_reads: ledger.search_clock_reads,
        withheld: ledger.withheld,
    })
}

/// Accounting metadata for a world effect, never a capability to perform I/O
#[derive(Debug, PartialEq, Eq)]
pub struct WorldEffectRecord {
    effect: WorldEffect,
    sequence: EffectCount,
}

impl WorldEffectRecord {
    /// The effect recorded
    pub const fn effect(&self) -> WorldEffect {
        self.effect
    }

    /// Its position among the world effects of its stage (startup, or the search and the
    /// evaluations after it), from 1
    pub const fn sequence(&self) -> EffectCount {
        self.sequence
    }
}

/// How the authoritative run handled one print or world effect
#[derive(Debug, PartialEq, Eq)]
pub enum Emission {
    /// The print went into the owner's output, which the check publishes once after a
    /// verdict
    Buffered,
    /// The world effect is to happen now
    Emit(WorldEffectRecord),
}

/// How the authoritative run's startup handled one [`EffectEvent`]
#[derive(Debug, PartialEq, Eq)]
pub enum LiveStartupEffect {
    /// The register write applied, and becomes the search's initial register value
    RegisterWrite,
    /// A print or world effect
    External(Emission),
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

/// The trace replay after the search (an ALIAS or VIEW over every trace the verdict holds,
/// and the `_POSSIBLE` witnesses, in TLC's order): it evaluates startup into the owner's
/// output with every world effect withheld, reading what the IO record keeps. Nothing else
/// runs until [`EffectGate::finish_replay`] takes it back
#[must_use = "the check stays in its replay until the gate takes it back"]
#[derive(Debug, PartialEq, Eq)]
pub struct OrderedReplay {
    gate: GateId,
    epoch: u32,
    startup: StartupRecord,
    effects: SearchEffects,
}

impl OrderedReplay {
    /// What startup did, which the replay reads from
    pub const fn startup(&self) -> StartupRecord {
        self.startup
    }

    fn replay_reads(&self) -> EffectCount {
        self.startup.summary.world_reads
    }
}

/// Permission to evaluate the cfg's `POSTCONDITION`s, once, after a verdict TLC follows with
/// its finalizers: it evaluates startup into the owner's output with every world effect
/// withheld, reading what the IO record keeps, and accounts for its own effects through
/// [`PostconditionRun::emit`]. Nothing else runs until [`EffectGate::finish_postcondition`]
/// takes it back
#[must_use = "the check stays in its postcondition until the gate takes it back"]
#[derive(Debug, PartialEq, Eq)]
pub struct PostconditionRun {
    gate: GateId,
    epoch: u32,
    startup: StartupRecord,
    effects: SearchEffects,
}

impl PostconditionRun {
    /// Account for a completed evaluation only if the whole batch is permitted
    pub fn emit_all(
        &mut self,
        effects: impl IntoIterator<Item = ExternalEffect>,
    ) -> Result<(), EffectGateError> {
        let mut staged = self.effects;
        for effect in effects {
            staged.immediate(effect, self.replay_reads())?;
        }
        self.effects = staged;
        Ok(())
    }

    /// What startup did, which the postcondition reads from
    pub const fn startup(&self) -> StartupRecord {
        self.startup
    }

    fn replay_reads(&self) -> EffectCount {
        // nothing evaluates startup after the postcondition
        EffectCount::ZERO
    }
}

/// One deferred file operation, redeemable in order under the same gate and owner epoch
///
/// ```
/// use warpspec_abi::effect_gate::*;
/// use EffectGateError::DeferredWritePending;
/// let mut gate = EffectGate::new(AfterSearch::Reevaluates).unwrap();
/// let grant = gate.grant_live(FirstOwner::Compiled).unwrap();
/// let StartupHandle::Perform(start) = gate.begin_startup(grant.authority).unwrap() else { unreachable!() };
/// let search = start.commit_startup(&mut gate).unwrap();
/// let first = search.reserve_write(&mut gate).unwrap();
/// assert!(matches!(gate.authorize_write(&search), Err(DeferredWritePending)));
/// assert!(matches!(gate.authorize_process(&search), Err(DeferredWritePending)));
/// gate.finish(search.into_authority(), RunEnding::Verdict(Finalizers::Follow)).unwrap();
/// let mut replay = gate.ordered_replay().unwrap();
/// let second = replay.authorize_write().unwrap();
/// assert!(matches!(replay.authorize_process(), Err(DeferredWritePending)));
/// assert_eq!(replay.emit(ExternalEffect::FILE_WRITE), Err(DeferredWritePending));
/// gate.finish_replay(replay, ReplayOutcome::Kept).unwrap();
/// let mut post = gate.run_postcondition().unwrap();
/// let third = post.authorize_write().unwrap();
/// assert!(matches!(post.authorize_process(), Err(DeferredWritePending)));
/// assert_eq!(post.emit(ExternalEffect::FILE_WRITE), Err(DeferredWritePending));
/// gate.finish_postcondition(post).unwrap();
/// let tickets = [first, second, third];
/// let mut released = 0;
/// let output = gate.verify_writes(&tickets).unwrap().commit(|_permit, _| {
///     released += 1;
///     Ok::<_, ()>(())
/// }).unwrap();
/// assert_eq!(released, 3);
/// assert_eq!(output.owner(), LiveOwner::Compiled);
/// assert_eq!(gate.live(), LiveExecutionPhase::Published { owner: LiveOwner::Compiled });
/// ```
///
/// ```
/// use warpspec_abi::effect_gate::*;
/// warpspec_abi::effect_io!();
/// use effect_io::{DeferredWrite, WriteMode};
/// fn stage() -> (EffectGate, PendingWrite) {
///     let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
///     let grant = gate.grant_live(FirstOwner::Compiled).unwrap();
///     let StartupHandle::Perform(start) = gate.begin_startup(grant.authority).unwrap() else { unreachable!() };
///     let search = start.commit_startup(&mut gate).unwrap();
///     let ticket = search.reserve_write(&mut gate).unwrap();
///     gate.finish(search.into_authority(), RunEnding::Verdict(Finalizers::Skip)).unwrap();
///     (gate, ticket)
/// }
/// let (mut revoked, old) = stage();
/// revoked.revoke_verdict().unwrap();
/// assert_eq!(revoked.publish_output(), Err(EffectGateError::RunStopped));
/// let (mut gate, current) = stage();
/// let (mut other, _) = stage();
/// let dir = std::env::temp_dir().join(format!("warpspec-parents-{}", std::process::id()));
/// let path = dir.join("trace");
/// let write = |ticket| DeferredWrite::new(ticket, path.clone(), b"trace".to_vec(), WriteMode::Replace)
///     .create_parents(true);
/// assert!(DeferredWrite::commit(&mut other, &[write(old)]).is_err());
/// assert!(!dir.exists());
/// let output = DeferredWrite::commit(&mut gate, &[write(current)]).unwrap();
/// assert_eq!(output.owner(), LiveOwner::Compiled);
/// assert_eq!(std::fs::read(&path).unwrap(), b"trace");
/// std::fs::remove_file(path).unwrap();
/// std::fs::remove_dir(dir).unwrap();
/// ```
///
/// ```compile_fail,E0308
/// warpspec_abi::effect_io!();
/// fn early(replay: &mut warpspec_abi::effect_gate::OrderedReplay, path: &std::path::Path) {
///     effect_io::write(replay.authorize_write().unwrap(), path, b"early").unwrap();
/// }
/// ```
///
/// ```compile_fail,E0308
/// warpspec_abi::effect_io!();
/// fn early(post: &mut warpspec_abi::effect_gate::PostconditionRun, path: &std::path::Path) {
///     effect_io::append(post.authorize_write().unwrap(), path, b"early").unwrap();
/// }
/// ```
///
/// ```compile_fail,E0382
/// use warpspec_abi::effect_gate::*;
/// fn twice(pending: PendingWrite) {
///     let _tickets = [pending, pending];
/// }
/// ```
#[must_use = "keep this write with the result until publication"]
#[derive(Debug, PartialEq, Eq)]
pub struct PendingWrite {
    gate: GateId,
    epoch: u32,
    sequence: u32,
}

impl AsRef<PendingWrite> for PendingWrite {
    fn as_ref(&self) -> &PendingWrite {
        self
    }
}

/// The complete ordered batch, borrowed until every write has been applied
#[must_use = "abandoning a verified batch stops the check"]
#[derive(Debug)]
pub struct VerifiedWrites<'a, T> {
    phase: &'a mut LiveExecutionPhase,
    owner: LiveOwner,
    writes: &'a [T],
}

impl<T> VerifiedWrites<'_, T> {
    /// Settle an earlier verdict that precedes every write in this verified batch
    pub fn discard(self) -> PublishOutput {
        *self.phase = LiveExecutionPhase::Published { owner: self.owner };
        PublishOutput { owner: self.owner }
    }

    /// Issue one short-lived permit per write and release prints only after all succeed
    pub fn commit<E>(
        self,
        mut apply: impl FnMut(WorldWritePermit<'_>, &T) -> Result<(), E>,
    ) -> Result<PublishOutput, E> {
        for write in self.writes {
            apply(WorldWritePermit(PhantomData), write)?;
        }
        Ok(self.discard())
    }
}

impl<T> Drop for VerifiedWrites<'_, T> {
    fn drop(&mut self) {
        if matches!(self.phase, LiveExecutionPhase::Publishing { .. }) {
            *self.phase = LiveExecutionPhase::Stopped { owner: self.owner };
        }
    }
}

/// Permission to publish the output of the run whose verdict stands, once, which ends the
/// check. Publication cannot evaluate new processes or clock reads
///
/// ```
/// use warpspec_abi::effect_gate::*;
/// let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
/// let grant = gate.grant_live(FirstOwner::Compiled).unwrap();
/// let StartupHandle::Perform(start) = gate.begin_startup(grant.authority).unwrap() else { unreachable!() };
/// let search = start.commit_startup(&mut gate).unwrap();
/// let first = search.reserve_write(&mut gate).unwrap();
/// let _ = search.reserve_write(&mut gate).unwrap();
/// gate.finish(search.into_authority(), RunEnding::Verdict(Finalizers::Skip)).unwrap();
/// assert_eq!(gate.verify_writes(&[first]).unwrap_err(), EffectGateError::DeferredWritePending);
/// assert_eq!(gate.live(), LiveExecutionPhase::Stopped { owner: LiveOwner::Compiled });
/// ```
///
/// ```no_run
/// use warpspec_abi::effect_gate::*;
/// warpspec_abi::effect_io!();
/// fn publish(output: &mut PublishOutput) -> std::io::Result<()> {
///     effect_io::print(output.authorize_print(), b"line\n")
/// }
/// ```
///
/// ```compile_fail,E0599
/// use warpspec_abi::effect_gate::*;
/// fn early(batch: &mut VerifiedWrites<'_, PendingWrite>) { batch.authorize_print(); }
/// ```
///
/// ```compile_fail,E0599
/// fn run(output: &mut warpspec_abi::effect_gate::PublishOutput) { output.authorize_process(); }
/// ```
///
/// ```compile_fail,E0599
/// fn read(output: &mut warpspec_abi::effect_gate::PublishOutput) { output.authorize_clock(); }
/// ```
#[must_use = "publish the final output of this check"]
#[derive(Debug, PartialEq, Eq)]
pub struct PublishOutput {
    owner: LiveOwner,
}

impl PublishOutput {
    /// Release one line from the final output
    pub fn authorize_print(&mut self) -> PrintPermit<'_, Self> {
        PrintPermit(PhantomData)
    }

    /// The engine whose output to publish
    pub const fn owner(&self) -> LiveOwner {
        self.owner
    }
}

// the stage owns its counters until it is consumed, and the permit borrows that stage
macro_rules! post_search_permits {
    ($owner:ty) => {
        impl $owner {
            /// Account for an immediate effect only if it cannot overtake a deferred write
            /// or change an unrecorded read during a subsequent startup replay
            pub fn emit(&mut self, effect: ExternalEffect) -> Result<Emission, EffectGateError> {
                self.effects.immediate(effect, self.replay_reads())
            }

            /// Reserve one write for publication without touching the file
            pub fn authorize_write(&mut self) -> Result<PendingWrite, EffectGateError> {
                self.effects
                    .reserve(self.gate, self.epoch, self.replay_reads())
            }

            /// Authorize a process belonging to this stage
            pub fn authorize_process(&mut self) -> Result<ProcessPermit<'_>, EffectGateError> {
                self.emit(ExternalEffect::PROCESS_RUN)?;
                Ok(ProcessPermit(PhantomData))
            }

            /// Authorize a line of this stage's output
            pub fn authorize_print(&mut self) -> PrintPermit<'_> {
                self.effects.account(ExternalEffect::Print);
                PrintPermit(PhantomData)
            }

            /// Count a clock read without changing the committed startup record
            pub fn authorize_clock(&mut self) -> ClockPermit<'_> {
                self.effects.clock_reads = self.effects.clock_reads.incremented();
                ClockPermit(PhantomData)
            }
        }
    };
}

post_search_permits!(OrderedReplay);
post_search_permits!(PostconditionRun);

/// Why the gate refused a transition or stopped publication of an invalid batch
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum EffectGateError {
    /// Every gate id a `u32` holds was handed out in this process
    GateIdsExhausted,
    /// The authority, ledger, proof or replay came from another gate
    ForeignGate,
    /// The speculative run is not one this transition adopts
    WrongSpeculativeRun {
        /// What it is
        run: SpeculativeRun,
    },
    /// The adopted run's startup does not match the committed one: it ended otherwise, or
    /// withheld world effects the committed startup did not cause
    AdoptionDiverges,
    /// An authoritative owner already runs the check
    LiveAlreadyOwned,
    /// The authoritative run already ended, so no owner takes over
    RunAlreadyEnded,
    /// No authoritative owner runs the check
    NoLiveOwner,
    /// The authority is not the one the gate issued to the current owner
    StaleAuthority,
    /// An immediate world effect would run before an earlier deferred write
    DeferredWritePending,
    /// The ticket does not identify the next write to publish
    WriteOutOfOrder,
    /// No further write can be numbered without reusing a ticket
    WriteSequenceExhausted,
    /// Startup's world effects were committed already, and never happen twice
    StartupAlreadyCommitted,
    /// Startup caused world effects that are not committed, which a handoff or adoption now
    /// would repeat or lose
    StartupInProgress,
    /// Startup has not been committed, so the search may not cause effects or end with a
    /// verdict
    StartupNotCommitted,
    /// Startup ended as given, which allows no search, handoff, verdict or replay that needs
    /// one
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
    /// The current owner's search caused world effects, which a restarted search would cause
    /// again
    SearchEffectsEmitted {
        /// How many it caused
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
    /// The gate was told nothing evaluates the spec after the search
    NothingReevaluates,
    /// No authoritative run has reached a verdict yet
    NotFinished,
    /// The authoritative run stopped with no verdict, so nothing after the search runs and
    /// no output is published
    RunStopped,
    /// The verdict is one TLC does not follow with its finalizers
    FinalizersSkipped,
    /// The trace replay is running
    ReplayInProgress,
    /// No trace replay is running
    NoReplay,
    /// The trace replay already ran
    ReplayAlreadyRun,
    /// The postcondition ran already, and TLC replays the trace before it
    ReplayAfterPostcondition,
    /// The postcondition already ran
    PostconditionAlreadyRun,
    /// The postcondition is running
    PostconditionInProgress,
    /// No postcondition is running
    NoPostcondition,
    /// The output was published, which ended the check
    OutputPublished,
}

impl fmt::Display for EffectGateError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::GateIdsExhausted => f.write_str("every effect gate id was handed out"),
            Self::ForeignGate => f.write_str("the token belongs to another check"),
            Self::WrongSpeculativeRun { run } => f.write_str(match run {
                SpeculativeRun::Tier0 => "a tier-0 run cannot be adopted that way",
                SpeculativeRun::Generation => "a speculative generation cannot be adopted that way",
                SpeculativeRun::Recheck => "a recheck cannot be adopted that way",
            }),
            Self::AdoptionDiverges => {
                f.write_str("the adopted run's startup does not match the committed one")
            }
            Self::LiveAlreadyOwned => f.write_str("an authoritative run already owns the check"),
            Self::RunAlreadyEnded => f.write_str("the authoritative run already ended"),
            Self::NoLiveOwner => f.write_str("no authoritative run owns the check"),
            Self::StaleAuthority => f.write_str("the authority is not the current owner's"),
            Self::DeferredWritePending => {
                f.write_str("a deferred write must be published before this effect")
            }
            Self::WriteOutOfOrder => {
                f.write_str("deferred writes must be published in reservation order")
            }
            Self::WriteSequenceExhausted => f.write_str("the deferred write sequence is exhausted"),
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
                "the search caused {emitted} world effects a restart would repeat"
            ),
            Self::EpochExhausted => f.write_str("the gate issued every epoch"),
            Self::ReevaluationWouldDiverge { divergent_reads } => write!(
                f,
                "startup made {divergent_reads} reads no record keeps, which a re-evaluation \
                 could see differently"
            ),
            Self::NothingReevaluates => {
                f.write_str("the check declared nothing evaluates the spec after the search")
            }
            Self::NotFinished => f.write_str("no authoritative run reached a verdict"),
            Self::RunStopped => f.write_str("the authoritative run stopped with no verdict"),
            Self::FinalizersSkipped => f.write_str("TLC runs no finalizer after this verdict"),
            Self::ReplayInProgress => f.write_str("the trace replay is running"),
            Self::NoReplay => f.write_str("no trace replay is running"),
            Self::ReplayAlreadyRun => f.write_str("the trace replay already ran"),
            Self::ReplayAfterPostcondition => {
                f.write_str("the trace replay comes before the postcondition")
            }
            Self::PostconditionAlreadyRun => f.write_str("the postcondition already ran"),
            Self::PostconditionInProgress => f.write_str("the postcondition is running"),
            Self::NoPostcondition => f.write_str("no postcondition is running"),
            Self::OutputPublished => f.write_str("the check's output was published"),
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

/// Startup belongs to the check, but each owner can enter its own evaluation or replay only once
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EpochEntry {
    Ready,
    Adopted,
    Entered,
    Complete,
}

/// The single writer of one check's external effects: what startup did, which engine owns
/// the check, and what runs after the search. Neither `Clone` nor `Copy`, as a copy would be
/// a second writer
#[derive(Debug, PartialEq, Eq)]
pub struct EffectGate {
    id: GateId,
    after: AfterSearch,
    startup: StartupPhase,
    live: LiveExecutionPhase,
    search: SearchEffects,
    last_epoch: u32,
    entry: EpochEntry,
}

impl EffectGate {
    /// A gate for one check, with startup pending and no owner. `after` says whether anything
    /// evaluates the spec again after the search
    pub fn new(after: AfterSearch) -> Result<Self, EffectGateError> {
        Ok(Self {
            id: GateId::allocate().ok_or(EffectGateError::GateIdsExhausted)?,
            after,
            startup: StartupPhase::Pending,
            live: LiveExecutionPhase::Unowned,
            search: SearchEffects::default(),
            last_epoch: 0,
            entry: EpochEntry::Ready,
        })
    }

    /// Where startup stands
    pub const fn startup(&self) -> StartupPhase {
        self.startup
    }

    /// Where live execution stands
    pub const fn live(&self) -> LiveExecutionPhase {
        self.live
    }

    /// What the authoritative run's search and its replay did
    pub const fn search(&self) -> SearchEffects {
        self.search
    }

    /// Whether anything evaluates the spec again after the search
    pub const fn after_search(&self) -> AfterSearch {
        self.after
    }

    /// Refuses `gate` unless it is this one
    fn own(&self, gate: GateId) -> Result<(), EffectGateError> {
        if self.id == gate {
            Ok(())
        } else {
            Err(EffectGateError::ForeignGate)
        }
    }

    /// A ledger for a speculative run of this check, which the check may later adopt
    pub const fn speculative_ledger(&self, run: SpeculativeRun) -> SpeculativeLedger {
        self.issuer().speculative_ledger(run)
    }

    /// What issues this check's ledgers to a run that cannot borrow the gate
    pub const fn issuer(&self) -> LedgerIssuer {
        LedgerIssuer {
            gate: self.id,
            after: self.after,
        }
    }

    /// The denial-only event stream for an effect-free run of this check
    pub const fn probe_ledger(&self, run: SpeculativeRun) -> ProbeLedger {
        ProbeLedger(Ok(self.speculative_ledger(run)))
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

    /// What a new owner does about startup, as it stands. A startup that caused no world
    /// effect yet starts over, as the new owner evaluates it anew into its own output. A
    /// startup that failed is the check's verdict, which no new owner replaces
    fn directive(&self) -> Result<(StartupPhase, StartupDirective), EffectGateError> {
        let perform = (StartupPhase::Pending, StartupDirective::Perform(self.after));
        match self.startup {
            StartupPhase::Pending => Ok(perform),
            StartupPhase::InProgress(summary) if summary.world_effects().is_zero() => Ok(perform),
            StartupPhase::InProgress(_) => Err(EffectGateError::StartupInProgress),
            StartupPhase::Committed(
                record @ StartupRecord {
                    status: StartupStatus::Evaluated,
                    ..
                },
            ) => Ok((
                self.startup,
                StartupDirective::AlreadyCommitted(Self::reevaluable(record)?),
            )),
            StartupPhase::Committed(StartupRecord {
                status: status @ (StartupStatus::Failed | StartupStatus::Unresolved),
                ..
            }) => Err(EffectGateError::StartupDidNotEvaluate { status }),
        }
    }

    /// The next epoch, which no earlier authority carries
    fn next_epoch(&self) -> Result<u32, EffectGateError> {
        self.last_epoch
            .checked_add(1)
            .ok_or(EffectGateError::EpochExhausted)
    }

    /// An adopted owner keeps the evaluation's effects and output, while a new owner
    /// must perform or replay startup before entering search
    fn install(
        &mut self,
        owner: LiveOwner,
        epoch: u32,
        (startup, directive): (StartupPhase, StartupDirective),
        adopted: Option<SearchEffects>,
    ) -> LiveGrant {
        self.last_epoch = epoch;
        self.entry = if adopted.is_some() {
            EpochEntry::Adopted
        } else {
            EpochEntry::Ready
        };
        self.startup = startup;
        self.live = LiveExecutionPhase::Running { owner, epoch };
        self.search = adopted.unwrap_or_default();
        LiveGrant {
            authority: LiveAuthority {
                gate: self.id,
                owner,
                epoch,
            },
            startup: directive,
        }
    }

    /// Refuses a new first owner unless none ever ran
    fn unowned(&self) -> Result<(), EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned => Ok(()),
            LiveExecutionPhase::Running { .. } => Err(EffectGateError::LiveAlreadyOwned),
            LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Replaying { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Finalizing { .. }
            | LiveExecutionPhase::Finalized { .. }
            | LiveExecutionPhase::Publishing { .. }
            | LiveExecutionPhase::Published { .. } => Err(EffectGateError::RunAlreadyEnded),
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
            | LiveExecutionPhase::Replaying { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Finalizing { .. }
            | LiveExecutionPhase::Finalized { .. }
            | LiveExecutionPhase::Publishing { .. }
            | LiveExecutionPhase::Published { .. } => Err(EffectGateError::NoLiveOwner),
        }
    }

    /// Makes `owner` the check's first authoritative owner
    pub fn grant_live(&mut self, owner: FirstOwner) -> Result<LiveGrant, EffectGateError> {
        self.unowned()?;
        let startup = self.directive()?;
        let epoch = self.next_epoch()?;
        Ok(self.install(owner.into(), epoch, startup, None))
    }

    /// Promotes tier 0: its speculative cold or racing check gave the spec up and is dropped,
    /// output and all, and the compiled pipeline becomes the first owner. Tier 0 caused
    /// nothing, so the compiled pipeline performs startup itself
    pub fn promote_tier0(
        &mut self,
        tier0: SpeculativeLedger,
    ) -> Result<LiveGrant, Refused<SpeculativeLedger>> {
        let checked = self.own(tier0.gate).and(match tier0.run {
            SpeculativeRun::Tier0 => Ok(()),
            run @ (SpeculativeRun::Generation | SpeculativeRun::Recheck) => {
                Err(EffectGateError::WrongSpeculativeRun { run })
            }
        });
        if let Err(error) = checked {
            return Err(Refused { kept: tier0, error });
        }
        self.grant_live(FirstOwner::Compiled)
            .map_err(|error| Refused { kept: tier0, error })
    }

    /// Makes a completed tier-0 run or speculative generation the check's first
    /// authoritative owner, committing that run's startup: it skipped nothing, so nothing is
    /// left to cause, and its output, its search's prints included, is the owner's
    /// Use [`Self::resume_adopted`] after successful evaluation to continue the search
    pub fn adopt_speculative(
        &mut self,
        proof: SpeculativeReuseProof,
    ) -> Result<LiveGrant, Refused<SpeculativeReuseProof>> {
        match self.adoption(&proof) {
            Ok((owner, epoch)) => {
                let committed = StartupPhase::Committed(proof.record);
                let directive = StartupDirective::AlreadyCommitted(proof.record);
                Ok(self.install(owner, epoch, (committed, directive), Some(proof.searched())))
            }
            Err(error) => Err(Refused { kept: proof, error }),
        }
    }

    /// The owner and epoch adopting `proof` as the first owner gives
    fn adoption(&self, proof: &SpeculativeReuseProof) -> Result<(LiveOwner, u32), EffectGateError> {
        self.own(proof.gate)?;
        let owner = match proof.run {
            SpeculativeRun::Tier0 => LiveOwner::Tier0,
            SpeculativeRun::Generation => LiveOwner::Compiled,
            run @ SpeculativeRun::Recheck => {
                return Err(EffectGateError::WrongSpeculativeRun { run });
            }
        };
        self.unowned()?;
        match self.startup {
            StartupPhase::Pending | StartupPhase::InProgress(_) => {}
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        }
        // nothing is committed, so a withheld world effect is one nobody caused
        if !proof.withheld.match_startup(&StartupEffectSummary::EMPTY) {
            return Err(EffectGateError::AdoptionDiverges);
        }
        Ok((owner, self.next_epoch()?))
    }

    /// Accounts for one event of the authoritative run's startup evaluation: a print goes
    /// into its output, and a world effect may happen now. Refused once startup is
    /// committed, so no later owner causes startup's effects again, and, where something
    /// evaluates the spec after the search, refused for an event that would leave startup
    /// with a read a re-evaluation could see differently: the engine then refuses the spec,
    /// before the effect happens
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
        self.entry = EpochEntry::Entered;
        self.startup = StartupPhase::InProgress(summary);
        Ok(match event {
            EffectEvent::RegisterWrite => LiveStartupEffect::RegisterWrite,
            EffectEvent::External(ExternalEffect::Print) => {
                LiveStartupEffect::External(Emission::Buffered)
            }
            EffectEvent::External(ExternalEffect::World(effect)) => {
                LiveStartupEffect::External(Emission::Emit(WorldEffectRecord {
                    effect,
                    sequence: summary.world_effects(),
                }))
            }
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
        self.entry = EpochEntry::Complete;
        self.startup = StartupPhase::Committed(record);
        Ok(StartupCommitted { record })
    }

    /// Accounts for the startup of an engine that reports its effects only once it stopped,
    /// as the generator does: `events`, in its order, already happened, so the gate records
    /// them all rather than refusing one. A startup that evaluated or failed is committed. One
    /// the engine stopped during ([`StartupStatus::Unresolved`]) stays in progress: a handoff
    /// is then refused if it caused a world effect, and the run's end commits it. A startup
    /// that diverges is caught where something re-evaluates it. Returns where startup stands
    pub fn report_startup(
        &mut self,
        authority: &LiveAuthority,
        events: &[EffectEvent],
        status: StartupStatus,
    ) -> Result<StartupPhase, EffectGateError> {
        self.running(authority)?;
        let mut summary = match self.startup {
            StartupPhase::Pending => StartupEffectSummary::EMPTY,
            StartupPhase::InProgress(_) => return Err(EffectGateError::StartupInProgress),
            StartupPhase::Committed(_) => return Err(EffectGateError::StartupAlreadyCommitted),
        };
        for &event in events {
            summary = summary.counted(event);
        }
        self.startup = match status {
            StartupStatus::Evaluated | StartupStatus::Failed => {
                StartupPhase::Committed(StartupRecord { status, summary })
            }
            StartupStatus::Unresolved => StartupPhase::InProgress(summary),
        };
        self.entry = match status {
            StartupStatus::Evaluated | StartupStatus::Failed => EpochEntry::Complete,
            StartupStatus::Unresolved => EpochEntry::Entered,
        };
        Ok(self.startup)
    }

    fn search_startup(&self, authority: &LiveAuthority) -> Result<StartupRecord, EffectGateError> {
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
        Ok(record)
    }

    fn replay_reads(&self, authority: &LiveAuthority) -> Result<EffectCount, EffectGateError> {
        let record = self.search_startup(authority)?;
        Ok(match self.after {
            AfterSearch::Reevaluates => record.summary.world_reads,
            AfterSearch::Nothing | AfterSearch::ExplainOnError => EffectCount::ZERO,
        })
    }

    fn startup_in_progress(&self) -> bool {
        match self.entry {
            EpochEntry::Ready => matches!(self.startup, StartupPhase::Committed(_)),
            EpochEntry::Entered => true,
            EpochEntry::Adopted | EpochEntry::Complete => false,
        }
    }

    /// Account for a search effect without overtaking pending writes or changing a replay read
    pub fn emit(
        &mut self,
        authority: &LiveAuthority,
        effect: ExternalEffect,
    ) -> Result<Emission, EffectGateError> {
        if self.startup_in_progress() {
            self.running(authority)?;
            return Err(EffectGateError::StartupInProgress);
        }
        let reads = self.replay_reads(authority)?;
        let emission = self.search.immediate(effect, reads)?;
        self.entry = EpochEntry::Complete;
        Ok(emission)
    }

    /// Refuses a restart of the search under a successor of `authority`'s owner. Prints are
    /// output the successor replaces; world effects would happen again
    fn restartable(&self, authority: &LiveAuthority) -> Result<(), EffectGateError> {
        self.running(authority)?;
        let emitted = self.search.world_effects;
        if !emitted.is_zero() {
            return Err(EffectGateError::SearchEffectsEmitted { emitted });
        }
        Ok(())
    }

    /// Hands the check from the current owner to the one `handoff` names, which restarts the
    /// search, re-evaluates startup and replaces the output. Refused once startup caused
    /// world effects it has not committed, once startup failed (the check's verdict), once
    /// the search caused a world effect (the restarted search would cause it again), and
    /// when re-evaluating startup could read differently. A committed startup stays
    /// committed, and the new owner is told to cause none of it
    pub fn hand_off(
        &mut self,
        authority: LiveAuthority,
        handoff: Handoff,
    ) -> Result<LiveGrant, Refused<LiveAuthority>> {
        match self.handoff_target(&authority, handoff) {
            Ok((to, startup, epoch)) => Ok(self.install(to, epoch, startup, None)),
            Err(error) => Err(Refused {
                kept: authority,
                error,
            }),
        }
    }

    /// Checks a proposed handoff without replacing the current run or its output
    pub fn can_hand_off(
        &self,
        authority: &LiveAuthority,
        handoff: Handoff,
    ) -> Result<(), EffectGateError> {
        self.handoff_target(authority, handoff).map(|_| ())
    }

    /// Where `handoff` leaves the check
    fn handoff_target(
        &self,
        authority: &LiveAuthority,
        handoff: Handoff,
    ) -> Result<(LiveOwner, (StartupPhase, StartupDirective), u32), EffectGateError> {
        self.restartable(authority)?;
        let from = authority.owner;
        let to = handoff
            .target(from)
            .ok_or(EffectGateError::InvalidHandoff { from, handoff })?;
        Ok((to, self.directive()?, self.next_epoch()?))
    }

    /// Hands the check from the compiled pipeline to the interpreter whose recheck ran beside
    /// it ([`SpeculativeRun::Recheck`]), whose output replaces the compiled pipeline's: the
    /// caller adopts it where the recheck agrees with the compiled pipeline, or where its
    /// verdict replaces the compiled pipeline's whatever it is. A recheck the caller sets
    /// aside is dropped, and the compiled pipeline keeps the check. Refused as
    /// [`EffectGate::hand_off`] is, and where the recheck's startup ended otherwise than the
    /// committed one or withheld world effects it did not cause. A startup still pending is
    /// committed from the recheck's. Continue an evaluated recheck with [`Self::resume_adopted`]
    pub fn adopt_fallback(
        &mut self,
        compiled: LiveAuthority,
        recheck: SpeculativeReuseProof,
    ) -> Result<LiveGrant, Refused<(LiveAuthority, SpeculativeReuseProof)>> {
        match self.fallback_target(&compiled, &recheck) {
            Ok((startup, epoch)) => Ok(self.install(
                LiveOwner::InterpFallback,
                epoch,
                startup,
                Some(recheck.searched()),
            )),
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
    ) -> Result<((StartupPhase, StartupDirective), u32), EffectGateError> {
        self.restartable(compiled)?;
        self.own(recheck.gate)?;
        match recheck.run {
            SpeculativeRun::Recheck => {}
            run @ (SpeculativeRun::Tier0 | SpeculativeRun::Generation) => {
                return Err(EffectGateError::WrongSpeculativeRun { run });
            }
        }
        let handoff = Handoff::FallbackToInterp;
        handoff
            .target(compiled.owner)
            .ok_or(EffectGateError::InvalidHandoff {
                from: compiled.owner,
                handoff,
            })?;
        let committed = match self.directive()? {
            (_, StartupDirective::Perform(_)) => {
                if !recheck.withheld.match_startup(&StartupEffectSummary::EMPTY) {
                    return Err(EffectGateError::AdoptionDiverges);
                }
                StartupRecord {
                    status: recheck.record.status,
                    summary: recheck.record.summary,
                }
            }
            (_, StartupDirective::AlreadyCommitted(record)) => {
                if recheck.record.status != record.status
                    || !recheck.withheld.match_startup(&record.summary)
                {
                    return Err(EffectGateError::AdoptionDiverges);
                }
                record
            }
        };
        Ok((
            (
                StartupPhase::Committed(committed),
                StartupDirective::AlreadyCommitted(committed),
            ),
            self.next_epoch()?,
        ))
    }

    /// Ends the authoritative run. A verdict needs startup committed, and a verdict TLC
    /// follows with its finalizers needs startup evaluated. A run that stops mid-startup
    /// commits what startup did as unresolved, so nothing causes it again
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
                if self.startup_in_progress() {
                    return Err(EffectGateError::StartupInProgress);
                }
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

    /// The evaluated startup an evaluation after the search reads, refusing one it could
    /// read differently, including world reads the search's world effects changed
    fn post_search_startup(&self) -> Result<StartupRecord, EffectGateError> {
        if self.after == AfterSearch::Nothing {
            return Err(EffectGateError::NothingReevaluates);
        }
        let record = match self.startup {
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
            // a verdict needs startup committed
            StartupPhase::Pending | StartupPhase::InProgress(_) => {
                return Err(EffectGateError::StartupNotCommitted);
            }
        };
        let record = Self::reevaluable(record)?;
        let world_reads = record.summary.world_reads;
        if !self.search.world_effects.is_zero() && !world_reads.is_zero() {
            return Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: world_reads,
            });
        }
        Ok(record)
    }

    /// Starts the trace replay after the search, once, after a verdict and before the
    /// postcondition; the gate holds the check in it until [`EffectGate::finish_replay`]
    pub fn ordered_replay(&mut self) -> Result<OrderedReplay, EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned | LiveExecutionPhase::Running { .. } => {
                Err(EffectGateError::NotFinished)
            }
            LiveExecutionPhase::Stopped { .. } => Err(EffectGateError::RunStopped),
            LiveExecutionPhase::Replaying { .. } => Err(EffectGateError::ReplayInProgress),
            LiveExecutionPhase::Finalizing { .. } | LiveExecutionPhase::Finalized { .. } => {
                Err(EffectGateError::ReplayAfterPostcondition)
            }
            LiveExecutionPhase::Publishing { .. } | LiveExecutionPhase::Published { .. } => {
                Err(EffectGateError::OutputPublished)
            }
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
                self.live = LiveExecutionPhase::Replaying { owner, finalizers };
                Ok(OrderedReplay {
                    gate: self.id,
                    epoch: self.last_epoch,
                    startup,
                    effects: self.search,
                })
            }
        }
    }

    /// Ends the trace replay, adding its effects to the search's so the postcondition sees
    /// what it changed, and cancelling the finalizers where the replay raised an error in
    /// their place
    pub fn finish_replay(
        &mut self,
        replay: OrderedReplay,
        outcome: ReplayOutcome,
    ) -> Result<(), Refused<OrderedReplay>> {
        let replaying = self.own(replay.gate).and(match self.live {
            LiveExecutionPhase::Replaying { owner, finalizers } => Ok((owner, finalizers)),
            LiveExecutionPhase::Unowned
            | LiveExecutionPhase::Running { .. }
            | LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Finalizing { .. }
            | LiveExecutionPhase::Finalized { .. }
            | LiveExecutionPhase::Publishing { .. }
            | LiveExecutionPhase::Published { .. } => Err(EffectGateError::NoReplay),
        });
        let (owner, finalizers) = match replaying {
            Ok(phase) => phase,
            Err(error) => {
                return Err(Refused {
                    kept: replay,
                    error,
                });
            }
        };
        // the replay started from the search's effects, and nothing else ran meanwhile
        self.search = replay.effects;
        let finalizers = match outcome {
            ReplayOutcome::Kept => finalizers,
            ReplayOutcome::CancelsFinalizers => Finalizers::Skip,
        };
        self.live = LiveExecutionPhase::Finished {
            owner,
            finalizers,
            replay: ReplayState::Ran,
        };
        Ok(())
    }

    /// Starts evaluating the cfg's `POSTCONDITION`s, once, after a verdict TLC follows with
    /// its finalizers and after any trace replay ended; the gate holds the check in it until
    /// [`EffectGate::finish_postcondition`]
    pub fn run_postcondition(&mut self) -> Result<PostconditionRun, EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned | LiveExecutionPhase::Running { .. } => {
                Err(EffectGateError::NotFinished)
            }
            LiveExecutionPhase::Stopped { .. } => Err(EffectGateError::RunStopped),
            LiveExecutionPhase::Replaying { .. } => Err(EffectGateError::ReplayInProgress),
            LiveExecutionPhase::Finalizing { .. } => Err(EffectGateError::PostconditionInProgress),
            LiveExecutionPhase::Finalized { .. } => Err(EffectGateError::PostconditionAlreadyRun),
            LiveExecutionPhase::Publishing { .. } | LiveExecutionPhase::Published { .. } => {
                Err(EffectGateError::OutputPublished)
            }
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
                self.live = LiveExecutionPhase::Finalizing { owner };
                Ok(PostconditionRun {
                    gate: self.id,
                    epoch: self.last_epoch,
                    startup,
                    effects: self.search,
                })
            }
        }
    }

    /// Ends the postcondition, adding its effects to the search's
    pub fn finish_postcondition(
        &mut self,
        post: PostconditionRun,
    ) -> Result<(), Refused<PostconditionRun>> {
        let finalizing = self.own(post.gate).and(match self.live {
            LiveExecutionPhase::Finalizing { owner } => Ok(owner),
            LiveExecutionPhase::Unowned
            | LiveExecutionPhase::Running { .. }
            | LiveExecutionPhase::Finished { .. }
            | LiveExecutionPhase::Replaying { .. }
            | LiveExecutionPhase::Stopped { .. }
            | LiveExecutionPhase::Finalized { .. }
            | LiveExecutionPhase::Publishing { .. }
            | LiveExecutionPhase::Published { .. } => Err(EffectGateError::NoPostcondition),
        });
        match finalizing {
            Ok(owner) => {
                // the postcondition started from the search's effects, and nothing else ran
                // meanwhile
                self.search = post.effects;
                self.live = LiveExecutionPhase::Finalized { owner };
                Ok(())
            }
            Err(error) => Err(Refused { kept: post, error }),
        }
    }

    /// The verdict's owner while no pass after the search runs, refusing otherwise
    fn settled_verdict(&self) -> Result<LiveOwner, EffectGateError> {
        match self.live {
            LiveExecutionPhase::Unowned | LiveExecutionPhase::Running { .. } => {
                Err(EffectGateError::NotFinished)
            }
            LiveExecutionPhase::Stopped { .. } => Err(EffectGateError::RunStopped),
            LiveExecutionPhase::Replaying { .. } => Err(EffectGateError::ReplayInProgress),
            LiveExecutionPhase::Finalizing { .. } => Err(EffectGateError::PostconditionInProgress),
            LiveExecutionPhase::Publishing { .. } | LiveExecutionPhase::Published { .. } => {
                Err(EffectGateError::OutputPublished)
            }
            LiveExecutionPhase::Finished { owner, .. }
            | LiveExecutionPhase::Finalized { owner } => Ok(owner),
        }
    }

    /// Revokes the verdict where a pass after it does not let it stand: an agreement check
    /// that rejects it, an evaluation after the search that stops with no TLC answer. The
    /// check then ends as stopped, publishing no output
    pub fn revoke_verdict(&mut self) -> Result<(), EffectGateError> {
        let owner = self.settled_verdict()?;
        self.live = LiveExecutionPhase::Stopped { owner };
        Ok(())
    }

    /// Publish a verdict with no deferred writes, stopping if any reservation is missing
    pub fn publish_output(&mut self) -> Result<PublishOutput, EffectGateError> {
        self.verify_writes::<PendingWrite>(&[])?
            .commit(|_, _| Ok(()))
    }

    /// Validate all reservations before issuing any publication permit
    /// An incomplete or invalid batch stops the check and leaves the caller's writes intact
    pub fn verify_writes<'a, T: AsRef<PendingWrite>>(
        &'a mut self,
        writes: &'a [T],
    ) -> Result<VerifiedWrites<'a, T>, EffectGateError> {
        let owner = self.settled_verdict()?;
        self.live = LiveExecutionPhase::Publishing { owner };
        let batch = VerifiedWrites {
            phase: &mut self.live,
            owner,
            writes,
        };
        if u32::try_from(writes.len()) != Ok(self.search.reserved) {
            return Err(EffectGateError::DeferredWritePending);
        }
        for (expected, write) in (1..=self.search.reserved).zip(writes) {
            let ticket = write.as_ref();
            if ticket.gate != self.id {
                return Err(EffectGateError::ForeignGate);
            }
            if ticket.epoch != self.last_epoch {
                return Err(EffectGateError::StaleAuthority);
            }
            if ticket.sequence != expected {
                return Err(EffectGateError::WriteOutOfOrder);
            }
        }
        Ok(batch)
    }
}

#[cfg(test)]
mod tests {
    use std::vec::Vec;

    use super::*;

    crate::effect_io!();

    fn fresh_startup(gate: &mut EffectGate) -> LiveStartup {
        let grant = gate.grant_live(FirstOwner::Compiled).unwrap();
        let StartupHandle::Perform(startup) = gate.begin_startup(grant.authority).unwrap() else {
            panic!("fresh owner must perform startup")
        };
        startup
    }

    #[test]
    fn permits_borrow_the_owner_and_account_for_each_operation() {
        assert_eq!(size_of::<WorldWritePermit<'_>>(), 0);
        assert_eq!(size_of::<ProcessPermit<'_>>(), 0);
        assert_eq!(size_of::<PrintPermit<'_>>(), 0);
        assert_eq!(size_of::<ClockPermit<'_>>(), 0);
        let mut live = gate(AfterSearch::Nothing);
        let auth = fresh_startup(&mut live);
        let mut other = gate(AfterSearch::Nothing);
        assert_eq!(
            other.authorize_write(&auth).unwrap_err(),
            EffectGateError::ForeignGate
        );
        assert_eq!(
            other.authorize_process(&auth).unwrap_err(),
            EffectGateError::ForeignGate
        );
        assert_eq!(
            other.authorize_print(&auth).unwrap_err(),
            EffectGateError::ForeignGate
        );
        assert_eq!(
            other.authorize_clock(&auth).unwrap_err(),
            EffectGateError::ForeignGate
        );
        assert_eq!(other.startup(), StartupPhase::Pending);
        let _write = live.authorize_write(&auth).unwrap();
        let _process = live.authorize_process(&auth).unwrap();
        let _print = live.authorize_print(&auth).unwrap();
        let _clock = live.authorize_clock(&auth).unwrap();
        let auth = auth.commit_startup(&mut live).unwrap();
        let summary = committed_record(&live).summary;
        assert_eq!(summary.file_writes().get(), 1);
        assert_eq!(summary.process_runs().get(), 1);
        assert_eq!(summary.prints().get(), 1);
        assert_eq!(summary.nondeterministic_reads().get(), 1);
        let _clock = live.authorize_clock(&auth).unwrap();
        assert_eq!(live.search().clock_reads().get(), 1);
        let _print = live.authorize_print(&auth).unwrap();
        assert_eq!(live.search().prints().get(), 1);
    }

    #[test]
    fn clock_refusal_precedes_the_read_and_speculative_output_stays_private() {
        let mut live = gate(AfterSearch::Reevaluates);
        let auth = fresh_startup(&mut live);
        assert!(matches!(
            live.authorize_clock(&auth),
            Err(EffectGateError::ReevaluationWouldDiverge { .. })
        ));
        assert_eq!(live.startup(), StartupPhase::Pending);
        let mut capture =
            effect_io::Capture::new(live.speculative_ledger(SpeculativeRun::Generation));
        capture.print("private".into());
        let _clock = capture.authorize_clock();
        assert!(matches!(
            capture.adopt(&mut live, StartupOutcome::Evaluated),
            Err(effect_io::AdoptionError::Reuse(
                ReuseBlockedReason::ObservedNondeterminism {
                    observations: EffectCount(1)
                }
            ))
        ));
        assert_eq!(live.startup(), StartupPhase::Pending);
    }

    #[test]
    fn adoption_requires_preserving_the_private_prints() {
        let mut live = gate(AfterSearch::Nothing);
        let mut lost = effect_io::Capture::new(live.speculative_ledger(SpeculativeRun::Tier0));
        lost.print("discarded".into());
        assert_eq!(
            can_reuse_speculative(lost.into_ledger().complete(StartupOutcome::Evaluated)),
            Err(ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount(1)
            })
        );

        let mut kept = effect_io::Capture::new(live.speculative_ledger(SpeculativeRun::Tier0));
        kept.print("startup".into());
        kept.begin_search();
        let _clock = kept.authorize_clock();
        kept.print("search".into());
        let (_grant, lines) = kept.adopt(&mut live, StartupOutcome::Evaluated).unwrap();
        assert_eq!(lines.into_lines(), ["startup", "search"]);
        assert_eq!(committed_record(&live).summary.prints().get(), 1);
        assert_eq!(live.search().prints().get(), 1);
        assert_eq!(live.search().clock_reads().get(), 1);
    }

    #[test]
    fn fallback_cannot_repeat_committed_startup_as_search() {
        let mut live = gate(AfterSearch::Nothing);
        let startup = fresh_startup(&mut live);
        let _write = live.authorize_write(&startup).unwrap();
        let mut first = effect_io::Buffer::default();
        first.push(live.authorize_print(&startup).unwrap(), "startup".into());
        let search = startup.commit_startup(&mut live).unwrap();
        let fallback = live
            .hand_off(search.into_authority(), Handoff::FallbackToInterp)
            .unwrap();
        let StartupDirective::AlreadyCommitted(record) = fallback.startup else {
            panic!("startup must stay committed")
        };
        assert_eq!(record.summary.file_writes().get(), 1);
        assert_eq!(record.summary.prints().get(), 1);
        let refused = live.resume_adopted(fallback.authority).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        let StartupHandle::AlreadyCommitted(mut replay) = live.begin_startup(refused.kept).unwrap()
        else {
            panic!("fallback must replay committed startup")
        };
        let mut rebuilt = effect_io::Buffer::default();
        rebuilt.push(replay.authorize_print(), "startup".into());
        assert_eq!(rebuilt.into_lines(), first.into_lines());
        assert_eq!(live.search(), SearchEffects::default());
        assert_eq!(committed_record(&live), record);
        let search = replay.finish_startup_replay(&mut live).unwrap();
        let _write = live.authorize_write(&search).unwrap();
        assert_eq!(live.search().world_effects().get(), 1);
        assert_eq!(committed_record(&live), record);
    }

    #[test]
    fn a_reported_nondeterministic_startup_enters_search_without_replay() {
        let mut live = gate(AfterSearch::Nothing);
        let startup = fresh_startup(&mut live);
        let search = startup.report_startup(&mut live, &[RANDOM, PRINT]).unwrap();
        let _line = live.authorize_print(&search).unwrap();
        assert_eq!(live.search().prints().get(), 1);
        let record = committed_record(&live);
        assert_eq!(record.summary.nondeterministic_reads().get(), 1);
        assert_eq!(record.summary.prints().get(), 1);
        let refused = live.begin_startup(search.into_authority()).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupAlreadyCommitted);
        assert_eq!(committed_record(&live), record);
    }

    #[test]
    fn startup_observations_and_registers_stay_with_the_same_owner_after_a_write() {
        let mut live = gate(AfterSearch::Reevaluates);
        let startup = fresh_startup(&mut live);
        let _write = live.authorize_write(&startup).unwrap();
        startup.register_write(&mut live).unwrap();
        startup.observe(&mut live, Observation::World).unwrap();
        startup
            .observe(&mut live, Observation::RecordedDraw)
            .unwrap();
        let clock = startup.authorize_recorded_clock(&mut live).unwrap();
        assert!(effect_io::now(clock) > std::time::UNIX_EPOCH);
        let _search = startup.commit_startup(&mut live).unwrap();
        let summary = committed_record(&live).summary;
        assert_eq!(summary.file_writes().get(), 1);
        assert_eq!(summary.register_writes().get(), 1);
        assert_eq!(summary.world_reads().get(), 1);
        assert_eq!(summary.recorded_draws().get(), 1);
        assert_eq!(summary.recorded_reads().get(), 1);
        assert_eq!(summary.nondeterministic_reads(), EffectCount::ZERO);

        let mut other = gate(AfterSearch::Reevaluates);
        let mut capture =
            effect_io::Capture::new(other.speculative_ledger(SpeculativeRun::Generation));
        capture.register_write();
        capture.observe(Observation::World);
        let _clock = capture.authorize_recorded_clock();
        capture.begin_search();
        let _clock = capture.authorize_recorded_clock();
        let (_owner, lines) = capture
            .adopt(&mut other, StartupOutcome::Evaluated)
            .unwrap();
        assert!(lines.into_lines().is_empty());
        let summary = committed_record(&other).summary;
        assert_eq!(summary.register_writes().get(), 1);
        assert_eq!(summary.world_reads().get(), 1);
        assert_eq!(summary.recorded_reads().get(), 1);
        assert_eq!(other.search().clock_reads().get(), 1);
    }

    #[test]
    fn an_abandoned_attempt_can_only_restart_under_a_new_owner() {
        let mut live = gate(AfterSearch::Nothing);
        let startup = fresh_startup(&mut live);
        startup.observe(&mut live, Observation::Recorded).unwrap();
        startup.register_write(&mut live).unwrap();
        let _line = live.authorize_print(&startup).unwrap();
        let before = live.startup();
        let refused = live.begin_startup(startup.into_authority()).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        assert_eq!(live.startup(), before);
        let retry = live.hand_off(refused.kept, Handoff::Retry).unwrap();
        let StartupHandle::Perform(fresh) = live.begin_startup(retry.authority).unwrap() else {
            panic!("a fresh attempt must not inherit the abandoned attempt");
        };
        let _line = live.authorize_print(&fresh).unwrap();
        let search = fresh.commit_startup(&mut live).unwrap();
        assert_eq!(
            committed_record(&live).summary,
            StartupEffectSummary::EMPTY.counted(PRINT)
        );
        let refused = live.begin_startup(search.into_authority()).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupAlreadyCommitted);
        let retry = live.hand_off(refused.kept, Handoff::Retry).unwrap();
        let StartupHandle::AlreadyCommitted(mut replay) =
            live.begin_startup(retry.authority).unwrap()
        else {
            panic!("a committed attempt must replay");
        };
        let _line = replay.authorize_print();
        let search = replay.finish_startup_replay(&mut live).unwrap();
        assert_eq!(
            live.begin_startup(search.into_authority())
                .unwrap_err()
                .error,
            EffectGateError::StartupAlreadyCommitted
        );
        assert_eq!(live.search().prints(), EffectCount::ZERO);
    }

    #[test]
    fn fallback_transfers_the_captured_lines_only_after_adoption() {
        let (mut live, owner) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        let mut rejected =
            effect_io::Capture::new(live.speculative_ledger(SpeculativeRun::Recheck));
        rejected.print("lost".into());
        rejected.record(WRITE);
        let Err((
            owner,
            effect_io::AdoptionError::Reuse(ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount(1),
            }),
        )) = rejected.adopt_fallback(&mut live, owner, StartupOutcome::Evaluated)
        else {
            panic!("a recheck that skipped a write must return the original owner")
        };
        assert_eq!(owner.owner(), LiveOwner::Compiled);
        let mut kept = effect_io::Capture::new(live.speculative_ledger(SpeculativeRun::Recheck));
        kept.withhold_committed(WorldEffect::FileWrite);
        kept.print("kept".into());
        let (grant, lines) = kept
            .adopt_fallback(&mut live, owner, StartupOutcome::Evaluated)
            .unwrap();
        assert_eq!(grant.authority.owner(), LiveOwner::InterpFallback);
        assert_eq!(lines.into_lines(), ["kept"]);
        let refused = live.begin_startup(grant.authority).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupAlreadyCommitted);
        let search = live.resume_adopted(refused.kept).unwrap();
        assert_eq!(
            live.resume_adopted(search.into_authority())
                .unwrap_err()
                .error,
            EffectGateError::StartupAlreadyCommitted
        );
    }

    #[test]
    fn interrupted_startup_replay_can_only_stop_or_hand_off() {
        let (mut live, owner) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        let grant = live.hand_off(owner, Handoff::FallbackToInterp).unwrap();
        let StartupHandle::AlreadyCommitted(replay) = live.begin_startup(grant.authority).unwrap()
        else {
            panic!("expected replay")
        };
        let owner = replay.into_authority();
        assert_eq!(
            live.emit(&owner, ExternalEffect::FILE_WRITE),
            Err(EffectGateError::StartupInProgress)
        );
        assert_eq!(live.search(), SearchEffects::default());
        let refused = live
            .finish(owner, RunEnding::Verdict(Finalizers::Skip))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        live.finish(refused.kept, RunEnding::Unresolved).unwrap();
        assert_eq!(live.publish_output(), Err(EffectGateError::RunStopped));
    }

    #[test]
    fn a_search_cannot_report_failed_startup() {
        let live = gate(AfterSearch::Nothing);
        let mut ledger = live.speculative_ledger(SpeculativeRun::Tier0);
        ledger.begin_search();
        assert_eq!(
            ledger.complete(StartupOutcome::Failed),
            Err(ReuseBlockedReason::FailedAfterSearch)
        );
    }

    #[test]
    fn invalid_batches_stop_before_any_print_or_file_write() {
        use self::effect_io::{DeferredWrite, WriteMode};
        use std::{env, process};

        fn staged() -> (EffectGate, Vec<PendingWrite>) {
            let mut live = gate(AfterSearch::Nothing);
            let search = fresh_startup(&mut live).commit_startup(&mut live).unwrap();
            let _line = live.authorize_print(&search).unwrap();
            let tickets = (0..3)
                .map(|_| search.reserve_write(&mut live).unwrap())
                .collect();
            live.finish(
                search.into_authority(),
                RunEnding::Verdict(Finalizers::Skip),
            )
            .unwrap();
            (live, tickets)
        }

        let path = env::temp_dir().join(std::format!("warpspec-incomplete-{}", process::id()));
        for expected in [
            EffectGateError::DeferredWritePending,
            EffectGateError::WriteOutOfOrder,
            EffectGateError::ForeignGate,
            EffectGateError::StaleAuthority,
        ] {
            let (mut live, mut tickets) = staged();
            match expected {
                EffectGateError::DeferredWritePending => {
                    tickets.pop();
                }
                EffectGateError::WriteOutOfOrder => tickets.swap(1, 2),
                EffectGateError::ForeignGate => tickets[2] = staged().1.pop().unwrap(),
                EffectGateError::StaleAuthority => tickets[2].epoch = 0,
                _ => unreachable!(),
            }
            let writes: Vec<_> = tickets
                .into_iter()
                .map(|ticket| {
                    DeferredWrite::new(ticket, path.clone(), b"early".to_vec(), WriteMode::Append)
                })
                .collect();
            let mut printed = Vec::new();
            let result = DeferredWrite::commit(&mut live, &writes).map(|mut output| {
                let _permit = output.authorize_print();
                printed.push("search");
            });
            let error = result.unwrap_err();
            assert_eq!(
                error.get_ref().unwrap().downcast_ref::<EffectGateError>(),
                Some(&expected)
            );
            assert!(!path.exists());
            assert!(printed.is_empty());
            assert_eq!(
                live.live(),
                LiveExecutionPhase::Stopped {
                    owner: LiveOwner::Compiled
                }
            );
            assert_eq!(live.publish_output(), Err(EffectGateError::RunStopped));
        }

        let (mut live, _) = staged();
        assert_eq!(
            live.publish_output(),
            Err(EffectGateError::DeferredWritePending)
        );
        let (mut live, tickets) = staged();
        drop(live.verify_writes(&tickets).unwrap());
        assert_eq!(live.publish_output(), Err(EffectGateError::RunStopped));
    }

    #[test]
    fn a_write_error_stops_the_batch_without_releasing_prints() {
        let mut live = gate(AfterSearch::Nothing);
        let search = fresh_startup(&mut live).commit_startup(&mut live).unwrap();
        let tickets = [
            search.reserve_write(&mut live).unwrap(),
            search.reserve_write(&mut live).unwrap(),
        ];
        live.finish(
            search.into_authority(),
            RunEnding::Verdict(Finalizers::Skip),
        )
        .unwrap();
        let mut attempts = Vec::new();
        let result = live.verify_writes(&tickets).unwrap().commit(|_, ticket| {
            attempts.push(ticket.sequence);
            Err("write failed")
        });
        assert_eq!(result, Err("write failed"));
        assert_eq!(attempts, [1]);
        assert_eq!(live.publish_output(), Err(EffectGateError::RunStopped));
    }

    #[test]
    fn a_foreign_publisher_leaves_the_batch_with_its_owner() {
        let stage = || {
            let mut live = gate(AfterSearch::Nothing);
            let search = fresh_startup(&mut live).commit_startup(&mut live).unwrap();
            let ticket = search.reserve_write(&mut live).unwrap();
            live.finish(
                search.into_authority(),
                RunEnding::Verdict(Finalizers::Skip),
            )
            .unwrap();
            (live, [ticket])
        };
        let (mut live, tickets) = stage();
        let (mut other, _) = stage();
        assert_eq!(
            other.verify_writes(&tickets).unwrap_err(),
            EffectGateError::ForeignGate
        );
        let output = live
            .verify_writes(&tickets)
            .unwrap()
            .commit(|_, _| Ok::<_, ()>(()))
            .unwrap();
        assert_eq!(output.owner(), LiveOwner::Compiled);
    }

    #[test]
    fn an_earlier_failure_retires_all_later_writes_together() {
        let mut live = gate(AfterSearch::Reevaluates);
        let search = fresh_startup(&mut live).commit_startup(&mut live).unwrap();
        let first = search.reserve_write(&mut live).unwrap();
        live.finish(
            search.into_authority(),
            RunEnding::Verdict(Finalizers::Follow),
        )
        .unwrap();
        let mut replay = live.ordered_replay().unwrap();
        let second = replay.authorize_write().unwrap();
        live.finish_replay(replay, ReplayOutcome::Kept).unwrap();
        let post = live.run_postcondition().unwrap();
        live.finish_postcondition(post).unwrap();
        let output = live.verify_writes(&[first, second]).unwrap().discard();
        assert_eq!(output.owner(), LiveOwner::Compiled);
        assert!(matches!(live.live(), LiveExecutionPhase::Published { .. }));
        assert!(live.publish_output().is_err());
    }

    #[test]
    fn pending_writes_follow_the_owner_and_stage_order() {
        let mut live = gate(AfterSearch::Reevaluates);
        let search = fresh_startup(&mut live).commit_startup(&mut live).unwrap();
        let first = search.reserve_write(&mut live).unwrap();
        let before = live.search();
        assert!(matches!(
            live.authorize_process(&search),
            Err(EffectGateError::DeferredWritePending)
        ));
        assert!(matches!(
            live.authorize_write(&search),
            Err(EffectGateError::DeferredWritePending)
        ));
        assert_eq!(live.search(), before);
        live.finish(
            search.into_authority(),
            RunEnding::Verdict(Finalizers::Follow),
        )
        .unwrap();
        let mut replay = live.ordered_replay().unwrap();
        assert!(matches!(
            replay.authorize_process(),
            Err(EffectGateError::DeferredWritePending)
        ));
        let second = replay.authorize_write().unwrap();
        live.finish_replay(replay, ReplayOutcome::Kept).unwrap();
        let mut post = live.run_postcondition().unwrap();
        let third = post.authorize_write().unwrap();
        assert!(matches!(
            post.authorize_process(),
            Err(EffectGateError::DeferredWritePending)
        ));
        live.finish_postcondition(post).unwrap();
        assert_eq!(live.search().world_effects().get(), 3);
        let tickets = [first, second, third];
        let mut released = Vec::new();
        let output = live
            .verify_writes(&tickets)
            .unwrap()
            .commit(|_, ticket| {
                released.push(ticket.sequence);
                Ok::<_, ()>(())
            })
            .unwrap();
        assert_eq!(released, [1, 2, 3]);
        assert_eq!(output.owner(), LiveOwner::Compiled);
        assert_eq!(
            live.live(),
            LiveExecutionPhase::Published {
                owner: LiveOwner::Compiled
            }
        );
    }

    #[test]
    fn a_postcondition_reservation_blocks_later_effects_before_directory_creation() {
        use self::effect_io::{DeferredWrite, WriteMode};
        use std::{env, process};

        let (mut live, owner) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        live.finish(owner, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let mut post = live.run_postcondition().unwrap();
        let first = post.authorize_write().unwrap();
        assert!(matches!(
            post.authorize_process(),
            Err(EffectGateError::DeferredWritePending)
        ));
        assert_eq!(
            post.emit(ExternalEffect::FILE_WRITE),
            Err(EffectGateError::DeferredWritePending)
        );
        let dir = env::temp_dir().join(std::format!("warpspec-order-{}", process::id()));
        let path = dir.join("output");
        let later = DeferredWrite::new(
            post.authorize_write().unwrap(),
            path.clone(),
            b"later".to_vec(),
            WriteMode::Replace,
        )
        .create_parents(true);
        live.finish_postcondition(post).unwrap();
        let first = DeferredWrite::new(first, path, b"first".to_vec(), WriteMode::Replace)
            .create_parents(true);
        let writes = [later, first];
        assert!(DeferredWrite::commit(&mut live, &writes).is_err());
        assert!(!dir.exists());
        assert_eq!(live.publish_output(), Err(EffectGateError::RunStopped));
    }

    #[test]
    fn exhausting_write_numbers_does_not_record_an_unpublishable_write() {
        let mut live = gate(AfterSearch::Nothing);
        let search = fresh_startup(&mut live).commit_startup(&mut live).unwrap();
        live.search.reserved = u32::MAX;
        let before = live.search();
        assert_eq!(
            search.reserve_write(&mut live),
            Err(EffectGateError::WriteSequenceExhausted)
        );
        assert_eq!(live.search(), before);
    }

    #[test]
    fn only_the_published_check_can_commit_its_deferred_files() {
        use self::effect_io::{DeferredWrite, WriteMode};
        use std::{env, fs, process};

        let path = env::temp_dir().join(std::format!("warpspec-pending-{}", process::id()));
        fs::write(&path, b"original").unwrap();
        let stage = || {
            let (mut live, owner) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
            live.finish(owner, RunEnding::Verdict(Finalizers::Follow))
                .unwrap();
            let mut replay = live.ordered_replay().unwrap();
            let first = DeferredWrite::new(
                replay.authorize_write().unwrap(),
                path.clone(),
                b"trace".to_vec(),
                WriteMode::Replace,
            );
            live.finish_replay(replay, ReplayOutcome::Kept).unwrap();
            let mut post = live.run_postcondition().unwrap();
            let last = DeferredWrite::new(
                post.authorize_write().unwrap(),
                path.clone(),
                b" post".to_vec(),
                WriteMode::Append,
            );
            live.finish_postcondition(post).unwrap();
            (live, first, last)
        };
        let (mut revoked, old_first, old_last) = stage();
        assert_eq!(fs::read(&path).unwrap(), b"original");
        revoked.revoke_verdict().unwrap();
        assert_eq!(revoked.publish_output(), Err(EffectGateError::RunStopped));
        let (mut live, first, last) = stage();
        let (mut other, _, _) = stage();
        assert!(DeferredWrite::commit(&mut other, &[old_first, old_last]).is_err());
        assert_eq!(fs::read(&path).unwrap(), b"original");
        let output = DeferredWrite::commit(&mut live, &[first, last]).unwrap();
        assert_eq!(output.owner(), LiveOwner::Compiled);
        assert_eq!(fs::read(&path).unwrap(), b"trace post");
        fs::remove_file(path).unwrap();
    }

    #[test]
    fn finalizers_and_publication_borrow_their_own_authority() {
        let (mut live, owner) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        live.finish(owner, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let mut replay = live.ordered_replay().unwrap();
        let _process = replay.authorize_process().unwrap();
        let pending = replay.authorize_write().unwrap();
        assert!(matches!(
            replay.authorize_process(),
            Err(EffectGateError::DeferredWritePending)
        ));
        let _clock = replay.authorize_clock();
        live.finish_replay(replay, ReplayOutcome::Kept).unwrap();
        let mut post = live.run_postcondition().unwrap();
        assert!(matches!(
            post.authorize_process(),
            Err(EffectGateError::DeferredWritePending)
        ));
        let _print = post.authorize_print();
        live.finish_postcondition(post).unwrap();
        assert_eq!(live.search().world_effects().get(), 2);
        assert_eq!(live.search().prints().get(), 1);
        assert_eq!(live.search().clock_reads().get(), 1);
        let mut output = live
            .verify_writes(&[pending])
            .unwrap()
            .commit(|_, _| Ok::<_, ()>(()))
            .unwrap();
        let _print: PrintPermit<'_, PublishOutput> = output.authorize_print();
        assert_eq!(output.owner(), LiveOwner::Compiled);
        assert_eq!(
            live.live(),
            LiveExecutionPhase::Published {
                owner: LiveOwner::Compiled
            }
        );
    }

    const PRINT: EffectEvent = EffectEvent::External(ExternalEffect::Print);
    const WRITE: EffectEvent = EffectEvent::External(ExternalEffect::FILE_WRITE);
    const RUN: EffectEvent = EffectEvent::External(ExternalEffect::PROCESS_RUN);
    const WORLD_READ: EffectEvent = EffectEvent::Observe(Observation::World);
    const RANDOM: EffectEvent = EffectEvent::Observe(Observation::Nondeterministic);
    const RECORDED: EffectEvent = EffectEvent::Observe(Observation::Recorded);

    fn gate(after: AfterSearch) -> EffectGate {
        EffectGate::new(after).unwrap()
    }

    /// A gate whose first owner performed startup with one register write, one print and one
    /// file write, and committed it as evaluated
    fn committed(owner: FirstOwner, after: AfterSearch) -> (EffectGate, LiveAuthority) {
        let mut gate = gate(after);
        let grant = gate.grant_live(owner).unwrap();
        assert_eq!(grant.startup, StartupDirective::Perform(after));
        let auth = grant.authority;
        gate.record_startup(&auth, EffectEvent::RegisterWrite)
            .unwrap();
        gate.record_startup(&auth, PRINT).unwrap();
        gate.record_startup(&auth, WRITE).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        (gate, auth)
    }

    /// A clean completed speculative run of `gate` with one captured print
    fn clean_proof(gate: &EffectGate, run: SpeculativeRun) -> SpeculativeReuseProof {
        let mut ledger = gate.speculative_ledger(run);
        ledger.record(EffectEvent::RegisterWrite);
        ledger.buffer_print(&mut Vec::new(), "line");
        ledger.record(RECORDED);
        can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).unwrap()
    }

    /// A recheck that withheld the startup [`committed`] commits
    fn recheck_of_committed(gate: &EffectGate) -> SpeculativeReuseProof {
        let mut ledger = gate.speculative_ledger(SpeculativeRun::Recheck);
        ledger.buffer_print(&mut Vec::new(), "line");
        assert_eq!(
            ledger.withhold_committed(WorldEffect::FileWrite),
            SpeculativeEffect::Withheld(WorldEffect::FileWrite)
        );
        can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).unwrap()
    }

    fn committed_record(gate: &EffectGate) -> StartupRecord {
        match gate.startup() {
            StartupPhase::Committed(record) => record,
            other => panic!("startup is {other:?}, not committed"),
        }
    }

    fn emitted(effect: LiveStartupEffect) -> WorldEffectRecord {
        match effect {
            LiveStartupEffect::External(Emission::Emit(permit)) => permit,
            other => panic!("{other:?} is not a world effect"),
        }
    }

    #[test]
    fn speculative_runs_write_registers_privately_capture_prints_and_skip_world_effects() {
        let gate = gate(AfterSearch::Nothing);
        let EffectPermission::SpeculativePrivate(mut ledger) =
            EffectPermission::from(gate.speculative_ledger(SpeculativeRun::Tier0))
        else {
            panic!("a speculative permission holds a ledger");
        };
        assert_eq!(
            ledger.record(EffectEvent::RegisterWrite),
            SpeculativeEffect::PrivateRegisterWrite
        );
        ledger.buffer_print(&mut Vec::new(), "line");
        assert_eq!(
            ledger.record(PRINT),
            SpeculativeEffect::Skipped(ExternalEffect::Print)
        );
        assert_eq!(
            ledger.record(WRITE),
            SpeculativeEffect::Skipped(ExternalEffect::FILE_WRITE)
        );
        assert_eq!(
            ledger.record(RUN),
            SpeculativeEffect::Skipped(ExternalEffect::PROCESS_RUN)
        );
        assert_eq!(
            ledger.record(WORLD_READ),
            SpeculativeEffect::Observed(Observation::World)
        );
        assert_eq!(ledger.run(), SpeculativeRun::Tier0);
        assert_eq!(ledger.skipped_external_effects().get(), 3);
        let summary = ledger.summary();
        assert_eq!(summary.register_writes().get(), 1);
        assert_eq!(summary.prints().get(), 1);
        assert!(summary.world_effects().is_zero());
        assert_eq!(summary.world_reads().get(), 1);
        // the gate saw none of it
        assert_eq!(gate.live(), LiveExecutionPhase::Unowned);
        assert_eq!(gate.startup(), StartupPhase::Pending);
    }

    #[test]
    fn a_probe_cannot_recover_from_denial_by_finishing_or_failing() {
        let gate = gate(AfterSearch::Nothing);
        for run in [
            SpeculativeRun::Generation,
            SpeculativeRun::Tier0,
            SpeculativeRun::Recheck,
        ] {
            for outcome in [StartupOutcome::Evaluated, StartupOutcome::Failed] {
                let proof =
                    can_reuse_speculative(gate.probe_ledger(run).complete(outcome)).unwrap();
                assert_eq!(proof.run(), run);
                for event in [
                    PRINT,
                    WRITE,
                    RUN,
                    EffectEvent::RegisterWrite,
                    EffectEvent::Observe(Observation::Recorded),
                    EffectEvent::Observe(Observation::RecordedDraw),
                    EffectEvent::Observe(Observation::World),
                    EffectEvent::Observe(Observation::Nondeterministic),
                ] {
                    let mut probe = gate.probe_ledger(run);
                    probe.deny(event.into());
                    probe.deny(DeniedEffect::Print);
                    assert_eq!(
                        can_reuse_speculative(probe.complete(outcome)),
                        Err(ReuseBlockedReason::Denied(event.into()))
                    );
                }
            }
        }
    }

    #[test]
    fn any_skipped_effect_blocks_reuse() {
        let gate = gate(AfterSearch::Nothing);
        for event in [PRINT, WRITE, RUN] {
            let mut ledger = gate.speculative_ledger(SpeculativeRun::Generation);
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
        let gate = gate(AfterSearch::Nothing);
        let mut ledger = gate.speculative_ledger(SpeculativeRun::Generation);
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
    fn recorded_draws_belong_to_the_search_that_took_them() {
        let mut gate = gate(AfterSearch::Reevaluates);
        let mut ledger = gate.speculative_ledger(SpeculativeRun::Tier0);
        ledger.record(EffectEvent::Observe(Observation::RecordedDraw));
        let proof = can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).unwrap();
        assert_eq!(proof.record().summary.recorded_draws().get(), 1);
        let grant = gate.adopt_speculative(proof).unwrap();
        let mut other = gate.speculative_ledger(SpeculativeRun::Recheck);
        other.record(EffectEvent::Observe(Observation::RecordedDraw));
        assert!(other.cannot_replay_reads());
        assert_eq!(
            can_reuse_speculative(other.complete(StartupOutcome::Evaluated)),
            Err(ReuseBlockedReason::ObservedNondeterminism {
                observations: EffectCount(1)
            })
        );
        gate.finish(grant.authority, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        let _replay = gate.ordered_replay().unwrap();
    }

    #[test]
    fn a_terminal_tier0_search_keeps_its_draw_but_cannot_replay_it() {
        let mut gate = gate(AfterSearch::ExplainOnError);
        let mut random = gate.speculative_ledger(SpeculativeRun::Tier0);
        random.record(RANDOM);
        let proof = can_reuse_speculative(random.complete(StartupOutcome::Evaluated)).unwrap();
        let grant = gate.adopt_speculative(proof).unwrap();
        gate.finish(grant.authority, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            })
        );
        assert_eq!(gate.publish_output().unwrap().owner(), LiveOwner::Tier0);
    }

    #[test]
    fn unrecorded_nondeterministic_reads_block_reuse_and_world_reads_do_not() {
        let gate = gate(AfterSearch::Reevaluates);
        let mut random = gate.speculative_ledger(SpeculativeRun::Tier0);
        random.record(RANDOM);
        let random = random.complete(StartupOutcome::Evaluated);
        assert_eq!(random.as_ref().unwrap().observed_nondeterminism().get(), 1);
        assert_eq!(
            can_reuse_speculative(random),
            Err(ReuseBlockedReason::ObservedNondeterminism {
                observations: EffectCount(1)
            })
        );

        // a speculative run changes nothing, so rereading the environment sees the same
        let mut env = gate.speculative_ledger(SpeculativeRun::Tier0);
        env.record(WORLD_READ);
        let proof = can_reuse_speculative(env.complete(StartupOutcome::Failed)).unwrap();
        assert_eq!(proof.record().status, StartupStatus::Failed);
        assert_eq!(proof.record().summary.world_reads().get(), 1);
    }

    #[test]
    fn failed_startup_accepts_only_its_adopted_grant() {
        let mut adopted = gate(AfterSearch::Nothing);
        let ledger = adopted.speculative_ledger(SpeculativeRun::Tier0);
        let proof = can_reuse_speculative(ledger.complete(StartupOutcome::Failed)).unwrap();
        let grant = adopted.adopt_speculative(proof).unwrap();
        let mut other = gate(AfterSearch::Nothing);
        let foreign = other.grant_live(FirstOwner::Tier0).unwrap();
        assert_eq!(
            RunHandle::adopted(&mut adopted, foreign).unwrap_err(),
            EffectGateError::ForeignGate
        );
        assert!(matches!(
            RunHandle::adopted(&mut adopted, grant),
            Ok(RunHandle::Stopped(_))
        ));
        assert_eq!(adopted.entry, EpochEntry::Complete);

        let mut live = gate(AfterSearch::Nothing);
        let grant = live.grant_live(FirstOwner::Tier0).unwrap();
        live.commit_startup(&grant.authority, StartupOutcome::Failed)
            .unwrap();
        assert_eq!(
            RunHandle::adopted(&mut live, grant).unwrap_err(),
            EffectGateError::StartupAlreadyCommitted
        );
    }

    #[test]
    fn a_clean_speculative_run_is_adopted_as_its_engine_and_commits_startup_once() {
        let mut gate = gate(AfterSearch::Reevaluates);
        let proof = clean_proof(&gate, SpeculativeRun::Tier0);
        let record = proof.record();
        assert_eq!(record.status, StartupStatus::Evaluated);
        assert_eq!(record.summary.register_writes().get(), 1);
        assert_eq!(record.summary.prints().get(), 1);
        assert_eq!(record.summary.recorded_reads().get(), 1);

        let grant = gate.adopt_speculative(proof).unwrap();
        assert_eq!(grant.startup, StartupDirective::AlreadyCommitted(record));
        assert_eq!(committed_record(&gate), record);
        let auth = grant.authority;
        assert_eq!(auth.owner(), LiveOwner::Tier0);

        // the adopted owner cannot perform startup again
        assert_eq!(
            gate.record_startup(&auth, WRITE),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(
            gate.commit_startup(&auth, StartupOutcome::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );

        // a second clean run finds the check owned and gets its proof back
        let refused = gate
            .adopt_speculative(clean_proof(&gate, SpeculativeRun::Generation))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::LiveAlreadyOwned);
        assert_eq!(refused.kept.run(), SpeculativeRun::Generation);
        assert_eq!(committed_record(&gate), record);

        // the adopted run's output is published once, after its verdict
        gate.finish(auth, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        assert_eq!(gate.publish_output().unwrap().owner(), LiveOwner::Tier0);
        assert_eq!(gate.publish_output(), Err(EffectGateError::OutputPublished));
    }

    #[test]
    fn a_speculative_generation_is_adopted_as_the_compiled_pipeline() {
        let mut gate = gate(AfterSearch::Nothing);
        let grant = gate
            .adopt_speculative(clean_proof(&gate, SpeculativeRun::Generation))
            .unwrap();
        assert_eq!(grant.authority.owner(), LiveOwner::Compiled);
        let refused = gate
            .adopt_speculative(clean_proof(&gate, SpeculativeRun::Recheck))
            .unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::WrongSpeculativeRun {
                run: SpeculativeRun::Recheck
            }
        );
    }

    #[test]
    fn a_first_run_that_withheld_world_effects_nobody_caused_is_not_adopted() {
        let mut gate = gate(AfterSearch::Nothing);
        let mut ledger = gate.speculative_ledger(SpeculativeRun::Generation);
        ledger.withhold_committed(WorldEffect::ProcessRun);
        let proof = can_reuse_speculative(ledger.complete(StartupOutcome::Evaluated)).unwrap();
        let refused = gate.adopt_speculative(proof).unwrap_err();
        assert_eq!(refused.error, EffectGateError::AdoptionDiverges);
        assert_eq!(gate.live(), LiveExecutionPhase::Unowned);
    }

    #[test]
    fn a_proof_or_ledger_from_another_gate_or_the_wrong_run_is_refused() {
        let mut gate = gate(AfterSearch::Nothing);
        let other = EffectGate::new(AfterSearch::Nothing).unwrap();
        let refused = gate
            .adopt_speculative(clean_proof(&other, SpeculativeRun::Tier0))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        let refused = gate
            .promote_tier0(other.speculative_ledger(SpeculativeRun::Tier0))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        let refused = gate
            .promote_tier0(gate.speculative_ledger(SpeculativeRun::Generation))
            .unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::WrongSpeculativeRun {
                run: SpeculativeRun::Generation
            }
        );
        assert_eq!(gate.live(), LiveExecutionPhase::Unowned);
    }

    #[test]
    fn adoption_is_refused_once_a_live_owner_ran() {
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, WRITE).unwrap();
        let refused = gate
            .adopt_speculative(clean_proof(&gate, SpeculativeRun::Generation))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::LiveAlreadyOwned);
        // the live owner's stop commits its startup, so nothing adopts afterwards
        gate.finish(auth, RunEnding::Unresolved).unwrap();
        let refused = gate
            .adopt_speculative(clean_proof(&gate, SpeculativeRun::Generation))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::RunAlreadyEnded);
        assert_eq!(
            gate.grant_live(FirstOwner::Tier0).unwrap_err(),
            EffectGateError::RunAlreadyEnded
        );
        assert_eq!(committed_record(&gate).summary.file_writes().get(), 1);
        // a stopped run has no verdict, so no output
        assert_eq!(gate.publish_output(), Err(EffectGateError::RunStopped));
    }

    #[test]
    fn live_startup_buffers_prints_numbers_world_effects_and_commits_once() {
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
        assert_eq!(
            gate.record_startup(&auth, EffectEvent::RegisterWrite),
            Ok(LiveStartupEffect::RegisterWrite)
        );
        assert_eq!(
            gate.record_startup(&auth, PRINT),
            Ok(LiveStartupEffect::External(Emission::Buffered))
        );
        let write = emitted(gate.record_startup(&auth, WRITE).unwrap());
        assert_eq!(
            (write.effect(), write.sequence()),
            (WorldEffect::FileWrite, EffectCount(1))
        );
        let run = emitted(gate.record_startup(&auth, RUN).unwrap());
        assert_eq!(
            (run.effect(), run.sequence()),
            (WorldEffect::ProcessRun, EffectCount(2))
        );
        // the search causes nothing before startup commits
        assert_eq!(
            gate.emit(&auth, ExternalEffect::Print),
            Err(EffectGateError::StartupInProgress)
        );
        let committed = gate
            .commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let summary = committed.record().summary;
        assert_eq!(summary.prints().get(), 1);
        assert_eq!(summary.file_writes().get(), 1);
        assert_eq!(summary.process_runs().get(), 1);
        assert_eq!(summary.register_writes().get(), 1);
        assert_eq!(
            gate.commit_startup(&auth, StartupOutcome::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(
            gate.record_startup(&auth, PRINT),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        assert_eq!(
            gate.emit(&auth, ExternalEffect::Print),
            Ok(Emission::Buffered)
        );
        let Emission::Emit(search) = gate.emit(&auth, ExternalEffect::FILE_WRITE).unwrap() else {
            panic!("a search write happens now");
        };
        assert_eq!(search.sequence(), EffectCount(1));
        assert_eq!(gate.search().prints(), EffectCount(1));
        assert_eq!(gate.search().world_effects(), EffectCount(1));
        assert_eq!(committed_record(&gate), committed.record());
    }

    #[test]
    fn an_engine_that_reports_afterwards_commits_every_event_it_caused() {
        let mut gate = gate(AfterSearch::Reevaluates);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let phase = gate
            .report_startup(
                &auth,
                &[PRINT, WORLD_READ, WRITE, EffectEvent::RegisterWrite],
                StartupStatus::Evaluated,
            )
            .unwrap();
        let record = committed_record(&gate);
        assert_eq!(phase, StartupPhase::Committed(record));
        assert_eq!(record.summary.prints().get(), 1);
        assert_eq!(record.summary.file_writes().get(), 1);
        assert_eq!(record.summary.divergent_reads().get(), 1);
        assert_eq!(
            gate.report_startup(&auth, &[], StartupStatus::Evaluated),
            Err(EffectGateError::StartupAlreadyCommitted)
        );
        // the divergence it reported is caught where startup would be re-evaluated
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let diverges = EffectGateError::ReevaluationWouldDiverge {
            divergent_reads: EffectCount(1),
        };
        assert_eq!(gate.ordered_replay(), Err(diverges));
        assert_eq!(gate.run_postcondition(), Err(diverges));
        // the verdict and its output stand
        let _output = gate.publish_output().unwrap();
    }

    #[test]
    fn tier0_promotion_drops_its_ledger_and_the_compiled_pipeline_performs_startup() {
        let mut gate = gate(AfterSearch::Nothing);
        let mut tier0 = gate.speculative_ledger(SpeculativeRun::Tier0);
        tier0.buffer_print(&mut Vec::new(), "line");
        tier0.record(WRITE);
        let grant = gate.promote_tier0(tier0).unwrap();
        assert_eq!(grant.authority.owner(), LiveOwner::Compiled);
        assert_eq!(
            grant.startup,
            StartupDirective::Perform(AfterSearch::Nothing)
        );
        gate.record_startup(&grant.authority, PRINT).unwrap();
        gate.record_startup(&grant.authority, WRITE).unwrap();
        let record = gate
            .commit_startup(&grant.authority, StartupOutcome::Evaluated)
            .unwrap()
            .record();
        // what tier 0 captured or skipped is not in the check's startup
        assert_eq!(record.summary.prints().get(), 1);
        assert_eq!(record.summary.file_writes().get(), 1);

        // a second promotion finds the compiled pipeline running
        let refused = gate
            .promote_tier0(gate.speculative_ledger(SpeculativeRun::Tier0))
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
                gate.record_startup(&retried.authority, WRITE),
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
    fn search_prints_are_output_a_handoff_replaces_and_world_effects_block_it() {
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        assert_eq!(
            gate.emit(&auth, ExternalEffect::Print),
            Ok(Emission::Buffered)
        );
        // the interpreter's output replaces the compiled pipeline's, so the print is not
        // shown twice
        let grant = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap();
        assert_eq!(gate.search().prints(), EffectCount::ZERO);
        assert_eq!(
            gate.emit(&grant.authority, ExternalEffect::PROCESS_RUN),
            Err(EffectGateError::StartupInProgress)
        );
        let refused = gate
            .finish(grant.authority, RunEnding::Verdict(Finalizers::Follow))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        let StartupHandle::AlreadyCommitted(replay) = gate.begin_startup(refused.kept).unwrap()
        else {
            panic!("the fallback must replay startup");
        };
        let search = replay.finish_startup_replay(&mut gate).unwrap();
        let _permit = gate.authorize_process(&search).unwrap();
        let auth = search.into_authority();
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
                owner: LiveOwner::InterpFallback,
                epoch: 2
            }
        );
        gate.finish(refused.kept, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
    }

    #[test]
    fn a_handoff_before_any_startup_world_effect_lets_the_new_owner_perform_it() {
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, EffectEvent::RegisterWrite)
            .unwrap();
        gate.record_startup(&auth, PRINT).unwrap();
        gate.record_startup(&auth, WORLD_READ).unwrap();
        let grant = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap();
        assert_eq!(
            grant.startup,
            StartupDirective::Perform(AfterSearch::Nothing)
        );
        assert_eq!(gate.startup(), StartupPhase::Pending);
        gate.record_startup(&grant.authority, PRINT).unwrap();
        let record = gate
            .commit_startup(&grant.authority, StartupOutcome::Evaluated)
            .unwrap()
            .record();
        assert_eq!(record.summary.register_writes(), EffectCount::ZERO);
        assert_eq!(record.summary.prints().get(), 1);
    }

    #[test]
    fn handoffs_are_refused_mid_startup_and_off_their_owner() {
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
        gate.record_startup(&auth, WRITE).unwrap();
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
        assert_eq!(Handoff::FallbackToInterp.target(LiveOwner::Tier0), None);
        assert_eq!(
            Handoff::FallbackToInterp.target(LiveOwner::InterpFallback),
            None
        );
        gate.finish(refused.kept, RunEnding::Unresolved).unwrap();
    }

    #[test]
    fn a_handoff_whose_startup_reevaluation_could_diverge_is_refused() {
        // a startup read a file, unrecorded, then wrote it: a new owner re-reading it would
        // see the write
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
        gate.record_startup(&auth, WORLD_READ).unwrap();
        gate.record_startup(&auth, WRITE).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let reason = gate.can_hand_off(&auth, Handoff::Retry).unwrap_err();
        let refused = gate.hand_off(auth, Handoff::Retry).unwrap_err();
        assert_eq!(reason, refused.error);
        assert_eq!(
            refused.error,
            EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            }
        );

        // a random draw no record keeps diverges as well
        let mut gate = self::gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, RANDOM).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let refused = gate
            .adopt_fallback(auth, clean_proof(&gate, SpeculativeRun::Recheck))
            .unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            }
        );

        // a write before the read leaves the read the same on re-evaluation
        let mut gate = self::gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, WRITE).unwrap();
        gate.record_startup(&auth, WORLD_READ).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        let _ = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap();
    }

    #[test]
    fn an_adopted_recheck_takes_over_and_a_refused_one_leaves_the_compiled_owner() {
        let (mut gate, compiled) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        let record = committed_record(&gate);

        // a recheck that skipped the committed write instead of withholding it is no proof
        let mut skipped = gate.speculative_ledger(SpeculativeRun::Recheck);
        skipped.record(WRITE);
        assert_eq!(
            can_reuse_speculative(skipped.complete(StartupOutcome::Evaluated)).unwrap_err(),
            ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount(1)
            }
        );

        let other = EffectGate::new(AfterSearch::Nothing).unwrap();
        let refused = gate
            .adopt_fallback(compiled, recheck_of_committed(&other))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        let (compiled, _) = refused.kept;

        // a recheck that withheld nothing, or whose startup failed, diverges from startup
        let refused = gate
            .adopt_fallback(compiled, clean_proof(&gate, SpeculativeRun::Recheck))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::AdoptionDiverges);
        let (compiled, _) = refused.kept;
        let mut failed = gate.speculative_ledger(SpeculativeRun::Recheck);
        failed.withhold_committed(WorldEffect::FileWrite);
        let failed = can_reuse_speculative(failed.complete(StartupOutcome::Failed)).unwrap();
        let refused = gate.adopt_fallback(compiled, failed).unwrap_err();
        assert_eq!(refused.error, EffectGateError::AdoptionDiverges);
        let (compiled, _) = refused.kept;
        assert!(matches!(
            gate.live(),
            LiveExecutionPhase::Running {
                owner: LiveOwner::Compiled,
                ..
            }
        ));

        let grant = gate
            .adopt_fallback(compiled, recheck_of_committed(&gate))
            .unwrap();
        assert_eq!(grant.authority.owner(), LiveOwner::InterpFallback);
        assert_eq!(grant.startup, StartupDirective::AlreadyCommitted(record));
        // the recheck's own startup does not replace the committed one
        assert_eq!(committed_record(&gate), record);
        gate.finish(grant.authority, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        assert_eq!(
            gate.publish_output().unwrap().owner(),
            LiveOwner::InterpFallback
        );

        // a tier-0 owner has no fallback
        let (mut gate, tier0) = committed(FirstOwner::Tier0, AfterSearch::Nothing);
        let refused = gate
            .adopt_fallback(tier0, recheck_of_committed(&gate))
            .unwrap_err();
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
        let mut gate = gate(AfterSearch::Nothing);
        let compiled = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let proof = clean_proof(&gate, SpeculativeRun::Recheck);
        let record = proof.record();
        let grant = gate.adopt_fallback(compiled, proof).unwrap();
        assert_eq!(grant.startup, StartupDirective::AlreadyCommitted(record));
        assert_eq!(committed_record(&gate), record);
    }

    #[test]
    fn an_authority_from_another_gate_with_the_same_owner_and_epoch_is_refused() {
        let mut gate = gate(AfterSearch::Nothing);
        let mine = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let mut other = EffectGate::new(AfterSearch::Nothing).unwrap();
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
        let mut gate = gate(AfterSearch::Nothing);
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
    fn replay_postcondition_and_output_run_once_in_order_after_a_verdict() {
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        assert_eq!(gate.ordered_replay(), Err(EffectGateError::NotFinished));
        assert_eq!(gate.run_postcondition(), Err(EffectGateError::NotFinished));
        assert_eq!(gate.publish_output(), Err(EffectGateError::NotFinished));
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();

        let mut replay = gate.ordered_replay().unwrap();
        assert_eq!(replay.startup().summary.file_writes().get(), 1);
        assert_eq!(replay.emit(ExternalEffect::Print), Ok(Emission::Buffered));
        let Ok(Emission::Emit(write)) = replay.emit(ExternalEffect::FILE_WRITE) else {
            panic!("a replay write happens now");
        };
        assert_eq!(write.sequence(), EffectCount(1));
        // nothing else runs while the replay does
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayInProgress)
        );
        assert_eq!(
            gate.run_postcondition(),
            Err(EffectGateError::ReplayInProgress)
        );
        assert_eq!(
            gate.publish_output(),
            Err(EffectGateError::ReplayInProgress)
        );
        gate.finish_replay(replay, ReplayOutcome::Kept).unwrap();
        assert_eq!(gate.search().world_effects(), EffectCount(1));
        assert_eq!(gate.search().prints(), EffectCount(1));
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayAlreadyRun)
        );

        let mut post = gate.run_postcondition().unwrap();
        let startup = post.startup();
        assert_eq!(startup, committed_record(&gate));
        assert_eq!(post.emit(ExternalEffect::Print), Ok(Emission::Buffered));
        let Ok(Emission::Emit(write)) = post.emit(ExternalEffect::FILE_WRITE) else {
            panic!("a postcondition write happens now");
        };
        // numbered after the replay's write
        assert_eq!(
            (write.effect(), write.sequence()),
            (WorldEffect::FileWrite, EffectCount(2))
        );
        assert_eq!(
            gate.live(),
            LiveExecutionPhase::Finalizing {
                owner: LiveOwner::Compiled
            }
        );
        // nothing else runs, and no output is published, while the postcondition does
        let in_progress = EffectGateError::PostconditionInProgress;
        assert_eq!(gate.publish_output(), Err(in_progress));
        assert_eq!(gate.run_postcondition(), Err(in_progress));
        assert_eq!(gate.revoke_verdict(), Err(in_progress));
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::ReplayAfterPostcondition)
        );
        gate.finish_postcondition(post).unwrap();
        assert_eq!(gate.search().prints(), EffectCount(2));
        assert_eq!(gate.search().world_effects(), EffectCount(2));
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
        assert_eq!(gate.publish_output().unwrap().owner(), LiveOwner::Compiled);
        assert_eq!(
            gate.run_postcondition(),
            Err(EffectGateError::OutputPublished)
        );
        assert_eq!(gate.ordered_replay(), Err(EffectGateError::OutputPublished));
    }

    #[test]
    fn a_replay_write_after_an_unrecorded_startup_read_is_refused_before_it_happens() {
        let mut gate = gate(AfterSearch::Reevaluates);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, WORLD_READ).unwrap();
        gate.commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let mut replay = gate.ordered_replay().unwrap();
        assert_eq!(
            replay.emit(ExternalEffect::FILE_WRITE),
            Err(EffectGateError::ReevaluationWouldDiverge {
                divergent_reads: EffectCount(1)
            })
        );
        gate.finish_replay(replay, ReplayOutcome::Kept).unwrap();
        assert_eq!(gate.search().world_effects(), EffectCount::ZERO);
        let post = gate.run_postcondition().unwrap();
        gate.finish_postcondition(post).unwrap();
    }

    #[test]
    fn a_replay_that_raises_an_error_cancels_the_postcondition() {
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let replay = gate.ordered_replay().unwrap();
        gate.finish_replay(replay, ReplayOutcome::CancelsFinalizers)
            .unwrap();
        assert_eq!(
            gate.run_postcondition(),
            Err(EffectGateError::FinalizersSkipped)
        );
        let _output = gate.publish_output().unwrap();
    }

    #[test]
    fn a_replay_from_another_gate_or_none_at_all_is_refused() {
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let (mut other, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        other
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let theirs = other.ordered_replay().unwrap();
        let refused = gate.finish_replay(theirs, ReplayOutcome::Kept).unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        let mine = gate.ordered_replay().unwrap();
        gate.finish_replay(mine, ReplayOutcome::Kept).unwrap();
        other
            .finish_replay(refused.kept, ReplayOutcome::Kept)
            .unwrap();
        // the gate holds no replay now
        let stray = OrderedReplay {
            gate: gate.id,
            epoch: gate.last_epoch,
            startup: committed_record(&gate),
            effects: SearchEffects::default(),
        };
        assert_eq!(
            gate.finish_replay(stray, ReplayOutcome::Kept)
                .unwrap_err()
                .error,
            EffectGateError::NoReplay
        );
    }

    #[test]
    fn no_replay_or_postcondition_when_nothing_reevaluates_or_startup_failed() {
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::NothingReevaluates)
        );
        assert_eq!(
            gate.run_postcondition(),
            Err(EffectGateError::NothingReevaluates)
        );
        let _output = gate.publish_output().unwrap();

        // a failed ASSUME has no trace to replay
        let mut gate = self::gate(AfterSearch::Reevaluates);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.commit_startup(&auth, StartupOutcome::Failed).unwrap();
        gate.finish(auth, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        assert_eq!(
            gate.ordered_replay(),
            Err(EffectGateError::StartupDidNotEvaluate {
                status: StartupStatus::Failed
            })
        );
    }

    #[test]
    fn no_postcondition_during_speculation_after_a_stop_or_after_skipped_finalizers() {
        // only a speculative run: nothing authoritative finished
        let mut gate = gate(AfterSearch::Reevaluates);
        let mut ledger = gate.speculative_ledger(SpeculativeRun::Tier0);
        ledger.buffer_print(&mut Vec::new(), "line");
        assert_eq!(gate.run_postcondition(), Err(EffectGateError::NotFinished));
        assert_eq!(gate.ordered_replay(), Err(EffectGateError::NotFinished));
        assert_eq!(gate.publish_output(), Err(EffectGateError::NotFinished));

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
        let replay = errored.ordered_replay().unwrap();
        errored.finish_replay(replay, ReplayOutcome::Kept).unwrap();
    }

    #[test]
    fn verdicts_need_a_committed_startup_and_finalizers_an_evaluated_one() {
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let refused = gate
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupNotCommitted);
        let auth = refused.kept;

        gate.record_startup(&auth, PRINT).unwrap();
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
        let _output = gate.publish_output().unwrap();
    }

    #[test]
    fn a_stop_mid_startup_commits_it_as_unresolved() {
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.record_startup(&auth, WRITE).unwrap();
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
        let mut gate = gate(AfterSearch::Reevaluates);
        let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
        gate.record_startup(&auth, WORLD_READ).unwrap();
        let before = gate.startup();
        let diverges = EffectGateError::ReevaluationWouldDiverge {
            divergent_reads: EffectCount(1),
        };
        assert_eq!(gate.record_startup(&auth, WRITE), Err(diverges));
        assert_eq!(gate.record_startup(&auth, RANDOM), Err(diverges));
        // the refused events left startup as it was
        assert_eq!(gate.startup(), before);

        // a recorded read, a print and a write before any unrecorded world read are fine
        let mut clean = self::gate(AfterSearch::Reevaluates);
        let auth = clean.grant_live(FirstOwner::Compiled).unwrap().authority;
        clean.record_startup(&auth, WRITE).unwrap();
        clean.record_startup(&auth, RECORDED).unwrap();
        clean.record_startup(&auth, WORLD_READ).unwrap();
        clean.record_startup(&auth, PRINT).unwrap();
        clean
            .commit_startup(&auth, StartupOutcome::Evaluated)
            .unwrap();
        // but the search may not then write what startup read
        assert_eq!(clean.emit(&auth, ExternalEffect::FILE_WRITE), Err(diverges));
        assert_eq!(
            clean.emit(&auth, ExternalEffect::Print),
            Ok(Emission::Buffered)
        );
        clean
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let replay = clean.ordered_replay().unwrap();
        clean.finish_replay(replay, ReplayOutcome::Kept).unwrap();
        let post = clean.run_postcondition().unwrap();
        clean.finish_postcondition(post).unwrap();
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
        let saturated = WithheldEffects {
            file_writes: EffectCount::SATURATED,
            process_runs: EffectCount::ZERO,
        };
        let summary = StartupEffectSummary {
            file_writes: EffectCount::SATURATED,
            ..StartupEffectSummary::EMPTY
        };
        // a saturated count stands for an unknown number, so it never matches
        assert!(!saturated.match_startup(&summary));
    }

    #[test]
    fn a_held_postcondition_from_another_gate_or_none_at_all_is_refused() {
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let (mut other, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        other
            .finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let theirs = other.run_postcondition().unwrap();
        let refused = gate.finish_postcondition(theirs).unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        other.finish_postcondition(refused.kept).unwrap();
        let stray = PostconditionRun {
            gate: gate.id,
            epoch: gate.last_epoch,
            startup: committed_record(&gate),
            effects: SearchEffects::default(),
        };
        assert_eq!(
            gate.finish_postcondition(stray).unwrap_err().error,
            EffectGateError::NoPostcondition
        );
        assert!(matches!(gate.live(), LiveExecutionPhase::Finished { .. }));
    }

    #[test]
    fn a_revoked_verdict_publishes_no_output() {
        // an agreement check after the trace replay rejects the verdict
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        assert_eq!(gate.revoke_verdict(), Err(EffectGateError::NotFinished));
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let replay = gate.ordered_replay().unwrap();
        assert_eq!(
            gate.revoke_verdict(),
            Err(EffectGateError::ReplayInProgress)
        );
        gate.finish_replay(replay, ReplayOutcome::Kept).unwrap();
        gate.revoke_verdict().unwrap();
        assert_eq!(
            gate.live(),
            LiveExecutionPhase::Stopped {
                owner: LiveOwner::Compiled
            }
        );
        assert_eq!(gate.publish_output(), Err(EffectGateError::RunStopped));
        assert_eq!(gate.run_postcondition(), Err(EffectGateError::RunStopped));
        assert_eq!(gate.revoke_verdict(), Err(EffectGateError::RunStopped));

        // a postcondition that stops with no TLC answer
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Reevaluates);
        gate.finish(auth, RunEnding::Verdict(Finalizers::Follow))
            .unwrap();
        let post = gate.run_postcondition().unwrap();
        gate.finish_postcondition(post).unwrap();
        gate.revoke_verdict().unwrap();
        assert_eq!(gate.publish_output(), Err(EffectGateError::RunStopped));

        // once published, the verdict stands
        let (mut gate, auth) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        gate.finish(auth, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        let _output = gate.publish_output().unwrap();
        assert_eq!(gate.revoke_verdict(), Err(EffectGateError::OutputPublished));
    }

    #[test]
    fn a_recheck_that_read_what_the_committed_startup_wrote_is_not_reused() {
        let mut gate = gate(AfterSearch::Nothing);
        let compiled = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        // startup read the file through the IO record, then wrote it
        gate.record_startup(&compiled, RECORDED).unwrap();
        gate.record_startup(&compiled, WRITE).unwrap();
        gate.commit_startup(&compiled, StartupOutcome::Evaluated)
            .unwrap();
        assert!(committed_record(&gate).summary.divergent_reads().is_zero());

        // the recheck read the file from disk, past the write, before withholding it
        let mut recheck = gate.speculative_ledger(SpeculativeRun::Recheck);
        recheck.record(WORLD_READ);
        recheck.withhold_committed(WorldEffect::FileWrite);
        assert_eq!(
            can_reuse_speculative(recheck.complete(StartupOutcome::Evaluated)).unwrap_err(),
            ReuseBlockedReason::ObservedNondeterminism {
                observations: EffectCount(1)
            }
        );

        // a read after the withheld write sees what startup's later reads saw
        let mut recheck = gate.speculative_ledger(SpeculativeRun::Recheck);
        recheck.withhold_committed(WorldEffect::FileWrite);
        recheck.record(WORLD_READ);
        let proof = can_reuse_speculative(recheck.complete(StartupOutcome::Evaluated)).unwrap();
        let grant = gate.adopt_fallback(compiled, proof).unwrap();
        assert_eq!(grant.authority.owner(), LiveOwner::InterpFallback);
    }

    #[test]
    fn a_speculative_search_keeps_its_prints_apart_from_startup_and_adds_no_read() {
        let mut gate = gate(AfterSearch::Reevaluates);
        let mut tier0 = gate.speculative_ledger(SpeculativeRun::Tier0);
        tier0.buffer_print(&mut Vec::new(), "line");
        tier0.record(EffectEvent::RegisterWrite);
        tier0.begin_search();
        tier0.begin_search();
        tier0.buffer_print(&mut Vec::new(), "line");
        tier0.buffer_print(&mut Vec::new(), "line");
        tier0.record(EffectEvent::RegisterWrite);
        assert_eq!(
            tier0.record(WORLD_READ),
            SpeculativeEffect::Observed(Observation::World)
        );
        tier0.record(RANDOM);
        let done = tier0.complete(StartupOutcome::Evaluated).unwrap();
        assert_eq!(done.summary().prints(), EffectCount(1));
        assert_eq!(done.summary().world_reads(), EffectCount::ZERO);
        assert_eq!(done.search_prints(), EffectCount(2));
        assert_eq!(done.private_register_writes(), EffectCount(2));
        let grant = gate
            .adopt_speculative(can_reuse_speculative(Ok(done)).unwrap())
            .unwrap();
        // the search's lines are the owner's output, and it caused no world effect
        assert_eq!(gate.search().prints(), EffectCount(2));
        assert_eq!(gate.search().world_effects(), EffectCount::ZERO);
        // so the search may go on writing, and the replay may still read startup
        assert!(matches!(
            gate.emit(&grant.authority, ExternalEffect::FILE_WRITE),
            Ok(Emission::Emit(_))
        ));

        // a world effect during the search is never one startup committed
        let mut recheck = gate.speculative_ledger(SpeculativeRun::Recheck);
        recheck.begin_search();
        assert_eq!(
            recheck.withhold_committed(WorldEffect::FileWrite),
            SpeculativeEffect::Skipped(ExternalEffect::FILE_WRITE)
        );
        let done = recheck.complete(StartupOutcome::Evaluated).unwrap();
        assert_eq!(done.withheld(), WithheldEffects::default());
        assert_eq!(done.skipped_external_effects(), EffectCount(1));
    }

    #[test]
    fn a_reporting_engine_that_stops_mid_startup_leaves_it_in_progress() {
        // it wrote a file, then stopped: no handoff may write it again or lose it
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        let phase = gate
            .report_startup(&auth, &[WRITE], StartupStatus::Unresolved)
            .unwrap();
        assert!(matches!(phase, StartupPhase::InProgress(_)));
        assert_eq!(
            gate.report_startup(&auth, &[], StartupStatus::Evaluated),
            Err(EffectGateError::StartupInProgress)
        );
        assert_eq!(
            gate.emit(&auth, ExternalEffect::Print),
            Err(EffectGateError::StartupInProgress)
        );
        let refused = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        let refused = gate
            .adopt_fallback(refused.kept, clean_proof(&gate, SpeculativeRun::Recheck))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::StartupInProgress);
        gate.finish(refused.kept.0, RunEnding::Unresolved).unwrap();
        let record = committed_record(&gate);
        assert_eq!(record.status, StartupStatus::Unresolved);
        assert_eq!(record.summary.file_writes(), EffectCount(1));

        // one that caused nothing hands the startup over to evaluate anew
        let mut gate = self::gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.report_startup(&auth, &[PRINT, RECORDED], StartupStatus::Unresolved)
            .unwrap();
        let grant = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap();
        assert_eq!(
            grant.startup,
            StartupDirective::Perform(AfterSearch::Nothing)
        );
        assert_eq!(gate.startup(), StartupPhase::Pending);
    }

    #[test]
    fn a_failed_startup_is_the_verdict_no_new_owner_replaces() {
        let failed = EffectGateError::StartupDidNotEvaluate {
            status: StartupStatus::Failed,
        };
        let mut gate = gate(AfterSearch::Nothing);
        let auth = gate.grant_live(FirstOwner::Compiled).unwrap().authority;
        gate.commit_startup(&auth, StartupOutcome::Failed).unwrap();
        let refused = gate.hand_off(auth, Handoff::FallbackToInterp).unwrap_err();
        assert_eq!(refused.error, failed);
        let refused = gate.hand_off(refused.kept, Handoff::Retry).unwrap_err();
        assert_eq!(refused.error, failed);
        let mut recheck = gate.speculative_ledger(SpeculativeRun::Recheck);
        recheck.buffer_print(&mut Vec::new(), "line");
        let proof = can_reuse_speculative(recheck.complete(StartupOutcome::Failed)).unwrap();
        let refused = gate.adopt_fallback(refused.kept, proof).unwrap_err();
        assert_eq!(refused.error, failed);
        gate.finish(refused.kept.0, RunEnding::Verdict(Finalizers::Skip))
            .unwrap();
        assert_eq!(gate.publish_output().unwrap().owner(), LiveOwner::Compiled);
    }

    #[test]
    fn fallbacks_and_handoffs_refuse_foreign_authorities_runs_and_search_effects() {
        let (mut gate, compiled) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        let (_, theirs) = committed(FirstOwner::Compiled, AfterSearch::Nothing);
        let refused = gate
            .adopt_fallback(theirs, recheck_of_committed(&gate))
            .unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);
        let refused = gate.hand_off(refused.kept.0, Handoff::Retry).unwrap_err();
        assert_eq!(refused.error, EffectGateError::ForeignGate);

        let refused = gate
            .adopt_fallback(compiled, clean_proof(&gate, SpeculativeRun::Generation))
            .unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::WrongSpeculativeRun {
                run: SpeculativeRun::Generation
            }
        );
        let compiled = refused.kept.0;
        let Ok(Emission::Emit(_)) = gate.emit(&compiled, ExternalEffect::PROCESS_RUN) else {
            panic!("the search's process runs now");
        };
        let refused = gate
            .adopt_fallback(compiled, recheck_of_committed(&gate))
            .unwrap_err();
        assert_eq!(
            refused.error,
            EffectGateError::SearchEffectsEmitted {
                emitted: EffectCount(1)
            }
        );
    }

    #[test]
    fn refusals_explain_themselves() {
        use std::string::ToString;
        assert_eq!(EffectCount(3).to_string(), "3");
        assert_eq!(EffectCount::SATURATED.to_string(), "at least 4294967295");
        assert_eq!(
            ReuseBlockedReason::SkippedExternalEffect {
                skipped: EffectCount(2)
            }
            .to_string(),
            "the speculative run skipped 2 external effects"
        );
        assert_eq!(
            ReuseBlockedReason::ObservedNondeterminism {
                observations: EffectCount(1)
            }
            .to_string(),
            "the speculative run made 1 reads a re-evaluation could see differently"
        );
        assert_eq!(
            EffectGateError::InvalidHandoff {
                from: LiveOwner::Tier0,
                handoff: Handoff::FallbackToInterp
            }
            .to_string(),
            "tier 0 cannot make a fallback to the interpreter"
        );
        assert_eq!(
            EffectGateError::SearchEffectsEmitted {
                emitted: EffectCount::SATURATED
            }
            .to_string(),
            "the search caused at least 4294967295 world effects a restart would repeat"
        );
        assert_eq!(
            EffectGateError::PostconditionInProgress.to_string(),
            "the postcondition is running"
        );
    }

    /// One step a driver of the gate may take
    #[derive(Clone, Copy, Debug)]
    enum Op {
        Grant(FirstOwner),
        Adopt(SpeculativeRun, StartupOutcome, Option<Observation>),
        Promote,
        BeginStartup,
        Startup(EffectEvent),
        Commit(StartupOutcome),
        Report(StartupStatus),
        Emit(ExternalEffect),
        HandOff(Handoff),
        Fallback,
        StaleFallback,
        Finish(RunEnding),
        Replay,
        ReplayEmit(ExternalEffect),
        FinishReplay(ReplayOutcome),
        Postcondition,
        PostEmit(ExternalEffect),
        FinishPost,
        Revoke,
        Publish,
    }

    const OPS: [Op; 39] = [
        Op::Grant(FirstOwner::Tier0),
        Op::Grant(FirstOwner::Compiled),
        Op::Adopt(SpeculativeRun::Tier0, StartupOutcome::Evaluated, None),
        Op::Adopt(
            SpeculativeRun::Tier0,
            StartupOutcome::Evaluated,
            Some(Observation::Nondeterministic),
        ),
        Op::Adopt(SpeculativeRun::Tier0, StartupOutcome::Failed, None),
        Op::Adopt(SpeculativeRun::Generation, StartupOutcome::Evaluated, None),
        Op::Promote,
        Op::BeginStartup,
        Op::Startup(EffectEvent::RegisterWrite),
        Op::Startup(PRINT),
        Op::Startup(WRITE),
        Op::Startup(WORLD_READ),
        Op::Startup(RANDOM),
        Op::Startup(RECORDED),
        Op::Commit(StartupOutcome::Evaluated),
        Op::Commit(StartupOutcome::Failed),
        Op::Report(StartupStatus::Evaluated),
        Op::Report(StartupStatus::Unresolved),
        Op::Emit(ExternalEffect::Print),
        Op::Emit(ExternalEffect::FILE_WRITE),
        Op::Emit(ExternalEffect::PROCESS_RUN),
        Op::HandOff(Handoff::Retry),
        Op::HandOff(Handoff::FallbackToInterp),
        Op::Fallback,
        Op::StaleFallback,
        Op::Finish(RunEnding::Verdict(Finalizers::Follow)),
        Op::Finish(RunEnding::Verdict(Finalizers::Skip)),
        Op::Finish(RunEnding::Unresolved),
        Op::Replay,
        Op::ReplayEmit(ExternalEffect::FILE_WRITE),
        Op::ReplayEmit(ExternalEffect::Print),
        Op::FinishReplay(ReplayOutcome::Kept),
        Op::FinishReplay(ReplayOutcome::CancelsFinalizers),
        Op::Postcondition,
        Op::PostEmit(ExternalEffect::FILE_WRITE),
        Op::PostEmit(ExternalEffect::Print),
        Op::FinishPost,
        Op::Revoke,
        Op::Publish,
    ];

    /// What a reporting engine's startup did in the walk: a recorded read, a print and a write
    const REPORTED: [EffectEvent; 3] = [RECORDED, PRINT, WRITE];

    enum DriverOwner {
        Raw(LiveAuthority),
        Startup(StartupHandle),
        Search(SearchAuthority),
    }

    impl DriverOwner {
        fn release(self) -> LiveAuthority {
            match self {
                Self::Raw(owner) => owner,
                Self::Startup(StartupHandle::Perform(start)) => start.into_authority(),
                Self::Startup(StartupHandle::AlreadyCommitted(replay)) => replay.into_authority(),
                Self::Search(search) => search.into_authority(),
            }
        }
    }

    /// What a driver holds and saw along one sequence, to check the gate's guarantees
    #[derive(Default)]
    struct Driver {
        auth: Option<DriverOwner>,
        pending: Vec<PendingWrite>,
        replay: Option<OrderedReplay>,
        post: Option<PostconditionRun>,
        startup_world_permits: u32,
        committed: Option<StartupRecord>,
        replays: u32,
        postconditions: u32,
        publications: u32,
        follow: bool,
        verdict: bool,
    }

    impl Driver {
        /// Takes `op` on `gate`, returning whether the gate accepted it
        fn step(&mut self, gate: &mut EffectGate, op: Op) -> bool {
            match op {
                Op::Grant(owner) => self.granted(gate.grant_live(owner).ok()),
                Op::Adopt(run, outcome, observation) => {
                    let mut capture = effect_io::Capture::new(gate.speculative_ledger(run));
                    match observation {
                        Some(Observation::Nondeterministic) => {
                            let _clock = capture.authorize_clock();
                        }
                        Some(read) => capture.observe(read),
                        None => {}
                    }
                    capture.print("startup".into());
                    if outcome == StartupOutcome::Evaluated {
                        capture.begin_search();
                        capture.print("search".into());
                    }
                    let Ok((grant, buffer)) = capture.adopt(gate, outcome) else {
                        return false;
                    };
                    match outcome {
                        StartupOutcome::Evaluated => {
                            assert_eq!(buffer.into_lines(), ["startup", "search"])
                        }
                        StartupOutcome::Failed => assert_eq!(buffer.into_lines(), ["startup"]),
                    }
                    self.adopted(gate, grant, outcome)
                }
                Op::Promote => {
                    let ledger = gate.speculative_ledger(SpeculativeRun::Tier0);
                    self.granted(gate.promote_tier0(ledger).ok())
                }
                Op::BeginStartup => {
                    let Some(owner) = self.auth.take() else {
                        return false;
                    };
                    let before = gate.entry;
                    match gate.begin_startup(owner.release()) {
                        Ok(handle) => {
                            assert_eq!(before, EpochEntry::Ready);
                            self.auth = Some(DriverOwner::Startup(handle));
                            true
                        }
                        Err(refused) => {
                            self.auth = Some(DriverOwner::Raw(refused.kept));
                            false
                        }
                    }
                }
                Op::Startup(event) => {
                    let a = match self.auth.as_mut() {
                        Some(DriverOwner::Raw(a)) => a,
                        Some(DriverOwner::Startup(StartupHandle::Perform(start))) => {
                            return match event {
                                EffectEvent::Observe(read) => start.observe(gate, read).is_ok(),
                                EffectEvent::RegisterWrite => start.register_write(gate).is_ok(),
                                EffectEvent::External(ExternalEffect::Print) => {
                                    gate.authorize_print(start).is_ok()
                                }
                                EffectEvent::External(ExternalEffect::World(world)) => {
                                    let issued = match world {
                                        WorldEffect::FileWrite => {
                                            gate.authorize_write(start).is_ok()
                                        }
                                        WorldEffect::ProcessRun => {
                                            gate.authorize_process(start).is_ok()
                                        }
                                    };
                                    self.startup_world_permits += u32::from(issued);
                                    issued
                                }
                            };
                        }
                        Some(DriverOwner::Startup(StartupHandle::AlreadyCommitted(replay)))
                            if event == PRINT =>
                        {
                            let before = gate.search();
                            let _line = replay.authorize_print();
                            assert_eq!(gate.search(), before);
                            return true;
                        }
                        _ => return false,
                    };
                    match gate.record_startup(a, event) {
                        Ok(LiveStartupEffect::External(Emission::Emit(_))) => {
                            assert!(self.committed.is_none(), "startup caused after its commit");
                            self.startup_world_permits += 1;
                            true
                        }
                        Ok(_) => true,
                        Err(_) => false,
                    }
                }
                Op::Commit(outcome) => {
                    if let Some(DriverOwner::Raw(a)) = &self.auth {
                        return gate.commit_startup(a, outcome).is_ok();
                    }
                    if outcome != StartupOutcome::Evaluated
                        || !matches!(self.auth, Some(DriverOwner::Startup(_)))
                    {
                        return false;
                    }
                    let Some(DriverOwner::Startup(handle)) = self.auth.take() else {
                        unreachable!()
                    };
                    let search = match handle {
                        StartupHandle::Perform(start) => start.commit_startup(gate).unwrap(),
                        StartupHandle::AlreadyCommitted(replay) => {
                            replay.finish_startup_replay(gate).unwrap()
                        }
                    };
                    self.auth = Some(DriverOwner::Search(search));
                    true
                }
                Op::Report(status) => {
                    let owner = match self.auth.take() {
                        Some(DriverOwner::Startup(StartupHandle::Perform(start)))
                            if status == StartupStatus::Evaluated =>
                        {
                            match start.report_startup(gate, &REPORTED) {
                                Ok(search) => DriverOwner::Search(search),
                                Err(refused) => {
                                    self.auth = Some(DriverOwner::Startup(StartupHandle::Perform(
                                        refused.kept,
                                    )));
                                    return false;
                                }
                            }
                        }
                        Some(DriverOwner::Raw(a))
                            if gate.report_startup(&a, &REPORTED, status).is_ok() =>
                        {
                            DriverOwner::Raw(a)
                        }
                        other => {
                            self.auth = other;
                            return false;
                        }
                    };
                    self.auth = Some(owner);
                    self.startup_world_permits += 1;
                    true
                }
                Op::Emit(effect) => {
                    let ok = match &self.auth {
                        Some(DriverOwner::Startup(StartupHandle::AlreadyCommitted(replay))) => {
                            assert_eq!(
                                gate.emit(&replay.0, effect),
                                Err(EffectGateError::StartupInProgress)
                            );
                            false
                        }
                        Some(DriverOwner::Raw(a)) => gate.emit(a, effect).is_ok(),
                        Some(DriverOwner::Search(search)) => match effect {
                            ExternalEffect::Print => gate.authorize_print(search).is_ok(),
                            ExternalEffect::PROCESS_RUN => gate.authorize_process(search).is_ok(),
                            ExternalEffect::FILE_WRITE => {
                                let Ok(ticket) = search.reserve_write(gate) else {
                                    return false;
                                };
                                self.pending.push(ticket);
                                true
                            }
                        },
                        _ => false,
                    };
                    if ok {
                        assert_eq!(committed_record(gate).status, StartupStatus::Evaluated);
                    }
                    ok
                }
                Op::HandOff(handoff) => {
                    let Some(a) = self.auth.take().map(DriverOwner::release) else {
                        return false;
                    };
                    match gate.hand_off(a, handoff) {
                        Ok(grant) => self.granted(Some(grant)),
                        Err(refused) => {
                            self.auth = Some(DriverOwner::Raw(refused.kept));
                            false
                        }
                    }
                }
                Op::Fallback => {
                    let Some(a) = self.auth.take().map(DriverOwner::release) else {
                        return false;
                    };
                    let mut recheck =
                        effect_io::Capture::new(gate.speculative_ledger(SpeculativeRun::Recheck));
                    if let StartupPhase::Committed(record) = gate.startup() {
                        for _ in 0..record.summary.file_writes().get() {
                            recheck.withhold_committed(WorldEffect::FileWrite);
                        }
                        for _ in 0..record.summary.process_runs().get() {
                            recheck.withhold_committed(WorldEffect::ProcessRun);
                        }
                    }
                    match recheck.adopt_fallback(gate, a, StartupOutcome::Evaluated) {
                        Ok((grant, buffer)) => {
                            assert!(buffer.into_lines().is_empty());
                            self.adopted(gate, grant, StartupOutcome::Evaluated)
                        }
                        Err((owner, _)) => {
                            self.auth = Some(DriverOwner::Raw(owner));
                            false
                        }
                    }
                }
                Op::StaleFallback => {
                    // a recheck that read the world before withholding what startup changed
                    // in it never becomes a proof
                    let mut recheck = gate.speculative_ledger(SpeculativeRun::Recheck);
                    recheck.record(WORLD_READ);
                    recheck.withhold_committed(WorldEffect::FileWrite);
                    let reused = can_reuse_speculative(recheck.complete(StartupOutcome::Evaluated));
                    assert!(reused.is_err(), "a stale recheck was reusable");
                    false
                }
                Op::Finish(ending) => {
                    let Some(a) = self.auth.take().map(DriverOwner::release) else {
                        return false;
                    };
                    let result = gate.finish(a, ending);
                    if gate.entry == EpochEntry::Entered && matches!(ending, RunEnding::Verdict(_))
                    {
                        assert_eq!(
                            result.as_ref().unwrap_err().error,
                            EffectGateError::StartupInProgress
                        );
                    }
                    match result {
                        Ok(()) => {
                            self.follow = ending == RunEnding::Verdict(Finalizers::Follow);
                            self.verdict = ending != RunEnding::Unresolved;
                            true
                        }
                        Err(refused) => {
                            self.auth = Some(DriverOwner::Raw(refused.kept));
                            false
                        }
                    }
                }
                Op::Replay => match gate.ordered_replay() {
                    Ok(replay) => {
                        assert_eq!(self.postconditions, 0, "replay after the postcondition");
                        self.replays += 1;
                        self.replay = Some(replay);
                        true
                    }
                    Err(_) => false,
                },
                Op::ReplayEmit(effect) => {
                    let Some(replay) = self.replay.as_mut() else {
                        return false;
                    };
                    match effect {
                        ExternalEffect::FILE_WRITE => {
                            let Ok(ticket) = replay.authorize_write() else {
                                return false;
                            };
                            self.pending.push(ticket);
                        }
                        ExternalEffect::Print => {
                            let _line = replay.authorize_print();
                        }
                        ExternalEffect::PROCESS_RUN => return replay.authorize_process().is_ok(),
                    }
                    true
                }
                Op::FinishReplay(outcome) => {
                    let Some(replay) = self.replay.take() else {
                        return false;
                    };
                    match gate.finish_replay(replay, outcome) {
                        Ok(()) => {
                            if outcome == ReplayOutcome::CancelsFinalizers {
                                self.follow = false;
                            }
                            true
                        }
                        Err(refused) => {
                            self.replay = Some(refused.kept);
                            false
                        }
                    }
                }
                Op::Postcondition => match gate.run_postcondition() {
                    Ok(post) => {
                        assert!(self.follow, "postcondition without finalizers");
                        assert!(self.replay.is_none(), "postcondition during the replay");
                        self.postconditions += 1;
                        self.post = Some(post);
                        true
                    }
                    Err(_) => false,
                },
                Op::PostEmit(effect) => {
                    let Some(post) = self.post.as_mut() else {
                        return false;
                    };
                    match effect {
                        ExternalEffect::FILE_WRITE => {
                            self.pending.push(post.authorize_write().unwrap())
                        }
                        ExternalEffect::Print => {
                            let _line = post.authorize_print();
                        }
                        ExternalEffect::PROCESS_RUN => return post.authorize_process().is_ok(),
                    }
                    true
                }
                Op::FinishPost => {
                    let Some(post) = self.post.take() else {
                        return false;
                    };
                    match gate.finish_postcondition(post) {
                        Ok(()) => true,
                        Err(refused) => {
                            self.post = Some(refused.kept);
                            false
                        }
                    }
                }
                Op::Revoke => {
                    let ok = gate.revoke_verdict().is_ok();
                    if ok {
                        assert!(self.verdict, "revoked a verdict nobody reached");
                        self.verdict = false;
                    }
                    ok
                }
                Op::Publish => {
                    let Ok(batch) = gate.verify_writes(&self.pending) else {
                        return false;
                    };
                    let mut released = 0;
                    let _output = batch
                        .commit(|_, _| {
                            released += 1;
                            Ok::<_, ()>(())
                        })
                        .unwrap();
                    assert_eq!(released, self.pending.len());
                    self.pending.clear();
                    assert!(matches!(gate.live(), LiveExecutionPhase::Published { .. }));
                    assert!(self.verdict, "output published with no standing verdict");
                    assert!(self.replay.is_none(), "output published during the replay");
                    assert!(
                        self.post.is_none(),
                        "output published during the postcondition"
                    );
                    self.publications += 1;
                    true
                }
            }
        }

        fn adopted(
            &mut self,
            gate: &mut EffectGate,
            grant: LiveGrant,
            outcome: StartupOutcome,
        ) -> bool {
            assert!(self.auth.is_none());
            assert_eq!(gate.entry, EpochEntry::Adopted);
            self.auth = Some(match outcome {
                StartupOutcome::Evaluated => {
                    DriverOwner::Search(gate.resume_adopted(grant.authority).unwrap())
                }
                StartupOutcome::Failed => DriverOwner::Raw(grant.authority),
            });
            true
        }

        fn granted(&mut self, grant: Option<LiveGrant>) -> bool {
            let Some(grant) = grant else { return false };
            assert!(self.auth.is_none(), "a second owner was granted");
            self.auth = Some(DriverOwner::Raw(grant.authority));
            true
        }

        /// The guarantees that hold after every step
        fn check(&mut self, gate: &EffectGate, ops: &[Op]) {
            assert_eq!(
                self.auth.is_some(),
                matches!(gate.live(), LiveExecutionPhase::Running { .. }),
                "{ops:?}"
            );
            assert_eq!(
                self.replay.is_some(),
                matches!(gate.live(), LiveExecutionPhase::Replaying { .. }),
                "{ops:?}"
            );
            assert_eq!(
                self.post.is_some(),
                matches!(gate.live(), LiveExecutionPhase::Finalizing { .. }),
                "{ops:?}"
            );
            assert!(
                self.replays <= 1 && self.postconditions <= 1 && self.publications <= 1,
                "{ops:?}"
            );
            match self.auth {
                Some(DriverOwner::Startup(_)) => assert_eq!(gate.entry, EpochEntry::Entered),
                Some(DriverOwner::Search(_)) => assert_eq!(gate.entry, EpochEntry::Complete),
                Some(DriverOwner::Raw(_)) | None => {}
            }
            if self.publications > 0 {
                assert!(self.pending.is_empty());
            }
            // a committed startup never changes, and every startup world effect permitted
            // is in it
            match (gate.startup(), self.committed) {
                (StartupPhase::Committed(now), Some(before)) => assert_eq!(now, before, "{ops:?}"),
                (StartupPhase::Committed(now), None) => {
                    assert_eq!(
                        now.summary.world_effects().get(),
                        self.startup_world_permits,
                        "{ops:?}"
                    );
                    self.committed = Some(now);
                }
                (StartupPhase::Pending | StartupPhase::InProgress(_), Some(_)) => {
                    panic!("a committed startup was reopened: {ops:?}")
                }
                (StartupPhase::InProgress(now), None) => {
                    assert_eq!(
                        now.world_effects().get(),
                        self.startup_world_permits,
                        "{ops:?}"
                    );
                }
                (StartupPhase::Pending, None) => {
                    // only a startup that caused no world effect starts over
                    assert_eq!(self.startup_world_permits, 0, "{ops:?}");
                }
            }
            if gate.after_search() == AfterSearch::Reevaluates
                && let StartupPhase::InProgress(summary)
                | StartupPhase::Committed(StartupRecord { summary, .. }) = gate.startup()
            {
                assert!(summary.divergent_reads().is_zero(), "{ops:?}");
            }
            // a stopped run, or one whose verdict was revoked, never publishes
            if let LiveExecutionPhase::Stopped { .. } = gate.live() {
                assert!(!self.verdict && self.publications == 0, "{ops:?}");
            }
        }
    }

    /// Runs `ops` against a fresh gate, checking the guarantees after every step, and
    /// returns whether the gate accepted the last step
    fn drive(after: AfterSearch, ops: &[Op]) -> bool {
        let mut gate = EffectGate::new(after).unwrap();
        let mut driver = Driver::default();
        let mut accepted = true;
        for &op in ops {
            let before = (
                gate.startup(),
                gate.live(),
                gate.search(),
                gate.last_epoch,
                gate.entry,
            );
            accepted = driver.step(&mut gate, op);
            if !accepted {
                let after = (
                    gate.startup(),
                    gate.live(),
                    gate.search(),
                    gate.last_epoch,
                    gate.entry,
                );
                assert_eq!(before, after, "a refused step changed the gate: {ops:?}");
            }
            driver.check(&gate, ops);
        }
        accepted
    }

    #[test]
    fn every_sequence_of_accepted_steps_keeps_the_gate_guarantees() {
        // a refused step leaves the gate as it was, so only accepted ones are extended
        fn walk(after: AfterSearch, ops: &mut Vec<Op>, depth: usize, seen: &mut u64) {
            *seen += 1;
            if !drive(after, ops) || depth == 0 {
                return;
            }
            for op in OPS {
                ops.push(op);
                walk(after, ops, depth - 1, seen);
                ops.pop();
            }
        }
        for after in [
            AfterSearch::Nothing,
            AfterSearch::ExplainOnError,
            AfterSearch::Reevaluates,
        ] {
            let mut seen = 0;
            walk(after, &mut Vec::new(), 7, &mut seen);
            // seven steps reach a grant, startup's commit, the verdict, the postcondition and
            // its end, then revoking or publishing, over millions of orderings
            assert!(seen > 1_000_000, "{after:?} walked only {seen} sequences");
        }
    }
}
