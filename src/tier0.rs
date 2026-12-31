//! Tier 0 beside the compiled CPU pipeline: an effect-free run of the interpreter that may
//! answer a cold default check before the native code is ready
//!
//! A check whose CPU engine is `auto` (alone with `--cpu`, or behind the GPU) starts a probe
//! ([`Probe`]) as the check begins, unless `WARPSPEC_TIER0` turns tier 0 off. The probe runs
//! with no effects: a print, a register write, a read of the host, a random draw, a file write
//! or a process each costs it its answer. The check has one effect gate ([`CheckEffects`]),
//! which issues the probe's ledger and grants the check's own machine its effects. The check
//! adopts an answer only through it, while the machine has made no effect:
//!
//! - during GPU or cold CPU compilation via [`CompileWatch`]
//! - cold, after the probe's head start from the check's beginning once compilation found no
//!   cached image
//! - before GPU kernel build/launch or compiled CPU search starts
//! - where the compiled pipeline declines the spec or hits the automatic compile ceiling,
//!   after waiting for the probe
//!
//! The probe and the check's own run each load the spec, and each keeps the exact text it
//! loaded ([`SourceDeps`]: the spec, the cfg, each module they reach and each path it found
//! absent). The probe's finding stands only where the two are equal, whatever the files hold
//! by then. A probe that met an evaluation error TLC may
//! raise later or not at all ([`Stop::MaybeEval`]) stops the check, which never accepts a
//! compiled pass in its place
//!
//! A warm check whose code cache already holds the model's `.wscode` image gives the probe up
//! before compilation starts and runs the cached image directly (or on a usable GPU), as do
//! `--cpu-backend jit` and `rustc`, which start no probe; `--cpu-backend interp` runs the
//! interpreter alone. Only a plain breadth-first check starts one: `--continue`, `--dfid`,
//! random walks, checkpoints, dumps, coverage, user-requested compile budgets (`--max-temps`,
//! `--max-code-mb`) and the storage only a compiled search has (`--compact`, `--spill`,
//! `--frontier`) do not. A probe that stopped otherwise, was given up or refused an effect
//! leaves no part of an answer, so a stopped report never carries one
//!
//! Both `--cpu` and default automatic mode race the probe beside model compilation with no
//! state or time limit unless `WARPSPEC_TIER0_RACE=off`, `WARPSPEC_TIER0_MAX_STATES` or
//! `WARPSPEC_TIER0_MAX_MS` asks for a bounded cold check. The probe is given up as GPU kernel
//! build and launch or a compiled CPU search starts

use std::cell::RefCell;
use std::ffi::OsString;
use std::ops::ControlFlow;
use std::sync::Arc;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, TryRecvError};
use std::time::{Duration, Instant};

use warpspec_abi::ProbeLedger;
use warpspec_gen::pipeline::control::{CompileControl, Halt};
use warpspec_interp::{
    Cancel, Limits, MemoryLimit, NoEffects, ProbeAnswer, ProbeFailure, RunConfig, SourceDeps, Stop,
};

use crate::dispatch::{CheckEffects, Path};
use crate::report::{self, Completion, Outrun};
use crate::request::{Backend, Cpu, Request};
use crate::runner::runtime::Probe;

/// The variable that turns tier 0 off (`off`, `0`, `false` or `no`)
pub(crate) const ENV: &str = "WARPSPEC_TIER0";
/// The most distinct states a bounded probe keeps
pub(crate) const ENV_MAX_STATES: &str = "WARPSPEC_TIER0_MAX_STATES";
/// The probe's head start in milliseconds, and how long a bounded probe searches
pub(crate) const ENV_MAX_MS: &str = "WARPSPEC_TIER0_MAX_MS";
/// Whether an automatic probe races the native build with no limit: `on` or `off`. Unset, it
/// races unless [`ENV_MAX_STATES`] or [`ENV_MAX_MS`] asks for a bounded cold check
pub(crate) const ENV_RACE: &str = "WARPSPEC_TIER0_RACE";
/// Optional opt-in compile-time ceiling in milliseconds for automatic model compilation while
/// the probe is still running; unset, `0`, `off`, `none`, `false`, `no` or `unlimited` leaves
/// compilation unbounded
pub(crate) const ENV_COMPILE_MAX_MS: &str = "WARPSPEC_COMPILE_MAX_MS";

/// A cold Cranelift check spends roughly 25 to 270 ms compiling before it searches, so a
/// 25 ms head start lets small specs finish on tier 0 while bounding the wait on fast JIT
/// workloads. The interpreter holds about 1 KB a distinct state, so the state limit also
/// caps a bounded probe's memory near 25 MB
const MAX_STATES: u64 = 25_000;
const MAX_MS: u64 = 25;

/// The optional opt-in compile-time ceiling read from [`ENV_COMPILE_MAX_MS`], returning `None`
/// (unbounded) by default or when disabled with `0`, `off`, `none`, `false`, `no` or `unlimited`
pub(crate) fn compile_ceiling(env: &impl Fn(&str) -> Option<OsString>) -> Option<Duration> {
    let raw = env(ENV_COMPILE_MAX_MS).and_then(|v| v.into_string().ok())?;
    let trimmed = raw.trim();
    if trimmed.is_empty()
        || matches!(
            trimmed.to_ascii_lowercase().as_str(),
            "0" | "off" | "none" | "false" | "no" | "unlimited"
        )
    {
        return None;
    }
    match trimmed.parse::<u64>() {
        Ok(0) | Err(_) => None,
        Ok(ms) => Some(Duration::from_millis(ms)),
    }
}

/// How far a probe may search before the check stops waiting for it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Reach {
    /// Unbounded, beside a native build the check alone gives it up for
    Race,
    /// A cold check that stops itself past its state or time limit
    Bounded { states: u64, elapsed: Duration },
}

/// What tier 0 does for a check, read once from its backend and the environment
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Plan {
    head_start: Duration,
    reach: Reach,
}

impl Plan {
    /// The plan for `backend` under the variables `env` reads, none where no probe runs
    fn of(backend: Backend, env: &impl Fn(&str) -> Option<OsString>) -> Option<Self> {
        let text = |key| env(key).and_then(|v| v.into_string().ok());
        let off = text(ENV).is_some_and(|v| {
            matches!(
                v.trim().to_ascii_lowercase().as_str(),
                "off" | "0" | "false" | "no"
            )
        });
        // only an automatic choice of CPU engine may hand the check to tier 0
        match backend {
            Backend::Cpu(Cpu::Auto) | Backend::Automatic { cpu: Cpu::Auto, .. } => {}
            Backend::Cpu(Cpu::Jit | Cpu::Rustc | Cpu::Interp)
            | Backend::Automatic {
                cpu: Cpu::Jit | Cpu::Rustc | Cpu::Interp,
                ..
            }
            | Backend::Gpu { .. } => return None,
        }
        if off {
            return None;
        }
        let number = |key| text(key).and_then(|v| v.trim().parse::<u64>().ok());
        let (states, ms) = (number(ENV_MAX_STATES), number(ENV_MAX_MS));
        let race = match text(ENV_RACE).as_deref().map(str::trim) {
            Some("on") => true,
            Some("off") => false,
            _ => states.is_none() && ms.is_none(),
        };
        let head_start = Duration::from_millis(ms.unwrap_or(MAX_MS));
        let reach = if race {
            Reach::Race
        } else {
            Reach::Bounded {
                states: states.unwrap_or(MAX_STATES),
                elapsed: head_start,
            }
        };
        Some(Self { head_start, reach })
    }
}

/// The memory an interpreter search may hold: under the process's address-space limit and
/// `share` of the memory available as it starts, so a search too large for either stops with
/// a report rather than abort or swap
fn memory_limit(share: (u64, u64)) -> MemoryLimit {
    MemoryLimit {
        address_space: MemoryLimit::process().address_space,
        resident_growth: warpspec_store::memory::available().map(|a| a / share.1 * share.0),
    }
}

/// The limits of the check's own interpreter run, which searches for `--cpu-backend interp`
/// and wherever the compiled pipeline declines the spec
pub(crate) fn search_limits() -> Limits {
    Limits {
        memory: memory_limit((3, 4)),
        ..Limits::default()
    }
}

/// Keeps every thread's allocations in the one heap glibc's `malloc` starts with when the
/// process has an address-space limit: a thread's first allocation otherwise reserves a heap
/// of 64 MiB of address space for it, and where the limit leaves no room for that, glibc maps
/// each of the thread's allocations as a page of its own, so the interpreter's threads fill
/// the limit before its memory gate measures anything
pub(crate) fn one_heap_under_an_address_limit() {
    #[cfg(all(target_os = "linux", target_env = "gnu"))]
    if MemoryLimit::process().address_space.is_some() {
        // SAFETY: mallopt sets one of malloc's tunables, under malloc's own lock
        unsafe { libc::mallopt(libc::M_ARENA_MAX, 1) };
    }
}

/// A probe still running for this check. Dropping it gives the probe up
struct Running {
    cancel: Cancel,
    started: Instant,
    head_start: Duration,
    answer: Receiver<Result<Probe, ProbeFailure>>,
}

impl Drop for Running {
    fn drop(&mut self) {
        self.cancel.cancel();
    }
}

/// What a probe that ended found for the check
enum Found {
    /// A complete, effect-free answer
    Answer(Box<Probe>),
    /// An evaluation error TLC may raise where the compiled search would pass, so the check
    /// stops rather than answer, for the sources it loaded
    Dispute(Stop, Option<Arc<SourceDeps>>),
}

impl Found {
    /// What `result` finds, none where it leaves the check to its compiled pipeline or its own
    /// run
    #[cfg(test)]
    fn of(result: Result<Probe, ProbeFailure>) -> Option<Self> {
        match result {
            Ok(probe) => Some(Self::Answer(Box::new(probe))),
            Err(ProbeFailure::Reuse(_) | ProbeFailure::Cancelled) => None,
            Err(ProbeFailure::Stopped { stop, sources }) => Self::of_stop(stop, sources),
        }
    }

    /// What the probe loaded, none where it stopped before it had loaded the spec
    fn sources(&self) -> Option<&Arc<SourceDeps>> {
        match self {
            Self::Answer(probe) => Some(probe.sources()),
            Self::Dispute(_, sources) => sources.as_ref(),
        }
    }

    fn of_stop(stop: Stop, sources: Option<Arc<SourceDeps>>) -> Option<Self> {
        match stop {
            stop @ Stop::MaybeEval(_) => Some(Self::Dispute(stop, sources)),
            // what startup warned of before it stopped says nothing of why
            Stop::Startup { stop, .. } => Self::of_stop(*stop, sources),
            // past a limit of its own, or short of what the interpreter evaluates, the probe
            // knows nothing of TLC's answer, which the compiled pipeline or the check's own
            // run gives; a full `--slots` table fills the compiled checker's at the same state
            Stop::Limit(_) | Stop::Memory(_) | Stop::Unsupported(_) | Stop::TableFull(_) => None,
            // a probe that broke found nothing; an answer the compiled pipeline gives is
            // verified apart from it, and the check's own run meets the same fault itself
            Stop::Fault(_) => None,
            // the check's own startup, which ran on the same input, reports these
            Stop::InvariantLevel { .. }
            | Stop::Tautology
            | Stop::Spec(_)
            | Stop::NumberTooBig { .. }
            | Stop::OversizedCfgSet(_)
            | Stop::Config(_)
            | Stop::ConfigFile(..)
            | Stop::MissingNext
            | Stop::ConstantCheck { .. } => None,
        }
    }
}

/// How a probe that ended with `why` left the check to its compiled pipeline
fn outrun(why: &ProbeFailure) -> Outrun {
    fn limit(stop: &Stop) -> bool {
        match stop {
            Stop::Limit(_) | Stop::Memory(_) | Stop::TableFull(_) => true,
            Stop::Startup { stop, .. } => limit(stop),
            Stop::Unsupported(_)
            | Stop::MaybeEval(_)
            | Stop::Fault(_)
            | Stop::InvariantLevel { .. }
            | Stop::Tautology
            | Stop::Spec(_)
            | Stop::NumberTooBig { .. }
            | Stop::OversizedCfgSet(_)
            | Stop::Config(_)
            | Stop::ConfigFile(..)
            | Stop::MissingNext
            | Stop::ConstantCheck { .. } => false,
        }
    }
    match why {
        ProbeFailure::Reuse(why) => {
            Outrun::Declined(format!("the check needs what a probe may not do: {why:?}"))
        }
        ProbeFailure::Cancelled => Outrun::Promoted("the check gave the probe up".into()),
        ProbeFailure::Stopped { stop, .. } if limit(stop) => {
            Outrun::Promoted(stop.message().into())
        }
        ProbeFailure::Stopped { stop, .. } => Outrun::Declined(stop.message().into()),
    }
}

/// How a tier-0 probe's lifecycle ended
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Ended {
    /// The check adopted the probe's complete, effect-free answer
    Answered,
    /// The probe met an evaluation error TLC may raise where a compiled pass would stand
    Disputed,
    /// The check gave the probe up before it answered
    GivenUp,
    /// The probe needed an effect or the check's own machine already owned the effect gate
    HadEffects,
    /// The probe loaded other sources than the check's own run
    SourcesChanged,
    /// The probe hit a limit, memory cap, unsupported construct, fault or ended without an answer
    OutOfReach,
}

/// The lifecycle of a check's tier-0 probe
enum State {
    /// No probe runs beside this check
    Idle,
    /// The probe is running on its background thread
    Running {
        probe: Box<Running>,
        /// What the check's own run loaded, which the probe must have loaded too
        sources: Arc<SourceDeps>,
    },
    /// The probe ended and will not be polled again
    Ended(Ended),
}

/// Tier 0's probe for one check while the check's own run starts up. No answer can be taken
/// until that run has loaded its sources ([`Starting::beside`])
pub(crate) struct Starting {
    effects: Arc<CheckEffects>,
    probe: Option<Box<Running>>,
}

impl Starting {
    /// The race beside the check's own run, which loaded `sources`
    pub(crate) fn beside(self, sources: &Arc<SourceDeps>) -> Race {
        let mut race = Race::without_probe(&self.effects);
        if let Some(probe) = self.probe {
            race.state = State::Running {
                probe,
                sources: Arc::clone(sources),
            };
        }
        race
    }
}

/// Tier 0's probe for one check, from the end of the check's own startup until the check adopts
/// its answer through the check's one effect gate or gives it up. Dropping the race gives the
/// probe up
pub(crate) struct Race {
    effects: Arc<CheckEffects>,
    state: State,
}

/// What a check does after automatic compilation stopped on an explicit
/// `WARPSPEC_COMPILE_MAX_MS` ceiling and waited for the running tier-0 probe to finish
pub(crate) enum DeadlineOutcome {
    /// The probe produced a complete answer or a dispute that decides the check
    Settled(Box<Settled>),
    /// The probe could not be adopted because of effects or changed sources, so the check's
    /// own interpreter run answers with the deadline fallback reason
    FallbackToInterp,
    /// The probe stopped out of reach (state/time/memory limit, unsupported construct, fault,
    /// or already ended), so retry CPU compilation with no deadline and no probe
    RetryCompiled,
}

impl Race {
    /// The probe of `r` where `eligible` says the interpreter can answer it and its backend
    /// lets tier 0, started after the check's options are final and before the check's own run,
    /// which performs its effects through `effects`, loads the spec
    pub(crate) fn begin(r: &Request, eligible: bool, effects: &Arc<CheckEffects>) -> Starting {
        let probe = eligible
            .then(|| Plan::of(r.backend, &|key| std::env::var_os(key)))
            .flatten()
            .and_then(|plan| Running::start(effects.probe_ledger(), r, plan))
            .map(Box::new);
        Starting {
            effects: Arc::clone(effects),
            probe,
        }
    }

    /// The race of a check no probe runs beside, which every step leaves to the check
    pub(crate) fn without_probe(effects: &Arc<CheckEffects>) -> Self {
        Self {
            effects: Arc::clone(effects),
            state: State::Idle,
        }
    }

    /// The running probe if the race is still active
    fn running(&self) -> Option<&Running> {
        match &self.state {
            State::Running { probe, .. } => Some(probe),
            State::Idle
            | State::Ended(
                Ended::Answered
                | Ended::Disputed
                | Ended::GivenUp
                | Ended::HadEffects
                | Ended::SourcesChanged
                | Ended::OutOfReach,
            ) => None,
        }
    }

    /// Whether the probe is still running
    pub(crate) fn is_running(&self) -> bool {
        self.running().is_some()
    }

    #[cfg(test)]
    fn ended(&self) -> Option<Ended> {
        match self.state {
            State::Ended(ended) => Some(ended),
            State::Idle | State::Running { .. } => None,
        }
    }

    /// Transitions a running probe into `State::Ended(next)` and returns its handle, with the
    /// sources the check's own run loaded
    fn take_running(&mut self, next: Ended) -> Option<(Box<Running>, Arc<SourceDeps>)> {
        if !self.is_running() {
            return None;
        }
        match std::mem::replace(&mut self.state, State::Ended(next)) {
            State::Running { probe, sources } => Some((probe, sources)),
            State::Idle
            | State::Ended(
                Ended::Answered
                | Ended::Disputed
                | Ended::GivenUp
                | Ended::HadEffects
                | Ended::SourcesChanged
                | Ended::OutOfReach,
            ) => unreachable!("checked by is_running"),
        }
    }

    /// Checks non-blockingly whether the probe has finished and decided the check, running every
    /// adoption check before returning `Some`. A probe that ended without deciding the check
    /// records its [`Ended`] state and returns `None` so compilation keeps running
    pub(crate) fn look(&mut self, path: Path, output: &mut report::Output) -> Option<Settled> {
        let running = self.running()?;
        match running.answer.try_recv() {
            Ok(result) => self.settle(result, path, output),
            Err(TryRecvError::Empty) => None,
            Err(TryRecvError::Disconnected) => self.lost(output),
        }
    }

    /// The cache holds no image: what the probe found if it ends within its head start,
    /// counted from the check's beginning
    pub(crate) fn cold(&mut self, output: &mut report::Output) -> Option<Settled> {
        let running = self.running()?;
        let left = running.head_start.saturating_sub(running.started.elapsed());
        let result = match running.answer.recv_timeout(left) {
            Ok(result) => result,
            // still running past its head start, it races the native build
            Err(RecvTimeoutError::Timeout) => return None,
            Err(RecvTimeoutError::Disconnected) => return self.lost(output),
        };
        self.settle(result, Path::Interpreter, output)
    }

    /// The native code is built: what the probe found if it already ended, else the probe is
    /// given up before the compiled search starts
    pub(crate) fn before_search(&mut self, output: &mut report::Output) -> Option<Settled> {
        if let Some(settled) = self.look(Path::Interpreter, output) {
            return Some(settled);
        }
        self.promote(output);
        None
    }

    /// The interpreter answers in the compiled pipeline's place for `reason`: what
    /// the probe found once it ends, none where it found nothing. A check that shows progress
    /// waits no longer than its first report takes, since only its own run gives counts
    pub(crate) fn fallback(
        &mut self,
        reason: &report::Fallback,
        output: &mut report::Output,
    ) -> Option<Settled> {
        let running = self.running()?;
        let ended = match output.first_report() {
            Some(first) => running.answer.recv_timeout(first),
            None => (running.answer.recv()).map_err(|_| RecvTimeoutError::Disconnected),
        };
        match ended {
            Ok(result) => self.settle(result, Path::Fallback(reason.clone()), output),
            Err(RecvTimeoutError::Timeout) => {
                self.give_up();
                None
            }
            Err(RecvTimeoutError::Disconnected) => self.lost(output),
        }
    }

    /// Automatic compilation exceeded an explicit `WARPSPEC_COMPILE_MAX_MS` ceiling for `reason`
    /// while the probe was still running: wait for the already-running probe to finish without
    /// cancelling it at the first progress report, and classify the outcome
    pub(crate) fn wait_after_deadline(
        &mut self,
        reason: &report::Fallback,
        output: &mut report::Output,
    ) -> DeadlineOutcome {
        let Some(running) = self.running() else {
            return DeadlineOutcome::RetryCompiled;
        };
        let settled = match running.answer.recv() {
            Ok(result) => self.settle(result, Path::Fallback(reason.clone()), output),
            Err(_) => self.lost(output),
        };
        if let Some(settled) = settled {
            return DeadlineOutcome::Settled(Box::new(settled));
        }
        match self.state {
            State::Ended(Ended::HadEffects | Ended::SourcesChanged) => {
                DeadlineOutcome::FallbackToInterp
            }
            State::Ended(
                Ended::OutOfReach | Ended::GivenUp | Ended::Answered | Ended::Disputed,
            )
            | State::Idle
            | State::Running { .. } => DeadlineOutcome::RetryCompiled,
        }
    }

    /// The check's result where `result` decides it, on the input the check's own run read:
    /// the probe's answer adopted through the check's gate, or the stop a dispute leaves. Any
    /// other result ends the race with no part of an answer
    fn settle(
        &mut self,
        result: Result<Probe, ProbeFailure>,
        path: Path,
        output: &mut report::Output,
    ) -> Option<Settled> {
        let (probe, sources) = self.take_running(Ended::OutOfReach)?;
        let started = probe.started;
        // stands unless the check adopts the probe's answer
        output.outrun(
            match &result {
                Ok(_) => Outrun::Declined("the check could not adopt the probe's answer".into()),
                Err(why) => outrun(why),
            },
            started,
        );
        let found = match result {
            Ok(probe) => Found::Answer(Box::new(probe)),
            Err(ProbeFailure::Reuse(_)) => {
                self.state = State::Ended(Ended::HadEffects);
                return None;
            }
            Err(ProbeFailure::Cancelled) => {
                self.state = State::Ended(Ended::GivenUp);
                return None;
            }
            Err(ProbeFailure::Stopped { stop, sources }) => match Found::of_stop(stop, sources) {
                Some(found) => found,
                None => {
                    self.state = State::Ended(Ended::OutOfReach);
                    return None;
                }
            },
        };
        // the probe loaded the spec apart from the check's own run, so its finding stands only
        // where both loaded the same text
        if found.sources() != Some(&sources) {
            self.state = State::Ended(Ended::SourcesChanged);
            return None;
        }
        match found {
            Found::Dispute(stop, _) => {
                self.state = State::Ended(Ended::Disputed);
                Some(Err(stop))
            }
            Found::Answer(probe) => {
                let Ok(answer) = self.effects.adopt(*probe) else {
                    self.state = State::Ended(Ended::HadEffects);
                    return None;
                };
                self.state = State::Ended(Ended::Answered);
                output.adopt_at(path, started);
                Some(Ok(match answer {
                    ProbeAnswer::Settled(done) => Completion::settled(*done),
                    ProbeAnswer::Finished(done) => Completion::finished(*done),
                }))
            }
        }
    }

    /// The probe's thread ended without an answer
    fn lost(&mut self, output: &mut report::Output) -> Option<Settled> {
        let (running, _) = self.take_running(Ended::OutOfReach)?;
        let why = "the probe ended without an answer".into();
        output.outrun(Outrun::Declined(why), running.started);
        None
    }

    /// Gives the probe up as the search that answers the check starts, compiled or on a GPU
    pub(crate) fn promote(&mut self, output: &mut report::Output) {
        if let Some((running, _)) = self.take_running(Ended::GivenUp) {
            let why = "still searching when the compiled model was ready".into();
            output.outrun(Outrun::Promoted(why), running.started);
        }
    }

    /// Gives up a probe the check has no use for, whatever it would find
    pub(crate) fn give_up(&mut self) {
        self.take_running(Ended::GivenUp);
    }
}

/// Watches a running tier-0 probe and optional compile deadline while the compiler pipeline
/// works, stopping compilation as soon as the probe decides the check or the deadline runs out
/// while the probe is still running
pub(crate) struct CompileWatch<'a> {
    race: RefCell<&'a mut Race>,
    output: RefCell<&'a mut report::Output>,
    path: Path,
    settled: RefCell<Option<Settled>>,
    deadline: Option<Instant>,
}

impl<'a> CompileWatch<'a> {
    pub(crate) fn new(
        race: &'a mut Race,
        output: &'a mut report::Output,
        path: Path,
        deadline: Option<Instant>,
    ) -> Self {
        Self {
            race: RefCell::new(race),
            output: RefCell::new(output),
            path,
            settled: RefCell::new(None),
            deadline,
        }
    }

    /// Extracts the settled tier-0 result if compilation was halted by [`Halt::Answered`]
    pub(crate) fn into_settled(self) -> Option<Settled> {
        self.settled.into_inner()
    }
}

impl CompileControl for CompileWatch<'_> {
    fn poll(&self) -> ControlFlow<Halt> {
        if self.settled.borrow().is_some() {
            return ControlFlow::Break(Halt::Answered);
        }
        let mut race = self.race.borrow_mut();
        let mut output = self.output.borrow_mut();
        if let Some(settled) = race.look(self.path.clone(), &mut output) {
            *self.settled.borrow_mut() = Some(settled);
            return ControlFlow::Break(Halt::Answered);
        }
        if let Some(deadline) = self.deadline
            && race.is_running()
            && Instant::now() >= deadline
        {
            return ControlFlow::Break(Halt::Deadline);
        }
        ControlFlow::Continue(())
    }
}

/// The check's result where tier 0 decided it
pub(crate) type Settled = Result<Completion, Stop>;

impl Running {
    /// The probe of `r` under `plan`, reporting its refusals to `ledger`, none where its thread
    /// cannot start
    fn start(ledger: ProbeLedger, r: &Request, plan: Plan) -> Option<Self> {
        let cancel = Cancel::default();
        let limits = match plan.reach {
            Reach::Race => Limits {
                memory: memory_limit((1, 2)),
                cancel: Some(cancel.clone()),
                ..Limits::default()
            },
            Reach::Bounded { states, elapsed } => Limits {
                max_distinct: Some(states),
                max_elapsed: Some(elapsed),
                memory: memory_limit((1, 2)),
                cancel: Some(cancel.clone()),
            },
        };
        let config = RunConfig {
            grant: NoEffects,
            options: r.options.clone(),
            limits,
        };
        let (spec, cfg) = (r.spec.clone(), r.cfg.clone());
        let (tx, answer) = mpsc::sync_channel(1);
        std::thread::Builder::new()
            .name("warpspec-tier0".into())
            .spawn(move || {
                // the check may have stopped listening, which leaves nothing to report
                let _ = tx.send(Probe::run(ledger, &spec, &cfg, config));
            })
            .ok()?;
        Some(Self {
            cancel,
            started: Instant::now(),
            head_start: plan.head_start,
            answer,
        })
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use warpspec_interp::Options;

    use super::*;
    use crate::request::CudaBackend;

    fn plan(backend: Backend, vars: &[(&str, &str)]) -> Option<Plan> {
        Plan::of(backend, &|key| {
            vars.iter()
                .find(|(k, _)| *k == key)
                .map(|(_, v)| OsString::from(v))
        })
    }

    #[test]
    fn only_an_automatic_cpu_engine_starts_a_probe() {
        let racing = Some(Plan {
            head_start: Duration::from_millis(MAX_MS),
            reach: Reach::Race,
        });
        assert_eq!(plan(Backend::Cpu(Cpu::Auto), &[]), racing);
        let automatic = Backend::Automatic {
            cpu: Cpu::Auto,
            cuda: Some(CudaBackend::Ptx),
        };
        assert_eq!(plan(automatic, &[]), racing);
        assert_eq!(
            plan(
                Backend::Automatic {
                    cpu: Cpu::Auto,
                    cuda: None,
                },
                &[]
            ),
            racing
        );
        for explicit in [Cpu::Jit, Cpu::Rustc, Cpu::Interp] {
            assert_eq!(plan(Backend::Cpu(explicit), &[]), None);
            let automatic = Backend::Automatic {
                cpu: explicit,
                cuda: None,
            };
            assert_eq!(plan(automatic, &[]), None);
        }
        assert_eq!(plan(Backend::Gpu { cuda: None }, &[]), None);
        for off in ["off", "0", "FALSE", " no "] {
            assert_eq!(plan(Backend::Cpu(Cpu::Auto), &[(ENV, off)]), None);
            assert_eq!(plan(automatic, &[(ENV, off)]), None);
        }
        assert_eq!(plan(Backend::Cpu(Cpu::Auto), &[(ENV, "on")]), racing);
        assert_eq!(plan(automatic, &[(ENV, "on")]), racing);
    }

    #[test]
    fn a_set_limit_bounds_the_probe_unless_the_race_is_asked_for() {
        let bounded = |states, ms| Plan {
            head_start: Duration::from_millis(ms),
            reach: Reach::Bounded {
                states,
                elapsed: Duration::from_millis(ms),
            },
        };
        for backend in [
            Backend::Cpu(Cpu::Auto),
            Backend::Automatic {
                cpu: Cpu::Auto,
                cuda: None,
            },
        ] {
            assert_eq!(
                plan(backend, &[(ENV_MAX_STATES, "0")]),
                Some(bounded(0, MAX_MS))
            );
            assert_eq!(
                plan(backend, &[(ENV_MAX_MS, "900")]),
                Some(bounded(MAX_STATES, 900))
            );
            assert_eq!(
                plan(backend, &[(ENV_MAX_STATES, "1"), (ENV_RACE, "on")]),
                Some(Plan {
                    head_start: Duration::from_millis(MAX_MS),
                    reach: Reach::Race,
                })
            );
            assert_eq!(
                plan(backend, &[(ENV_RACE, "off")]),
                Some(bounded(MAX_STATES, MAX_MS))
            );
        }
    }

    #[test]
    fn compile_ceiling_is_opt_in_and_honors_disable_values() {
        let ceiling = |raw: Option<&str>| {
            compile_ceiling(&|key| {
                (key == ENV_COMPILE_MAX_MS)
                    .then_some(raw)
                    .flatten()
                    .map(OsString::from)
            })
        };
        assert_eq!(ceiling(None), None);
        assert_eq!(ceiling(Some("   ")), None);
        assert_eq!(ceiling(Some("2500")), Some(Duration::from_millis(2500)));
        assert_eq!(ceiling(Some("not-a-number")), None);
        for off in ["0", "off", "OFF", "none", "false", "no", "unlimited", " 0 "] {
            assert_eq!(ceiling(Some(off)), None, "{off:?}");
        }
    }

    #[test]
    fn only_an_evaluation_error_tlc_may_raise_stops_the_check() {
        let stopped = |stop| {
            Found::of(Err(ProbeFailure::Stopped {
                stop,
                sources: None,
            }))
        };
        assert!(matches!(
            stopped(Stop::MaybeEval("unsettled".into())),
            Some(Found::Dispute(Stop::MaybeEval(why), None)) if why == "unsettled"
        ));
        assert!(matches!(
            stopped(Stop::Startup {
                stop: Box::new(Stop::MaybeEval("unsettled".into())),
                prints: Vec::new(),
                warned: vec!["Inv".into()],
            }),
            Some(Found::Dispute(Stop::MaybeEval(why), None)) if why == "unsettled"
        ));
        for stop in [
            Stop::Limit("limit".into()),
            Stop::Memory("memory".into()),
            Stop::Unsupported("unsupported".into()),
            Stop::Startup {
                stop: Box::new(Stop::Unsupported("unsupported".into())),
                prints: Vec::new(),
                warned: vec!["Inv".into()],
            },
            Stop::Fault("fault".into()),
            Stop::MissingNext,
            Stop::TableFull(warpspec_interp::PrintLog::default()),
            Stop::Spec("spec".into()),
            Stop::Config("cfg".into()),
        ] {
            let shown = format!("{stop:?}");
            assert!(stopped(stop).is_none(), "{shown}");
        }
        assert!(Found::of(Err(ProbeFailure::Cancelled)).is_none());
        let refused = warpspec_abi::ReuseBlockedReason::Denied(warpspec_abi::DeniedEffect::Print);
        assert!(Found::of(Err(ProbeFailure::Reuse(refused))).is_none());
    }

    fn probe_config() -> RunConfig<NoEffects> {
        RunConfig {
            grant: NoEffects,
            limits: Limits::default(),
            options: Options::default(),
        }
    }

    fn loaded(spec: &std::path::Path, cfg: &std::path::Path) -> Arc<SourceDeps> {
        let config = RunConfig::recorded(Options::default(), Limits::default());
        warpspec_interp::startup(spec, cfg, config, |outcome| {
            let warpspec_interp::StartupOutcome::Ready(ready) = outcome else {
                panic!("expected a search");
            };
            Ok(Arc::clone(ready.source_deps()))
        })
        .expect("the spec loads")
    }

    /// How a race ends when the probe loaded the spec, `edit` changed it, the check's own run
    /// loaded it and `restore` changed it again before the check looked at the probe's finding
    fn raced(
        (spec, cfg): (&std::path::Path, &std::path::Path),
        edit: impl FnOnce(),
        restore: impl FnOnce(),
    ) -> Option<Ended> {
        let effects = CheckEffects::new().unwrap();
        let probe = Probe::run(effects.probe_ledger(), spec, cfg, probe_config())
            .expect("an effect-free answer");
        edit();
        let (mut race, tx) = race_with_channel(&effects, spec, cfg);
        restore();
        tx.send(Ok(probe)).unwrap();
        let mut output = test_output(spec);
        let settled = race.look(Path::Interpreter, &mut output);
        assert_eq!(settled.is_some(), race.ended() == Some(Ended::Answered));
        race.ended()
    }

    #[test]
    fn a_probe_that_loaded_other_sources_than_the_check_is_void_even_once_they_are_restored() {
        let dir = tempfile::tempdir().unwrap();
        let write = |name: &str, text: &str| std::fs::write(dir.path().join(name), text).unwrap();
        let module =
            "---- MODULE M ----\nEXTENDS Lib\nVARIABLE x\nInit == x = K\nNext == x' = x\n====\n";
        let lib = "---- MODULE Lib ----\nK == 0\n====\n";
        write("M.tla", module);
        write("Lib.tla", lib);
        write("M.cfg", "INIT Init\nNEXT Next\n");
        let paths = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
        let paths = (paths.0.as_path(), paths.1.as_path());

        assert_eq!(raced(paths, || {}, || {}), Some(Ended::Answered));
        // both loaded the same text, so a later edit does not void the probe
        let later = || write("Lib.tla", "---- MODULE Lib ----\nK == 1\n====\n");
        assert_eq!(raced(paths, || {}, later), Some(Ended::Answered));
        write("Lib.tla", lib);

        for (name, original, edited) in [
            (
                "M.tla",
                module,
                module.replace("Next ==", "Also == TRUE\nNext =="),
            ),
            (
                "Lib.tla",
                lib,
                "---- MODULE Lib ----\nK == 1\n====\n".to_owned(),
            ),
            (
                "M.cfg",
                "INIT Init\nNEXT Next\n",
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n".to_owned(),
            ),
        ] {
            let ended = raced(paths, || write(name, &edited), || write(name, original));
            assert_eq!(ended, Some(Ended::SourcesChanged), "{name}");
        }
    }

    #[test]
    fn a_module_file_only_the_check_found_voids_the_probe_even_once_it_is_removed() {
        let dir = tempfile::tempdir().unwrap();
        let at = |name: &str| dir.path().join(name);
        let write = |name: &str, text: &str| std::fs::write(at(name), text).unwrap();
        write(
            "M.tla",
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nP == x = 0\n====\n",
        );
        write("M.cfg", "INIT Init\nNEXT Next\n");
        write("Possible.cfg", "INIT Init\nNEXT Next\n_POSSIBLE P\n");
        let (spec, cfg, possible) = (at("M.tla"), at("M.cfg"), at("Possible.cfg"));
        // even a copy of the built-in text, which startup accepts, was not there for the probe
        let copy = |module: &str| {
            write(
                &format!("{module}.tla"),
                warpspec_syntax::standard_source(module).unwrap(),
            );
        };
        let remove = |module: &str| std::fs::remove_file(at(&format!("{module}.tla"))).unwrap();
        let ended = raced((&spec, &cfg), || copy("Naturals"), || remove("Naturals"));
        assert_eq!(ended, Some(Ended::SourcesChanged));

        let before = loaded(&spec, &possible);
        for module in ["Naturals", "_TLCTrace", "_Possible"] {
            copy(module);
            assert_ne!(loaded(&spec, &possible), before, "{module}");
            remove(module);
            assert_eq!(loaded(&spec, &possible), before, "{module}");
        }
    }

    #[test]
    fn a_dispute_about_other_sources_than_the_checks_is_void() {
        let dir = tempfile::tempdir().unwrap();
        let body = |k: u32| {
            format!("---- MODULE M ----\nVARIABLE x\nInit == x = {k}\nNext == x' = x\n====\n")
        };
        let (spec, cfg) = write_simple_spec(dir.path(), &body(0));
        let probed = loaded(&spec, &cfg);
        std::fs::write(&spec, body(1)).unwrap();
        for sources in [Some(probed), None] {
            let effects = CheckEffects::new().unwrap();
            let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
            let stop = Stop::MaybeEval("disputed eval".into());
            tx.send(Err(ProbeFailure::Stopped { stop, sources }))
                .unwrap();
            let mut output = test_output(&spec);
            assert!(race.look(Path::Interpreter, &mut output).is_none());
            assert_eq!(race.ended(), Some(Ended::SourcesChanged));
        }
    }

    #[test]
    fn a_probe_never_opens_an_input_only_one_reader_can_read() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, _) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let cfg = std::path::Path::new("/dev/stdin");
        assert!(matches!(
            Probe::run(effects.probe_ledger(), &spec, cfg, probe_config()),
            Err(ProbeFailure::Stopped {
                stop: Stop::ConfigFile(..),
                sources: None
            })
        ));
    }

    /// A finished probe of a one-state model for the check `effects` owns
    fn finished_probe(effects: &CheckEffects) -> Probe {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
        let module = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
        std::fs::write(&spec, module).unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
        let config = RunConfig {
            grant: NoEffects,
            limits: Limits::default(),
            options: Options::default(),
        };
        Probe::run(effects.probe_ledger(), &spec, &cfg, config).expect("an effect-free answer")
    }

    #[test]
    fn a_probe_is_adopted_only_until_the_checks_machine_makes_an_effect() {
        use warpspec_abi::effect_gate::{EffectEvent, EffectGateError};
        use warpspec_interp::EffectObserver;

        let effects = CheckEffects::new().unwrap();
        let probe = finished_probe(&effects);
        assert!(matches!(
            effects.adopt(probe),
            Ok(ProbeAnswer::Finished(done)) if done.report.stats.distinct == 1
        ));
        // the probe owns the check now, so the machine it replaced makes no effect
        effects
            .record(EffectEvent::RegisterWrite, true)
            .expect_err("an effect after the adoption");

        let effects = CheckEffects::new().unwrap();
        let probe = finished_probe(&effects);
        effects.record(EffectEvent::RegisterWrite, true).unwrap();
        assert!(matches!(
            effects.adopt(probe),
            Err(EffectGateError::LiveAlreadyOwned)
        ));

        // another check's gate issued this probe's ledger
        let probe = finished_probe(&CheckEffects::new().unwrap());
        assert!(matches!(
            CheckEffects::new().unwrap().adopt(probe),
            Err(EffectGateError::ForeignGate)
        ));
    }

    fn test_output(spec: &std::path::Path) -> report::Output {
        use clap::Parser;

        #[derive(Parser)]
        struct TestCli {
            #[command(subcommand)]
            cmd: crate::request::Cmd,
        }

        let cli = TestCli::try_parse_from(["warpspec", "check", spec.to_str().unwrap(), "--json"])
            .unwrap();
        let crate::request::Cmd::Check(check) = cli.cmd else {
            panic!("expected check");
        };
        let req = check.try_into_request().unwrap();
        report::Output::new(&req)
    }

    fn ceiling() -> report::Fallback {
        report::Fallback {
            kind: report::FallbackKind::Limit,
            why: "ceiling".into(),
        }
    }

    fn write_simple_spec(dir: &std::path::Path, body: &str) -> (PathBuf, PathBuf) {
        let spec = dir.join("M.tla");
        let cfg = dir.join("M.cfg");
        std::fs::write(&spec, body).unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
        (spec, cfg)
    }

    fn race_with_channel(
        effects: &Arc<CheckEffects>,
        spec: &std::path::Path,
        cfg: &std::path::Path,
    ) -> (Race, mpsc::SyncSender<Result<Probe, ProbeFailure>>) {
        let (tx, answer) = mpsc::sync_channel(1);
        let starting = Starting {
            effects: Arc::clone(effects),
            probe: Some(Box::new(Running {
                cancel: Cancel::default(),
                started: Instant::now(),
                head_start: Duration::from_millis(MAX_MS),
                answer,
            })),
        };
        (starting.beside(&loaded(spec, cfg)), tx)
    }

    #[test]
    fn compile_watch_interrupts_synthetic_loop_when_probe_finishes() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        let ledger = effects.probe_ledger();
        let (spec_bg, cfg_bg) = (spec.clone(), cfg.clone());
        let handle = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(15));
            let config = RunConfig {
                grant: NoEffects,
                limits: Limits::default(),
                options: Options::default(),
            };
            let _ = tx.send(Probe::run(ledger, &spec_bg, &cfg_bg, config));
        });

        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, None);
        let started = Instant::now();
        let halt = loop {
            match watch.poll() {
                ControlFlow::Continue(()) => {
                    assert!(
                        started.elapsed() < Duration::from_secs(5),
                        "watch did not interrupt synthetic compile loop"
                    );
                    std::thread::sleep(Duration::from_millis(1));
                }
                ControlFlow::Break(halt) => break halt,
            }
        };
        handle.join().unwrap();
        assert_eq!(halt, Halt::Answered);
        let settled = watch.into_settled().expect("settled answer");
        assert!(matches!(settled, Ok(Completion::Answer(_))));
        assert_eq!(race.ended(), Some(Ended::Answered));
        assert!(!race.is_running());
    }

    #[test]
    fn compile_watch_ignores_probe_with_effects_and_does_not_hit_deadline() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == PrintT(1) /\\ x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        let config = RunConfig {
            grant: NoEffects,
            limits: Limits::default(),
            options: Options::default(),
        };
        let result = Probe::run(effects.probe_ledger(), &spec, &cfg, config);
        assert!(matches!(result, Err(ProbeFailure::Reuse(_))));
        tx.send(result).unwrap();

        // expired deadline must NOT fire once the probe ended with HadEffects
        let expired = Some(Instant::now() - Duration::from_secs(1));
        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, expired);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert!(watch.into_settled().is_none());
        assert_eq!(race.ended(), Some(Ended::HadEffects));
        assert!(!race.is_running());
    }

    #[test]
    fn compile_watch_ignores_probe_when_live_gate_already_owned() {
        use warpspec_abi::effect_gate::EffectEvent;
        use warpspec_interp::EffectObserver;

        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        let probe = Probe::run(effects.probe_ledger(), &spec, &cfg, probe_config())
            .expect("an effect-free answer");
        effects.record(EffectEvent::RegisterWrite, true).unwrap();
        tx.send(Ok(probe)).unwrap();

        let expired = Some(Instant::now() - Duration::from_secs(1));
        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, expired);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert!(watch.into_settled().is_none());
        assert_eq!(race.ended(), Some(Ended::HadEffects));
        assert!(!race.is_running());
    }

    #[test]
    fn compile_watch_ignores_stale_probe_when_sources_changed() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let probe =
            Probe::run(effects.probe_ledger(), &spec, &cfg, probe_config()).expect("probe ok");
        // the source changes between the probe's load and the check's
        std::fs::write(
            &spec,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 1\nNext == x' = x\n====\n",
        )
        .unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        tx.send(Ok(probe)).unwrap();

        let expired = Some(Instant::now() - Duration::from_secs(1));
        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, expired);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert!(watch.into_settled().is_none());
        assert_eq!(race.ended(), Some(Ended::SourcesChanged));
        assert!(!race.is_running());
    }

    #[test]
    fn compile_watch_halts_with_dispute_on_maybe_eval() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        tx.send(Err(ProbeFailure::Stopped {
            stop: Stop::MaybeEval("disputed eval".into()),
            sources: Some(loaded(&spec, &cfg)),
        }))
        .unwrap();

        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, None);
        assert_eq!(watch.poll(), ControlFlow::Break(Halt::Answered));
        let settled = watch.into_settled().expect("disputed stop");
        assert!(matches!(settled, Err(Stop::MaybeEval(why)) if why == "disputed eval"));
        assert_eq!(race.ended(), Some(Ended::Disputed));
    }

    #[test]
    fn compile_watch_halts_on_deadline_only_while_probe_is_running() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, _tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);

        let expired = Some(Instant::now() - Duration::from_secs(1));
        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, expired);
        assert_eq!(watch.poll(), ControlFlow::Break(Halt::Deadline));
        assert!(watch.into_settled().is_none());
        // probe stays running so deadline fallback can still wait on it
        assert!(race.is_running());
    }

    #[test]
    fn compile_watch_deadline_then_probe_out_of_reach_transitions_cleanly() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);

        // step 1: deadline fires deterministically while probe is still active
        let expired = Some(Instant::now() - Duration::from_secs(1));
        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, expired);
        assert_eq!(watch.poll(), ControlFlow::Break(Halt::Deadline));
        assert!(watch.into_settled().is_none());
        assert!(race.is_running());
        assert_eq!(race.ended(), None);

        // step 2: probe subsequently hits its state limit without an answer -> RetryCompiled
        tx.send(Err(ProbeFailure::Stopped {
            stop: Stop::Limit("more than 100 distinct states".into()),
            sources: None,
        }))
        .unwrap();
        let outcome = race.wait_after_deadline(&ceiling(), &mut output);
        assert!(matches!(outcome, DeadlineOutcome::RetryCompiled));
        assert_eq!(race.ended(), Some(Ended::OutOfReach));
        assert!(!race.is_running());

        // step 3: once ended as OutOfReach, a watch never fires Halt::Deadline again
        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, expired);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert!(watch.into_settled().is_none());
    }

    #[test]
    fn compile_watch_does_not_fire_deadline_when_probe_already_ended_out_of_reach() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);

        // probe already hit its limit before CompileWatch::poll runs
        tx.send(Err(ProbeFailure::Stopped {
            stop: Stop::Limit("more than 100 distinct states".into()),
            sources: None,
        }))
        .unwrap();
        let expired = Some(Instant::now() - Duration::from_secs(1));
        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, expired);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert!(watch.into_settled().is_none());
        assert_eq!(race.ended(), Some(Ended::OutOfReach));
        assert!(!race.is_running());
    }

    #[test]
    fn compile_watch_does_not_fire_deadline_after_give_up() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, _tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);

        // warm cache path gives up tier 0 before compilation starts
        race.give_up();
        assert_eq!(race.ended(), Some(Ended::GivenUp));
        assert!(!race.is_running());

        let expired = Some(Instant::now() - Duration::from_secs(1));
        let watch = CompileWatch::new(&mut race, &mut output, Path::Interpreter, expired);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert!(watch.into_settled().is_none());
    }

    #[test]
    fn wait_after_deadline_lets_probe_finish_instead_of_giving_up() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        let ledger = effects.probe_ledger();
        let (spec_bg, cfg_bg) = (spec.clone(), cfg.clone());
        let handle = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(20));
            let config = RunConfig {
                grant: NoEffects,
                limits: Limits::default(),
                options: Options::default(),
            };
            let _ = tx.send(Probe::run(ledger, &spec_bg, &cfg_bg, config));
        });

        let outcome = race.wait_after_deadline(&ceiling(), &mut output);
        handle.join().unwrap();
        assert!(matches!(
            outcome,
            DeadlineOutcome::Settled(settled) if matches!(*settled, Ok(Completion::Answer(_)))
        ));
        assert_eq!(race.ended(), Some(Ended::Answered));
        assert!(!race.is_running());
    }

    #[test]
    fn wait_after_deadline_classifies_out_of_reach_as_retry_compiled() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        for stop in [
            Stop::Limit("more than 1 distinct states".into()),
            Stop::Memory("memory limit reached".into()),
            Stop::Unsupported("unsupported construct".into()),
            Stop::Fault("probe fault".into()),
        ] {
            let effects = CheckEffects::new().unwrap();
            let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
            let mut output = test_output(&spec);
            tx.send(Err(ProbeFailure::Stopped {
                stop,
                sources: None,
            }))
            .unwrap();
            let outcome = race.wait_after_deadline(&ceiling(), &mut output);
            assert!(matches!(outcome, DeadlineOutcome::RetryCompiled));
            assert_eq!(race.ended(), Some(Ended::OutOfReach));
        }

        // disconnected channel and idle race also retry compiled
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        drop(tx);
        assert!(matches!(
            race.wait_after_deadline(&ceiling(), &mut output),
            DeadlineOutcome::RetryCompiled
        ));
        assert_eq!(race.ended(), Some(Ended::OutOfReach));

        let mut idle = Race::without_probe(&effects);
        assert!(matches!(
            idle.wait_after_deadline(&ceiling(), &mut output),
            DeadlineOutcome::RetryCompiled
        ));
    }

    #[test]
    fn wait_after_deadline_classifies_effects_and_changed_sources_as_fallback_to_interp() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == PrintT(1) /\\ x = 0\nNext == x' = x\n====\n",
        );
        // HadEffects -> FallbackToInterp
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        let result = Probe::run(
            effects.probe_ledger(),
            &spec,
            &cfg,
            RunConfig {
                grant: NoEffects,
                limits: Limits::default(),
                options: Options::default(),
            },
        );
        assert!(matches!(result, Err(ProbeFailure::Reuse(_))));
        tx.send(result).unwrap();
        assert!(matches!(
            race.wait_after_deadline(&ceiling(), &mut output),
            DeadlineOutcome::FallbackToInterp
        ));
        assert_eq!(race.ended(), Some(Ended::HadEffects));

        // SourcesChanged -> FallbackToInterp
        let dir2 = tempfile::tempdir().unwrap();
        let (spec2, cfg2) = write_simple_spec(
            dir2.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects2 = CheckEffects::new().unwrap();
        let probe = Probe::run(
            effects2.probe_ledger(),
            &spec2,
            &cfg2,
            RunConfig {
                grant: NoEffects,
                limits: Limits::default(),
                options: Options::default(),
            },
        )
        .expect("probe ok");
        std::fs::write(
            &spec2,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 1\nNext == x' = x\n====\n",
        )
        .unwrap();
        let (mut race2, tx2) = race_with_channel(&effects2, &spec2, &cfg2);
        let mut output2 = test_output(&spec2);
        tx2.send(Ok(probe)).unwrap();
        assert!(matches!(
            race2.wait_after_deadline(&ceiling(), &mut output2),
            DeadlineOutcome::FallbackToInterp
        ));
        assert_eq!(race2.ended(), Some(Ended::SourcesChanged));
    }
}
