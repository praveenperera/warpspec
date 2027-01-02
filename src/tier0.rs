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

use crate::dispatch::plan::{MayInterpret, NeedsCompiled, Unprobed};
use crate::dispatch::{CheckEffects, Path};
use crate::report::{
    self, CompareCounts, CompareMismatch, CompareReport, CompareStatus, CompileDeadline,
    CompiledCompareOutcome, CompiledCompareSide, Completion, Fallback, Outrun, Tier0CompareOutcome,
    Tier0CompareSide,
};
use crate::request::{Asked, Backend, Cpu, Request};
use crate::runner::runtime::Probe;

/// The variable that turns tier 0 off (`off`, `0`, `false` or `no`)
pub(crate) const ENV: &str = "WARPSPEC_TIER0";
/// Explicit 3-way race policy override (`first-wins`, `tier0-only`, `compiled-only`, or
/// `compare-both`); invalid values are rejected explicitly
pub(crate) const ENV_POLICY: &str = "WARPSPEC_TIER0_POLICY";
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
fn compile_ceiling(env: &impl Fn(&str) -> Option<OsString>) -> Option<Duration> {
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

/// The single engine selected when [`RacePolicy::Named`] disables racing
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RaceEngine {
    /// Run the tier-0 interpreter directly without compiling
    Tier0,
    /// Run the compiled pipeline directly without starting a tier-0 probe
    Compiled,
}

/// How tier 0 and the compiled pipeline coordinate for a check
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RacePolicy {
    /// Race tier 0 beside compilation and adopt the first eligible answer
    FirstWins,
    /// Run only the named engine with no race
    Named(RaceEngine),
    /// Run both tier 0 and the compiled engine to completion and fail on any disagreement
    CompareBoth,
}

impl RacePolicy {
    /// Stable wire identifier recorded in JSON diagnostics
    pub(crate) fn as_wire(self) -> &'static str {
        match self {
            Self::FirstWins => "first_wins",
            Self::Named(RaceEngine::Tier0) => "tier0_only",
            Self::Named(RaceEngine::Compiled) => "compiled_only",
            Self::CompareBoth => "compare_both",
        }
    }

    /// Parses [`ENV_POLICY`] when set, rejecting any unrecognized value explicitly
    pub(crate) fn parse_env(
        env: &impl Fn(&str) -> Option<OsString>,
    ) -> Result<Option<Self>, String> {
        let Some(raw) = env(ENV_POLICY) else {
            return Ok(None);
        };
        let text = raw
            .to_str()
            .ok_or_else(|| format!("{ENV_POLICY} must be UTF-8"))?
            .trim();
        if text.is_empty() {
            return Ok(None);
        }
        match text.to_ascii_lowercase().as_str() {
            "first-wins" => Ok(Some(Self::FirstWins)),
            "tier0-only" => Ok(Some(Self::Named(RaceEngine::Tier0))),
            "compiled-only" => Ok(Some(Self::Named(RaceEngine::Compiled))),
            "compare-both" => Ok(Some(Self::CompareBoth)),
            _ => Err(format!(
                "{ENV_POLICY}={text:?}: expected first-wins, tier0-only, compiled-only or compare-both"
            )),
        }
    }

    /// The race policy of the check `asked` for under [`ENV_POLICY`] and legacy [`ENV`], with
    /// the backend it leaves. A policy the options cannot keep is refused here, before any engine
    /// is chosen
    pub(crate) fn resolve(
        asked: &Asked<'_>,
        env: &impl Fn(&str) -> Option<OsString>,
    ) -> Result<(Backend, Self), String> {
        let explicit = Self::parse_env(env)?;
        let policy = Self::of_backend(asked.backend, explicit, env)?;
        match explicit {
            Some(Self::CompareBoth) => {
                if let Some(unprobed) = Unprobed::of(asked) {
                    return Err(format!(
                        "{ENV_POLICY}=compare-both cannot compare two engines here: {}",
                        unprobed.why()
                    ));
                }
            }
            Some(Self::Named(RaceEngine::Tier0)) if asked.features.gpu_report.is_some() => {
                return Err(format!(
                    "{ENV_POLICY}=tier0-only conflicts with --gpu-report"
                ));
            }
            Some(Self::Named(RaceEngine::Tier0 | RaceEngine::Compiled) | Self::FirstWins)
            | None => {}
        }
        let backend = match policy {
            Self::Named(RaceEngine::Tier0) => asked.backend.on_interpreter(),
            Self::Named(RaceEngine::Compiled) | Self::FirstWins | Self::CompareBoth => {
                asked.backend
            }
        };
        Ok((backend, policy))
    }

    fn of_backend(
        backend: Backend,
        explicit: Option<Self>,
        env: &impl Fn(&str) -> Option<OsString>,
    ) -> Result<Self, String> {
        let legacy_off = env(ENV)
            .and_then(|v| v.into_string().ok())
            .is_some_and(|v| {
                matches!(
                    v.trim().to_ascii_lowercase().as_str(),
                    "off" | "0" | "false" | "no"
                )
            });
        match backend {
            Backend::Cpu(Cpu::Auto) | Backend::Automatic { cpu: Cpu::Auto, .. } => {
                Ok(match explicit {
                    Some(policy) => policy,
                    None if legacy_off => Self::Named(RaceEngine::Compiled),
                    None => Self::FirstWins,
                })
            }
            Backend::Cpu(Cpu::Interp)
            | Backend::Automatic {
                cpu: Cpu::Interp, ..
            } => match explicit {
                None | Some(Self::FirstWins | Self::Named(RaceEngine::Tier0)) => {
                    Ok(Self::Named(RaceEngine::Tier0))
                }
                Some(Self::Named(RaceEngine::Compiled)) => Err(format!(
                    "{ENV_POLICY}=compiled-only conflicts with --cpu-backend interp"
                )),
                Some(Self::CompareBoth) => Err(format!(
                    "{ENV_POLICY}=compare-both conflicts with --cpu-backend interp"
                )),
            },
            Backend::Cpu(Cpu::Jit | Cpu::Rustc)
            | Backend::Automatic {
                cpu: Cpu::Jit | Cpu::Rustc,
                ..
            } => match explicit {
                Some(Self::CompareBoth) => Ok(Self::CompareBoth),
                None | Some(Self::FirstWins | Self::Named(RaceEngine::Compiled)) => {
                    Ok(Self::Named(RaceEngine::Compiled))
                }
                Some(Self::Named(RaceEngine::Tier0)) => Err(format!(
                    "{ENV_POLICY}=tier0-only conflicts with an explicit compiled CPU backend"
                )),
            },
            Backend::Gpu { .. } => match explicit {
                Some(Self::CompareBoth) => Ok(Self::CompareBoth),
                None | Some(Self::FirstWins | Self::Named(RaceEngine::Compiled)) => {
                    Ok(Self::Named(RaceEngine::Compiled))
                }
                Some(Self::Named(RaceEngine::Tier0)) => {
                    Err(format!("{ENV_POLICY}=tier0-only conflicts with --gpu"))
                }
            },
        }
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

/// What tier 0 does for a check, read once from its race policy and the environment
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Plan {
    head_start: Duration,
    reach: Reach,
}

impl Plan {
    /// The probe plan for `policy` under the variables `env` reads, none where no probe runs
    fn of(policy: RacePolicy, env: &impl Fn(&str) -> Option<OsString>) -> Option<Self> {
        match policy {
            RacePolicy::Named(_) => None,
            RacePolicy::CompareBoth => Some(Self {
                head_start: Duration::ZERO,
                reach: Reach::Race,
            }),
            RacePolicy::FirstWins => {
                let text = |key| env(key).and_then(|v| v.into_string().ok());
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
    /// What `result` finds, or why it leaves the check to its compiled pipeline or its own run
    fn of(result: Result<Probe, ProbeFailure>) -> Result<Self, Left> {
        match result {
            Ok(probe) => Ok(Self::Answer(Box::new(probe))),
            Err(ProbeFailure::Reuse(_)) => Err(Left::HadEffects),
            Err(ProbeFailure::Cancelled) => Err(Left::GivenUp),
            Err(ProbeFailure::Stopped { stop, sources }) => {
                Self::of_stop(stop, sources).ok_or(Left::OutOfReach)
            }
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

/// Why a probe that ended left the check to another engine
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Left {
    /// The check gave the probe up before it answered
    GivenUp,
    /// The probe needed an effect or the check's own machine already owned the effect gate
    HadEffects,
    /// The probe loaded other sources than the check's own run
    SourcesChanged,
    /// The probe hit a limit, memory cap, unsupported construct, fault or ended without an answer
    OutOfReach,
}

impl Left {
    /// Which engine answers a check whose compilation ran out of time beside this probe. What
    /// the check's own machine must do or read again, the interpreter does; a probe that only
    /// fell short says nothing against the compiled search
    fn after_deadline(self, may: MayInterpret) -> DeadlineOutcome {
        match self {
            Self::HadEffects | Self::SourcesChanged => DeadlineOutcome::FallbackToInterp(may),
            Self::GivenUp | Self::OutOfReach => DeadlineOutcome::RetryCompiled,
        }
    }
}

/// A probe that may still answer the check, with all that settling it needs
struct Contender {
    probe: Box<Running>,
    /// What the check's own run loaded, which the probe must have loaded too
    sources: Arc<SourceDeps>,
    /// What lets the check's own interpreter run answer where the probe may not
    may: MayInterpret,
    /// When compilation stops for the check to wait on this probe alone, if it ever does. It
    /// ends with the probe, since nothing else could answer in the compiler's place
    deadline: Option<Instant>,
}

/// Tier 0's probe for one check while the check's own run starts up. No answer can be taken
/// until that run has loaded its sources ([`Starting::beside`])
pub(crate) struct Starting {
    policy: RacePolicy,
    effects: Arc<CheckEffects>,
    probe: Option<Box<Running>>,
}

impl Starting {
    /// The race beside the check's own run, which loaded `sources`. A spec the interpreter may
    /// not search leaves none, and its probe is given up
    pub(crate) fn beside(self, sources: &Arc<SourceDeps>, may: Option<MayInterpret>) -> Race {
        let mut race = Race::without_probe(&self.effects);
        race.policy = self.policy;
        let deadline = match self.policy {
            RacePolicy::FirstWins => compile_ceiling(&|key| std::env::var_os(key))
                .map(|ceiling| Instant::now() + ceiling),
            RacePolicy::Named(_) | RacePolicy::CompareBoth => None,
        };
        if let (Some(probe), Some(may)) = (self.probe, may) {
            race.contender = Some(Contender {
                probe,
                sources: Arc::clone(sources),
                may,
                deadline,
            });
        }
        race
    }
}

/// Tier 0's probe for one check, from the end of the check's own startup until the check adopts
/// its answer through the check's one effect gate or gives it up. Dropping the race gives the
/// probe up
pub(crate) struct Race {
    policy: RacePolicy,
    effects: Arc<CheckEffects>,
    /// None where no probe runs beside the check, or once it ended or was given up. Nothing puts
    /// one back, so a race settles at most once
    contender: Option<Contender>,
}

/// Who would answer a check alone, where [`RacePolicy::CompareBoth`] needs two answers
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Alone {
    /// Startup settled the check before either engine searched
    Startup,
    /// The check's own interpreter run searches with no compiled attempt
    Interpreter,
    /// The spec needs what only the compiled search has
    Compiled(NeedsCompiled),
}

impl RacePolicy {
    /// Stops a check that `alone` would answer where the policy compares two answers
    pub(crate) fn admits(self, alone: Alone) -> Result<(), Stop> {
        match self {
            Self::FirstWins | Self::Named(_) => Ok(()),
            Self::CompareBoth => {
                let why = match alone {
                    Alone::Startup => "startup settled the check before either engine searched",
                    Alone::Interpreter => "only the interpreter searches this spec",
                    Alone::Compiled(barred) => barred.why(),
                };
                Err(Stop::Unsupported(format!(
                    "{ENV_POLICY}=compare-both cannot compare two engines here: {why}"
                )))
            }
        }
    }
}

/// What a check does after automatic compilation stopped on an explicit
/// `WARPSPEC_COMPILE_MAX_MS` ceiling and waited for the running tier-0 probe to finish
pub(crate) enum DeadlineOutcome {
    /// The probe produced a complete answer or a dispute that decides the check
    Settled(Box<Settled>),
    /// The probe could not be adopted because of effects or changed sources, so the check's
    /// own interpreter run answers with the deadline fallback reason
    FallbackToInterp(MayInterpret),
    /// The probe stopped out of reach (state/time/memory limit, unsupported construct, fault,
    /// or already ended), so retry CPU compilation with no deadline and no probe
    RetryCompiled,
}

impl Race {
    /// The probe of `r` where its options `admit` one, as the dispatch plan decides, and its
    /// race policy lets tier 0 run. It starts after the check's options are final and before the
    /// check's own run, which performs its effects through `effects`, loads the spec
    pub(crate) fn begin(r: &Request, admit: bool, effects: &Arc<CheckEffects>) -> Starting {
        let probe = admit
            .then(|| Plan::of(r.race_policy, &|key| std::env::var_os(key)))
            .flatten()
            .and_then(|plan| Running::start(effects.probe_ledger(), r, plan))
            .map(Box::new);
        Starting {
            policy: r.race_policy,
            effects: Arc::clone(effects),
            probe,
        }
    }

    /// The race of a check no probe runs beside, which every step leaves to the check
    pub(crate) fn without_probe(effects: &Arc<CheckEffects>) -> Self {
        Self {
            policy: RacePolicy::Named(RaceEngine::Compiled),
            effects: Arc::clone(effects),
            contender: None,
        }
    }

    /// Whether the probe is still running
    pub(crate) fn is_running(&self) -> bool {
        self.contender.is_some()
    }

    /// Whether this check is running both tier 0 and the compiled engine for cross-engine
    /// comparison, so the compiled path must not silently fall back to the interpreter
    pub(crate) fn is_comparing(&self) -> bool {
        match self.policy {
            RacePolicy::CompareBoth => true,
            RacePolicy::FirstWins | RacePolicy::Named(_) => false,
        }
    }

    /// What the probe found for the check if it has finished, none while it runs or where none
    /// does. Never waits
    pub(crate) fn look(&mut self, output: &mut report::Output) -> Option<Settled> {
        match self.policy {
            RacePolicy::FirstWins => self.finished(output)?.ok(),
            RacePolicy::Named(_) | RacePolicy::CompareBoth => None,
        }
    }

    /// How the probe ended, once: what it settled, or why it left the check to another engine
    fn finished(&mut self, output: &mut report::Output) -> Option<Result<Settled, Left>> {
        let result = match self.contender.as_ref()?.probe.answer.try_recv() {
            Ok(result) => Some(result),
            Err(TryRecvError::Empty) => return None,
            Err(TryRecvError::Disconnected) => None,
        };
        let contender = self.contender.take()?;
        Some(self.settle(contender, result, Path::Interpreter, output))
    }

    /// Whether the time compilation has beside a probe still running is over
    fn past_deadline(&self) -> bool {
        self.contender
            .as_ref()
            .and_then(|contender| contender.deadline)
            .is_some_and(|at| Instant::now() >= at)
    }

    /// The cache holds no image: what the probe found if it ends within its head start,
    /// counted from the check's beginning
    pub(crate) fn cold(&mut self, output: &mut report::Output) -> Option<Settled> {
        match self.policy {
            RacePolicy::FirstWins => {}
            RacePolicy::Named(_) | RacePolicy::CompareBoth => return None,
        }
        let running = &self.contender.as_ref()?.probe;
        let left = running.head_start.saturating_sub(running.started.elapsed());
        let result = match running.answer.recv_timeout(left) {
            Ok(result) => Some(result),
            // still running past its head start, it races the native build
            Err(RecvTimeoutError::Timeout) => return None,
            Err(RecvTimeoutError::Disconnected) => None,
        };
        let contender = self.contender.take()?;
        self.settle(contender, result, Path::Interpreter, output)
            .ok()
    }

    /// The native code is built: what the probe found if it already ended, else the probe is
    /// given up before the compiled search starts
    pub(crate) fn before_search(&mut self, output: &mut report::Output) -> Option<Settled> {
        match self.policy {
            RacePolicy::FirstWins => {
                if let Some(settled) = self.look(output) {
                    return Some(settled);
                }
                self.promote(output);
                None
            }
            RacePolicy::Named(_) | RacePolicy::CompareBoth => None,
        }
    }

    /// The interpreter answers in the compiled pipeline's place for `reason`: what
    /// the probe found once it ends, none where it found nothing. A check that shows progress
    /// waits no longer than its first report takes, since only its own run gives counts
    pub(crate) fn fallback(
        &mut self,
        reason: &Fallback,
        output: &mut report::Output,
    ) -> Option<Settled> {
        match self.policy {
            RacePolicy::FirstWins => {}
            RacePolicy::Named(_) | RacePolicy::CompareBoth => return None,
        }
        let contender = self.contender.take()?;
        let answer = &contender.probe.answer;
        let result = match output.first_report() {
            Some(first) => match answer.recv_timeout(first) {
                Ok(result) => Some(result),
                Err(RecvTimeoutError::Timeout) => return None,
                Err(RecvTimeoutError::Disconnected) => None,
            },
            None => answer.recv().ok(),
        };
        self.settle(contender, result, Path::Fallback(reason.clone()), output)
            .ok()
    }

    /// Automatic compilation exceeded an explicit `WARPSPEC_COMPILE_MAX_MS` ceiling while the
    /// probe was still running: waits for the probe to finish without cancelling it at the first
    /// progress report, and records and returns how the check goes on
    pub(crate) fn wait_after_deadline(&mut self, output: &mut report::Output) -> DeadlineOutcome {
        let outcome = match self.contender.take() {
            Some(contender) => {
                let (result, may) = (contender.probe.answer.recv().ok(), contender.may);
                let path = Path::Fallback(Fallback::compile_deadline());
                match self.settle(contender, result, path, output) {
                    Ok(settled) => DeadlineOutcome::Settled(Box::new(settled)),
                    Err(left) => left.after_deadline(may),
                }
            }
            None => DeadlineOutcome::RetryCompiled,
        };
        output.compile_deadline(match outcome {
            DeadlineOutcome::Settled(_) | DeadlineOutcome::FallbackToInterp(_) => {
                CompileDeadline::Fallback
            }
            DeadlineOutcome::RetryCompiled => CompileDeadline::Retry,
        });
        outcome
    }

    /// Ends the race of `contender` with what its thread sent, nothing where it ended without an
    /// answer: the check's result where that decides it, else why it left the check to another
    /// engine. This is the one way a probe's finding reaches the check
    fn settle(
        &self,
        contender: Contender,
        result: Option<Result<Probe, ProbeFailure>>,
        path: Path,
        output: &mut report::Output,
    ) -> Result<Settled, Left> {
        let Contender { probe, sources, .. } = contender;
        let started = probe.started;
        // stands unless the check adopts the probe's answer
        output.outrun(
            match &result {
                Some(Ok(_)) => {
                    Outrun::Declined("the check could not adopt the probe's answer".into())
                }
                Some(Err(why)) => outrun(why),
                None => Outrun::Declined("the probe ended without an answer".into()),
            },
            started,
        );
        let decided = result
            .ok_or(Left::OutOfReach)
            .and_then(Found::of)
            .and_then(|found| self.decide(found, &sources));
        if let Ok(Ok(_)) = &decided {
            output.adopt_at(path, started);
        }
        decided
    }

    /// The result `found` gives a check whose own run loaded `sources`: a probe's answer
    /// adopted through the check's gate, or the stop a dispute leaves
    fn decide(&self, found: Found, sources: &Arc<SourceDeps>) -> Result<Settled, Left> {
        // the probe loaded the spec apart from the check's own run, so its finding stands only
        // where both loaded the same text
        if found.sources() != Some(sources) {
            return Err(Left::SourcesChanged);
        }
        match found {
            Found::Dispute(stop, _) => Ok(Err(stop)),
            Found::Answer(probe) => match self.effects.adopt(*probe) {
                Ok(ProbeAnswer::Settled(done)) => Ok(Ok(Completion::settled(*done))),
                Ok(ProbeAnswer::Finished(done)) => Ok(Ok(Completion::finished(*done))),
                Err(_) => Err(Left::HadEffects),
            },
        }
    }

    /// Gives the probe up as the search that answers the check starts, compiled or on a GPU
    pub(crate) fn promote(&mut self, output: &mut report::Output) {
        match self.policy {
            RacePolicy::FirstWins => {
                if let Some(contender) = self.contender.take() {
                    let why = "still searching when the compiled model was ready".into();
                    output.outrun(Outrun::Promoted(why), contender.probe.started);
                }
            }
            RacePolicy::Named(_) | RacePolicy::CompareBoth => {}
        }
    }

    /// Gives up a probe when a warm compiled image is ready, unless [`RacePolicy::CompareBoth`]
    /// requires both engines to finish
    pub(crate) fn give_up_for_warm_cache(&mut self) {
        match self.policy {
            RacePolicy::FirstWins | RacePolicy::Named(_) => self.contender = None,
            RacePolicy::CompareBoth => {}
        }
    }

    /// Gives up a probe the check has no use for, whatever it would find
    pub(crate) fn give_up(&mut self) {
        self.contender = None;
    }

    /// Under [`RacePolicy::CompareBoth`], waits for the running tier-0 probe to finish and
    /// compares its outcome against `compiled`, recording typed comparison metadata and failing
    /// with a mismatch fault on any disagreement
    pub(crate) fn finish_compare(
        &mut self,
        compiled: Result<Completion, Stop>,
        output: &mut report::Output,
    ) -> Result<Completion, Stop> {
        match self.policy {
            RacePolicy::FirstWins | RacePolicy::Named(_) => return compiled,
            RacePolicy::CompareBoth => {}
        }
        let Some(contender) = self.contender.take() else {
            return Err(Stop::Fault(format!(
                "{ENV_POLICY}=compare-both has no tier-0 probe to compare the compiled engine with"
            )));
        };
        let Contender { probe, sources, .. } = contender;
        let started = probe.started;
        let result = probe.answer.recv().ok();
        let elapsed = started.elapsed();
        let tier0 = Tier0Snapshot::of(result, &sources, elapsed);
        let (report, mismatch) = reconcile_compare(
            tier0,
            CompiledSnapshot::of(&compiled, output.answered_path()),
        );
        output.record_comparison(report);
        match mismatch {
            None => compiled,
            Some(message) => Err(Stop::Fault(message)),
        }
    }
}

/// Watches a check's race while the compiler pipeline works, stopping compilation as soon as the
/// probe decides the check or its compile deadline runs out while the probe is still running
pub(crate) struct CompileWatch<'a> {
    race: RefCell<&'a mut Race>,
    output: RefCell<&'a mut report::Output>,
    /// How the probe ended while the compiler worked
    ended: RefCell<Option<Result<Settled, Left>>>,
}

impl<'a> CompileWatch<'a> {
    pub(crate) fn new(race: &'a mut Race, output: &'a mut report::Output) -> Self {
        Self {
            race: RefCell::new(race),
            output: RefCell::new(output),
            ended: RefCell::new(None),
        }
    }

    /// Extracts the settled tier-0 result if compilation was halted by [`Halt::Answered`]
    pub(crate) fn into_settled(self) -> Option<Settled> {
        self.ended.into_inner()?.ok()
    }
}

impl CompileControl for CompileWatch<'_> {
    fn poll(&self) -> ControlFlow<Halt> {
        let mut race = self.race.borrow_mut();
        match race.policy {
            RacePolicy::FirstWins => {}
            RacePolicy::Named(_) | RacePolicy::CompareBoth => return ControlFlow::Continue(()),
        }
        let mut ended = self.ended.borrow_mut();
        if let Some(finished) = race.finished(&mut self.output.borrow_mut()) {
            *ended = Some(finished);
        }
        if let Some(Ok(_)) = &*ended {
            return ControlFlow::Break(Halt::Answered);
        }
        if race.past_deadline() {
            return ControlFlow::Break(Halt::Deadline);
        }
        ControlFlow::Continue(())
    }
}

/// Comparable verdict identity across tier 0 and compiled engines
#[derive(Clone, Debug, PartialEq, Eq)]
enum VerdictKey {
    Passed,
    NoNextAction,
    Violated(String),
    InvariantError(String),
    Deadlock,
    PropertyViolated(warpspec_interp::PropertyKind, String),
    NextError,
    LivenessError(String),
    InitError,
    Assumption,
    LivenessViolated(String),
    InitPropertyError(String),
    InitTemporalError(String),
    ActionPropertyError(String),
    TemporalError(String),
    SpecError,
    Continued,
}

impl VerdictKey {
    fn of(verdict: &warpspec_interp::Verdict) -> Self {
        use warpspec_interp::Verdict;
        match verdict {
            Verdict::Passed => Self::Passed,
            Verdict::NoNextAction => Self::NoNextAction,
            Verdict::Violated { invariant } => Self::Violated(invariant.clone()),
            Verdict::InvariantError { invariant, .. } => Self::InvariantError(invariant.clone()),
            Verdict::Deadlock => Self::Deadlock,
            Verdict::PropertyViolated { kind, property } => {
                Self::PropertyViolated(*kind, property.clone())
            }
            Verdict::NextError { .. } => Self::NextError,
            Verdict::LivenessError { atom, .. } => Self::LivenessError(atom.clone()),
            Verdict::InitError { .. } => Self::InitError,
            Verdict::Assumption { .. } => Self::Assumption,
            Verdict::LivenessViolated { property, .. } => Self::LivenessViolated(property.clone()),
            Verdict::InitPropertyError { atom, .. } => Self::InitPropertyError(atom.clone()),
            Verdict::InitTemporalError { atom, .. } => Self::InitTemporalError(atom.clone()),
            Verdict::ActionPropertyError { property, .. } => {
                Self::ActionPropertyError(property.clone())
            }
            Verdict::TemporalError { property, .. } => Self::TemporalError(property.clone()),
            Verdict::SpecError { .. } => Self::SpecError,
            Verdict::Continued(_) => Self::Continued,
        }
    }

    fn tag(verdict: &warpspec_interp::Verdict) -> &'static str {
        use warpspec_interp::Verdict;
        match verdict {
            Verdict::Passed => "passed",
            Verdict::NoNextAction => "no_next_action",
            Verdict::Violated { .. } => "violated",
            Verdict::InvariantError { .. } => "invariant_error",
            Verdict::Deadlock => "deadlock",
            Verdict::PropertyViolated { .. } => "property_violated",
            Verdict::NextError { .. } => "next_error",
            Verdict::LivenessError { .. } => "liveness_error",
            Verdict::InitError { .. } => "init_error",
            Verdict::Assumption { .. } => "assumption",
            Verdict::LivenessViolated { .. } => "liveness_violated",
            Verdict::InitPropertyError { .. } => "init_property_error",
            Verdict::InitTemporalError { .. } => "init_temporal_error",
            Verdict::ActionPropertyError { .. } => "action_property_error",
            Verdict::TemporalError { .. } => "temporal_error",
            Verdict::SpecError { .. } => "spec_error",
            Verdict::Continued(_) => "continued",
        }
    }

    /// Whether the verdict explored the entire reachable state space, so distinct, generated,
    /// and depth counts must match exactly between tier 0 and compiled engines
    fn checks_full_counts(verdict: &warpspec_interp::Verdict) -> bool {
        use warpspec_interp::Verdict;
        match verdict {
            Verdict::Passed | Verdict::LivenessViolated { .. } => true,
            Verdict::NoNextAction
            | Verdict::Violated { .. }
            | Verdict::InvariantError { .. }
            | Verdict::Deadlock
            | Verdict::PropertyViolated { .. }
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::InitError { .. }
            | Verdict::Assumption { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::TemporalError { .. }
            | Verdict::SpecError { .. }
            | Verdict::Continued(_) => false,
        }
    }
}

fn counts_of(stats: Option<&warpspec_interp::Stats>) -> Option<CompareCounts> {
    stats.map(|s| CompareCounts {
        distinct: s.distinct,
        generated: s.generated,
        depth: s.depth,
    })
}

fn is_maybe_eval(stop: &Stop) -> bool {
    match stop {
        Stop::MaybeEval(_) => true,
        Stop::Startup { stop, .. } => is_maybe_eval(stop),
        Stop::Limit(_)
        | Stop::Memory(_)
        | Stop::Unsupported(_)
        | Stop::TableFull(_)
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

fn classify_tier0_stop(stop: &Stop) -> Tier0CompareOutcome {
    match stop {
        Stop::MaybeEval(_) => Tier0CompareOutcome::Dispute,
        Stop::Startup { stop, .. } => classify_tier0_stop(stop),
        Stop::Limit(_) | Stop::Memory(_) | Stop::TableFull(_) => Tier0CompareOutcome::Limit,
        Stop::Unsupported(_) => Tier0CompareOutcome::Unsupported,
        Stop::Fault(_) => Tier0CompareOutcome::Fault,
        Stop::InvariantLevel { .. }
        | Stop::Tautology
        | Stop::Spec(_)
        | Stop::NumberTooBig { .. }
        | Stop::OversizedCfgSet(_)
        | Stop::Config(_)
        | Stop::ConfigFile(..)
        | Stop::MissingNext
        | Stop::ConstantCheck { .. } => Tier0CompareOutcome::Stopped,
    }
}

/// Extracted comparison data for a single engine answer
#[derive(Clone, Debug)]
struct AnswerDigest {
    key: VerdictKey,
    tag: &'static str,
    full_counts: bool,
    counts: Option<CompareCounts>,
    postconditions: warpspec_interp::Postconditions,
}

impl AnswerDigest {
    fn of(
        verdict: &warpspec_interp::Verdict,
        stats: Option<&warpspec_interp::Stats>,
        postconditions: &warpspec_interp::Postconditions,
    ) -> Self {
        Self {
            key: VerdictKey::of(verdict),
            tag: VerdictKey::tag(verdict),
            full_counts: VerdictKey::checks_full_counts(verdict),
            counts: counts_of(stats),
            postconditions: postconditions.clone(),
        }
    }
}

/// What the tier-0 probe produced when waited to completion under [`RacePolicy::CompareBoth`]
#[derive(Clone, Debug)]
struct Tier0Snapshot {
    outcome: Tier0CompareOutcome,
    answer: Option<AnswerDigest>,
    detail: Option<String>,
    elapsed: Duration,
}

impl Tier0Snapshot {
    fn of(
        result: Option<Result<Probe, ProbeFailure>>,
        expected_sources: &Arc<SourceDeps>,
        elapsed: Duration,
    ) -> Self {
        match result {
            Some(Ok(probe)) => {
                if probe.sources() != expected_sources {
                    return Self {
                        outcome: Tier0CompareOutcome::SourcesChanged,
                        answer: None,
                        detail: Some("tier-0 probe loaded different sources than the check".into()),
                        elapsed,
                    };
                }
                let (verdict, stats, post) = probe.answer_summary();
                let digest = AnswerDigest::of(verdict, stats, post);
                Self {
                    outcome: Tier0CompareOutcome::Answered,
                    answer: Some(digest),
                    detail: None,
                    elapsed,
                }
            }
            Some(Err(ProbeFailure::Reuse(why))) => Self {
                outcome: Tier0CompareOutcome::EffectsBlocked,
                answer: None,
                detail: Some(format!("tier-0 probe blocked by effect: {why:?}")),
                elapsed,
            },
            Some(Err(ProbeFailure::Cancelled)) => Self {
                outcome: Tier0CompareOutcome::Stopped,
                answer: None,
                detail: Some("tier-0 probe was cancelled".into()),
                elapsed,
            },
            Some(Err(ProbeFailure::Stopped { stop, sources })) => {
                if is_maybe_eval(&stop) {
                    if sources.as_ref() != Some(expected_sources) {
                        return Self {
                            outcome: Tier0CompareOutcome::SourcesChanged,
                            answer: None,
                            detail: Some(
                                "tier-0 probe disputed different sources than the check".into(),
                            ),
                            elapsed,
                        };
                    }
                    return Self {
                        outcome: Tier0CompareOutcome::Dispute,
                        answer: None,
                        detail: Some(stop.message().into_owned()),
                        elapsed,
                    };
                }
                Self {
                    outcome: classify_tier0_stop(&stop),
                    answer: None,
                    detail: Some(stop.message().into_owned()),
                    elapsed,
                }
            }
            None => Self {
                outcome: Tier0CompareOutcome::Stopped,
                answer: None,
                detail: Some("tier-0 probe ended without a result".into()),
                elapsed,
            },
        }
    }
}

struct CompiledSnapshot {
    outcome: CompiledCompareOutcome,
    answer: Option<AnswerDigest>,
    detail: Option<String>,
}

impl CompiledSnapshot {
    /// What the compiled engine gave the check whose `result` came by `path`. An answer the
    /// check's own interpreter run gave in its place is none of the compiled engine's
    fn of(result: &Result<Completion, Stop>, path: Option<&Path>) -> Self {
        match result {
            Ok(Completion::Answer(answer, _)) => {
                let declined = match path {
                    Some(Path::Device(..) | Path::Compiled(_)) => None,
                    Some(Path::InitialStates(why)) => Some(why.clone()),
                    Some(Path::Fallback(fallback)) => Some(fallback.why.clone()),
                    Some(Path::Interpreter) | None => Some("the interpreter answered".into()),
                };
                match declined {
                    None => Self {
                        outcome: CompiledCompareOutcome::Answered,
                        answer: Some(AnswerDigest::of(
                            answer.verdict(),
                            answer.stats(),
                            answer.post(),
                        )),
                        detail: None,
                    },
                    Some(why) => Self {
                        outcome: CompiledCompareOutcome::Declined,
                        answer: None,
                        detail: Some(why),
                    },
                }
            }
            Ok(Completion::Declined(declined)) => Self {
                outcome: CompiledCompareOutcome::Declined,
                answer: None,
                detail: Some(declined.why.clone()),
            },
            Ok(Completion::Overflow(_)) => Self {
                outcome: CompiledCompareOutcome::EncodingOverflow,
                answer: None,
                detail: Some("compiled search hit an encoding overflow".into()),
            },
            Ok(Completion::Encoding { name, limit }) => Self {
                outcome: CompiledCompareOutcome::EncodingOverflow,
                answer: None,
                detail: Some(format!("compiled encoding limit on {name}: {limit}")),
            },
            Ok(Completion::RunnerEncoding { message, .. }) => Self {
                outcome: CompiledCompareOutcome::EncodingOverflow,
                answer: None,
                detail: Some(message.clone()),
            },
            Ok(Completion::RunnerFault(message)) => Self {
                outcome: CompiledCompareOutcome::Fault,
                answer: None,
                detail: Some(message.clone()),
            },
            Ok(Completion::NoCargo) => Self {
                outcome: CompiledCompareOutcome::NoCargo,
                answer: None,
                detail: Some("cargo is unavailable to build the compiled runner".into()),
            },
            Ok(Completion::Paused(_)) => Self {
                outcome: CompiledCompareOutcome::Paused,
                answer: None,
                detail: Some("compiled search paused at a checkpoint".into()),
            },
            Err(stop) => Self {
                outcome: CompiledCompareOutcome::Stopped,
                answer: None,
                detail: Some(stop.message().into_owned()),
            },
        }
    }
}

/// Compares the completed tier-0 and compiled snapshots, returning typed comparison metadata
/// and an explicit mismatch fault message when the two engines disagree
fn reconcile_compare(
    tier0: Tier0Snapshot,
    compiled: CompiledSnapshot,
) -> (CompareReport, Option<String>) {
    let tier0_side = Tier0CompareSide {
        outcome: tier0.outcome,
        verdict: tier0.answer.as_ref().map(|a| a.tag),
        counts: tier0.answer.as_ref().and_then(|a| a.counts),
        elapsed: tier0.elapsed,
    };
    let compiled_side = CompiledCompareSide {
        outcome: compiled.outcome,
        verdict: compiled.answer.as_ref().map(|a| a.tag),
        counts: compiled.answer.as_ref().and_then(|a| a.counts),
    };
    let (status, mismatch, message) = match (&tier0.answer, &compiled.answer) {
        (Some(t0), Some(comp)) => {
            if t0.key != comp.key {
                (
                    CompareStatus::Mismatch,
                    Some(CompareMismatch::Verdict),
                    Some(format!(
                        "tier-0 and compiled engines disagreed on verdict: tier0={:?}, compiled={:?}",
                        t0.key, comp.key
                    )),
                )
            } else if t0.full_counts && t0.counts != comp.counts {
                (
                    CompareStatus::Mismatch,
                    Some(CompareMismatch::Counts),
                    Some(format!(
                        "tier-0 and compiled engines disagreed on counts: tier0={:?}, compiled={:?}",
                        t0.counts, comp.counts
                    )),
                )
            } else if t0.postconditions != comp.postconditions {
                (
                    CompareStatus::Mismatch,
                    Some(CompareMismatch::Postcondition),
                    Some("tier-0 and compiled engines disagreed on postcondition outcomes".into()),
                )
            } else {
                (CompareStatus::Agreed, None, None)
            }
        }
        (Some(t0), None) => {
            let detail = compiled.detail.as_deref().unwrap_or("no compiled answer");
            (
                CompareStatus::Mismatch,
                Some(CompareMismatch::CompiledUnanswered),
                Some(format!(
                    "tier-0 answered ({}) while compiled engine did not ({:?}: {detail})",
                    t0.tag, compiled.outcome
                )),
            )
        }
        (None, Some(comp)) => {
            let detail = tier0.detail.as_deref().unwrap_or("no tier-0 answer");
            let kind = match tier0.outcome {
                Tier0CompareOutcome::Dispute => CompareMismatch::Dispute,
                Tier0CompareOutcome::SourcesChanged => CompareMismatch::SourcesChanged,
                Tier0CompareOutcome::Answered
                | Tier0CompareOutcome::EffectsBlocked
                | Tier0CompareOutcome::Limit
                | Tier0CompareOutcome::Unsupported
                | Tier0CompareOutcome::Fault
                | Tier0CompareOutcome::Stopped => CompareMismatch::Tier0Unanswered,
            };
            (
                CompareStatus::Mismatch,
                Some(kind),
                Some(format!(
                    "compiled engine answered ({}) while tier-0 did not ({:?}: {detail})",
                    comp.tag, tier0.outcome
                )),
            )
        }
        (None, None) => (CompareStatus::BothStopped, None, None),
    };
    (
        CompareReport {
            status,
            mismatch,
            tier0: tier0_side,
            compiled: compiled_side,
        },
        message,
    )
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
    use crate::dispatch::Engine;
    use crate::dispatch::plan::test_support::may_interpret;
    use crate::request::{Cuda, CudaBackend};

    /// The policy of a plain breadth-first check on `backend`, and the backend it leaves
    fn resolved(
        backend: Backend,
        env: &impl Fn(&str) -> Option<OsString>,
    ) -> Result<(Backend, RacePolicy), String> {
        RacePolicy::resolve(
            &Asked {
                backend,
                mode: &crate::request::Mode::Bfs,
                storage: &crate::request::Storage {
                    table: crate::request::Table::Growing,
                    spill: None,
                    live_spill_ram: None,
                },
                compile: &warpspec_gen::pipeline::CompileOptions::default(),
                features: &crate::request::Features::default(),
                dumps: &crate::request::dumps::Dumps::default(),
            },
            env,
        )
    }

    fn plan(backend: Backend, vars: &[(&str, &str)]) -> Option<Plan> {
        let env = |key: &str| {
            vars.iter()
                .find(|(k, _)| *k == key)
                .map(|(_, v)| OsString::from(v))
        };
        let (_, policy) = resolved(backend, &env).expect("valid policy");
        Plan::of(policy, &env)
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
            cuda: Cuda {
                compiler: Some(CudaBackend::Ptx),
                ..Cuda::default()
            },
        };
        assert_eq!(plan(automatic, &[]), racing);
        assert_eq!(
            plan(
                Backend::Automatic {
                    cpu: Cpu::Auto,
                    cuda: Cuda::default(),
                },
                &[]
            ),
            racing
        );
        for explicit in [Cpu::Jit, Cpu::Rustc, Cpu::Interp] {
            assert_eq!(plan(Backend::Cpu(explicit), &[]), None);
            let automatic = Backend::Automatic {
                cpu: explicit,
                cuda: Cuda::default(),
            };
            assert_eq!(plan(automatic, &[]), None);
        }
        assert_eq!(
            plan(
                Backend::Gpu {
                    cuda: Cuda::default()
                },
                &[]
            ),
            None
        );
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
                cuda: Cuda::default(),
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
    fn a_comparison_without_a_probe_is_a_fault() {
        let effects = CheckEffects::new().unwrap();
        let mut race = Race::without_probe(&effects);
        let answer = || {
            Ok(Completion::declined(
                "the compiled engine's own answer".into(),
            ))
        };
        let mut output = report::Output::default();
        assert!(matches!(
            race.finish_compare(answer(), &mut output),
            Ok(Completion::Declined(_))
        ));
        race.policy = RacePolicy::CompareBoth;
        assert!(matches!(
            race.finish_compare(answer(), &mut output),
            Err(Stop::Fault(why)) if why.contains("no tier-0 probe")
        ));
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
            Ok(Found::Dispute(Stop::MaybeEval(why), None)) if why == "unsettled"
        ));
        assert!(matches!(
            stopped(Stop::Startup {
                stop: Box::new(Stop::MaybeEval("unsettled".into())),
                prints: Vec::new(),
                warned: vec!["Inv".into()],
            }),
            Ok(Found::Dispute(Stop::MaybeEval(why), None)) if why == "unsettled"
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
            assert!(matches!(stopped(stop), Err(Left::OutOfReach)), "{shown}");
        }
        assert!(matches!(
            Found::of(Err(ProbeFailure::Cancelled)),
            Err(Left::GivenUp)
        ));
        let refused = warpspec_abi::ReuseBlockedReason::Denied(warpspec_abi::DeniedEffect::Print);
        assert!(matches!(
            Found::of(Err(ProbeFailure::Reuse(refused))),
            Err(Left::HadEffects)
        ));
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

    /// Why the probe left the check, if it did, when the probe loaded the spec, `edit` changed
    /// it, the check's own run loaded it and `restore` changed it again before the check looked
    fn raced(
        (spec, cfg): (&std::path::Path, &std::path::Path),
        edit: impl FnOnce(),
        restore: impl FnOnce(),
    ) -> Option<Left> {
        let effects = CheckEffects::new().unwrap();
        let probe = Probe::run(effects.probe_ledger(), spec, cfg, probe_config())
            .expect("an effect-free answer");
        edit();
        let (mut race, tx) = race_with_channel(&effects, spec, cfg);
        restore();
        tx.send(Ok(probe)).unwrap();
        let mut output = test_output(spec);
        let ended = race.finished(&mut output).expect("the probe ended");
        assert!(!race.is_running());
        match ended {
            Ok(settled) => {
                assert!(matches!(settled, Ok(Completion::Answer(..))));
                None
            }
            Err(left) => Some(left),
        }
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

        assert_eq!(raced(paths, || {}, || {}), None);
        // both loaded the same text, so a later edit does not void the probe
        let later = || write("Lib.tla", "---- MODULE Lib ----\nK == 1\n====\n");
        assert_eq!(raced(paths, || {}, later), None);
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
            let left = raced(paths, || write(name, &edited), || write(name, original));
            assert_eq!(left, Some(Left::SourcesChanged), "{name}");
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
        let left = raced((&spec, &cfg), || copy("Naturals"), || remove("Naturals"));
        assert_eq!(left, Some(Left::SourcesChanged));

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
            assert!(matches!(
                race.finished(&mut output),
                Some(Err(Left::SourcesChanged))
            ));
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

    /// Puts the compile deadline beside a probe that is still running in the past
    fn expire(race: &mut Race) {
        let contender = race.contender.as_mut().expect("a running probe");
        contender.deadline = Some(Instant::now() - Duration::from_secs(1));
    }

    /// Why the probe `watch` saw end left the check
    fn left(watch: CompileWatch<'_>) -> Left {
        match watch.ended.into_inner() {
            Some(Err(left)) => left,
            Some(Ok(_)) => panic!("the probe settled the check"),
            None => panic!("the probe did not end"),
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
        race_with_channel_policy(RacePolicy::FirstWins, effects, spec, cfg)
    }

    fn race_with_channel_policy(
        policy: RacePolicy,
        effects: &Arc<CheckEffects>,
        spec: &std::path::Path,
        cfg: &std::path::Path,
    ) -> (Race, mpsc::SyncSender<Result<Probe, ProbeFailure>>) {
        let (tx, answer) = mpsc::sync_channel(1);
        let starting = Starting {
            policy,
            effects: Arc::clone(effects),
            probe: Some(Box::new(Running {
                cancel: Cancel::default(),
                started: Instant::now(),
                head_start: Duration::from_millis(MAX_MS),
                answer,
            })),
        };
        (
            starting.beside(&loaded(spec, cfg), Some(may_interpret())),
            tx,
        )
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

        let watch = CompileWatch::new(&mut race, &mut output);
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
        assert!(matches!(settled, Ok(Completion::Answer(..))));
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
        expire(&mut race);
        let watch = CompileWatch::new(&mut race, &mut output);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert_eq!(left(watch), Left::HadEffects);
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

        expire(&mut race);
        let watch = CompileWatch::new(&mut race, &mut output);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert_eq!(left(watch), Left::HadEffects);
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

        expire(&mut race);
        let watch = CompileWatch::new(&mut race, &mut output);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert_eq!(left(watch), Left::SourcesChanged);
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

        let watch = CompileWatch::new(&mut race, &mut output);
        assert_eq!(watch.poll(), ControlFlow::Break(Halt::Answered));
        let settled = watch.into_settled().expect("disputed stop");
        assert!(matches!(settled, Err(Stop::MaybeEval(why)) if why == "disputed eval"));
        assert!(!race.is_running());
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

        expire(&mut race);
        let watch = CompileWatch::new(&mut race, &mut output);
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
        expire(&mut race);
        let watch = CompileWatch::new(&mut race, &mut output);
        assert_eq!(watch.poll(), ControlFlow::Break(Halt::Deadline));
        assert!(watch.into_settled().is_none());
        assert!(race.is_running());

        // step 2: probe subsequently hits its state limit without an answer -> RetryCompiled
        tx.send(Err(ProbeFailure::Stopped {
            stop: Stop::Limit("more than 100 distinct states".into()),
            sources: None,
        }))
        .unwrap();
        let outcome = race.wait_after_deadline(&mut output);
        assert!(matches!(outcome, DeadlineOutcome::RetryCompiled));
        assert!(!race.is_running());

        // step 3: once ended as OutOfReach, a watch never fires Halt::Deadline again
        let watch = CompileWatch::new(&mut race, &mut output);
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
        expire(&mut race);
        let watch = CompileWatch::new(&mut race, &mut output);
        assert_eq!(watch.poll(), ControlFlow::Continue(()));
        assert_eq!(left(watch), Left::OutOfReach);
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

        expire(&mut race);
        // warm cache path gives up tier 0 before compilation starts
        race.give_up();
        assert!(!race.is_running());

        let watch = CompileWatch::new(&mut race, &mut output);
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

        let outcome = race.wait_after_deadline(&mut output);
        handle.join().unwrap();
        assert!(matches!(
            outcome,
            DeadlineOutcome::Settled(settled) if matches!(*settled, Ok(Completion::Answer(..)))
        ));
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
            let outcome = race.wait_after_deadline(&mut output);
            assert!(matches!(outcome, DeadlineOutcome::RetryCompiled));
            assert!(!race.is_running());
        }

        // disconnected channel and idle race also retry compiled
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) = race_with_channel(&effects, &spec, &cfg);
        let mut output = test_output(&spec);
        drop(tx);
        assert!(matches!(
            race.wait_after_deadline(&mut output),
            DeadlineOutcome::RetryCompiled
        ));
        assert!(!race.is_running());

        let mut idle = Race::without_probe(&effects);
        assert!(matches!(
            idle.wait_after_deadline(&mut output),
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
            race.wait_after_deadline(&mut output),
            DeadlineOutcome::FallbackToInterp(_)
        ));
        assert!(!race.is_running());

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
            race2.wait_after_deadline(&mut output2),
            DeadlineOutcome::FallbackToInterp(_)
        ));
        assert!(!race2.is_running());
    }

    #[test]
    fn race_policy_parses_all_modes_and_rejects_invalid_values() {
        let lookup = |vars: &[(&str, &str)]| {
            let owned: Vec<(String, OsString)> = vars
                .iter()
                .map(|(k, v)| ((*k).to_owned(), OsString::from(v)))
                .collect();
            move |key: &str| owned.iter().find(|(k, _)| k == key).map(|(_, v)| v.clone())
        };
        assert_eq!(RacePolicy::parse_env(&lookup(&[])), Ok(None));
        assert_eq!(
            RacePolicy::parse_env(&lookup(&[(ENV_POLICY, "   ")])),
            Ok(None)
        );
        for (raw, expected) in [
            ("first-wins", RacePolicy::FirstWins),
            (" FIRST-WINS ", RacePolicy::FirstWins),
            ("tier0-only", RacePolicy::Named(RaceEngine::Tier0)),
            ("compiled-only", RacePolicy::Named(RaceEngine::Compiled)),
            ("compare-both", RacePolicy::CompareBoth),
            ("Compare-Both", RacePolicy::CompareBoth),
        ] {
            let parsed = RacePolicy::parse_env(&lookup(&[(ENV_POLICY, raw)]));
            assert_eq!(parsed, Ok(Some(expected)), "{raw:?}");
            // exhaustive check over all 3 policy variants with no wildcard arm
            let wire = match expected {
                RacePolicy::FirstWins => "first_wins",
                RacePolicy::Named(RaceEngine::Tier0) => "tier0_only",
                RacePolicy::Named(RaceEngine::Compiled) => "compiled_only",
                RacePolicy::CompareBoth => "compare_both",
            };
            assert_eq!(expected.as_wire(), wire);
        }
        for invalid in [
            "both",
            "compare_both",
            "first",
            "off",
            "on",
            "race",
            "tier0",
            "compiled",
        ] {
            let err = RacePolicy::parse_env(&lookup(&[(ENV_POLICY, invalid)]))
                .expect_err("invalid policy must fail");
            assert!(err.contains(ENV_POLICY), "{invalid}: {err}");
        }
    }

    #[test]
    fn race_policy_resolution_covers_all_variants_and_rejects_conflicts() {
        let resolve = |backend: Backend, vars: &[(&str, &str)]| {
            resolved(backend, &|key| {
                vars.iter()
                    .find(|(k, _)| *k == key)
                    .map(|(_, v)| OsString::from(v))
            })
            .map(|(_, policy)| policy)
        };
        let auto_cpu = Backend::Cpu(Cpu::Auto);
        assert_eq!(resolve(auto_cpu, &[]), Ok(RacePolicy::FirstWins));
        assert_eq!(
            resolve(auto_cpu, &[(ENV, "off")]),
            Ok(RacePolicy::Named(RaceEngine::Compiled))
        );
        assert_eq!(
            resolve(auto_cpu, &[(ENV_POLICY, "first-wins")]),
            Ok(RacePolicy::FirstWins)
        );
        assert_eq!(
            resolve(auto_cpu, &[(ENV_POLICY, "tier0-only")]),
            Ok(RacePolicy::Named(RaceEngine::Tier0))
        );
        assert_eq!(
            resolve(auto_cpu, &[(ENV_POLICY, "compiled-only")]),
            Ok(RacePolicy::Named(RaceEngine::Compiled))
        );
        assert_eq!(
            resolve(auto_cpu, &[(ENV_POLICY, "compare-both")]),
            Ok(RacePolicy::CompareBoth)
        );
        // explicit ENV_POLICY overrides legacy WARPSPEC_TIER0=off
        assert_eq!(
            resolve(auto_cpu, &[(ENV, "off"), (ENV_POLICY, "compare-both")]),
            Ok(RacePolicy::CompareBoth)
        );
        assert_eq!(
            resolve(auto_cpu, &[(ENV, "off"), (ENV_POLICY, "first-wins")]),
            Ok(RacePolicy::FirstWins)
        );
        // explicit compiled backends map to Named(Compiled) unless compare-both is requested
        assert_eq!(
            resolve(Backend::Cpu(Cpu::Jit), &[]),
            Ok(RacePolicy::Named(RaceEngine::Compiled))
        );
        assert_eq!(
            resolve(Backend::Cpu(Cpu::Jit), &[(ENV_POLICY, "compare-both")]),
            Ok(RacePolicy::CompareBoth)
        );
        assert_eq!(
            resolve(Backend::Cpu(Cpu::Interp), &[]),
            Ok(RacePolicy::Named(RaceEngine::Tier0))
        );
        assert_eq!(
            resolve(Backend::Cpu(Cpu::Interp), &[(ENV_POLICY, "tier0-only")]),
            Ok(RacePolicy::Named(RaceEngine::Tier0))
        );
        // conflicting backend and explicit policy are rejected
        assert!(resolve(Backend::Cpu(Cpu::Interp), &[(ENV_POLICY, "compare-both")]).is_err());
        assert!(resolve(Backend::Cpu(Cpu::Interp), &[(ENV_POLICY, "compiled-only")]).is_err());
        assert!(resolve(Backend::Cpu(Cpu::Jit), &[(ENV_POLICY, "tier0-only")]).is_err());
        assert!(
            resolve(
                Backend::Gpu {
                    cuda: Cuda::default()
                },
                &[(ENV_POLICY, "tier0-only")]
            )
            .is_err()
        );
        // naming tier 0 leaves no other engine for a later route to choose
        for (automatic, interpreter) in [
            (auto_cpu, Backend::Cpu(Cpu::Interp)),
            (
                Backend::Automatic {
                    cpu: Cpu::Auto,
                    cuda: Cuda::default(),
                },
                Backend::Automatic {
                    cpu: Cpu::Interp,
                    cuda: Cuda::default(),
                },
            ),
        ] {
            let named = |policy: &'static str| {
                resolved(automatic, &|key| {
                    (key == ENV_POLICY).then(|| OsString::from(policy))
                })
                .map(|(backend, _)| backend)
            };
            assert_eq!(named("tier0-only"), Ok(interpreter));
            assert_eq!(named("first-wins"), Ok(automatic));
            assert_eq!(named("compiled-only"), Ok(automatic));
            assert_eq!(named("compare-both"), Ok(automatic));
        }
        // Plan::of handles all 3 policy variants cleanly
        for policy in [
            RacePolicy::FirstWins,
            RacePolicy::Named(RaceEngine::Tier0),
            RacePolicy::Named(RaceEngine::Compiled),
            RacePolicy::CompareBoth,
        ] {
            let p = Plan::of(policy, &|_| None);
            match policy {
                RacePolicy::FirstWins => assert_eq!(
                    p,
                    Some(Plan {
                        head_start: Duration::from_millis(MAX_MS),
                        reach: Reach::Race,
                    })
                ),
                RacePolicy::Named(RaceEngine::Tier0 | RaceEngine::Compiled) => {
                    assert_eq!(p, None)
                }
                RacePolicy::CompareBoth => assert_eq!(
                    p,
                    Some(Plan {
                        head_start: Duration::ZERO,
                        reach: Reach::Race,
                    })
                ),
            }
        }
    }

    #[test]
    fn compare_both_does_not_cancel_probe_or_halt_compilation_early() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) =
            race_with_channel_policy(RacePolicy::CompareBoth, &effects, &spec, &cfg);
        let mut output = test_output(&spec);
        let probe = Probe::run(effects.probe_ledger(), &spec, &cfg, probe_config())
            .expect("effect-free probe answer");
        tx.send(Ok(probe)).unwrap();

        assert!(race.is_comparing());
        assert!(race.is_running());

        // even with a finished probe ready on the channel, CompareBoth must not adopt early or
        // halt compilation
        {
            let watch = CompileWatch::new(&mut race, &mut output);
            assert_eq!(watch.poll(), ControlFlow::Continue(()));
            assert!(watch.into_settled().is_none());
        }
        assert!(race.look(&mut output).is_none());
        assert!(race.cold(&mut output).is_none());
        assert!(race.before_search(&mut output).is_none());
        race.promote(&mut output);
        race.give_up_for_warm_cache();
        assert!(race.is_running());
        assert!(race.is_comparing());
        // effect gate stays unclaimed because probe was never adopted
        assert!(effects.is_unclaimed());

        // finish_compare reconciles both completed engines and accepts the matching compiled answer
        let compiled_report = run_interp_report(&spec, &cfg);
        let compiled = Ok(Completion::finished(compiled_report));
        output.start(Path::Compiled(Engine::Jit));
        let final_out = race.finish_compare(compiled, &mut output);
        assert!(final_out.is_ok());
        assert!(!race.is_running());
        assert!(effects.is_unclaimed());
    }

    fn run_interp_report(
        spec: &std::path::Path,
        cfg: &std::path::Path,
    ) -> warpspec_interp::FinalReport {
        let effects = CheckEffects::new().unwrap();
        let config = RunConfig {
            grant: effects.grant(),
            limits: Limits::default(),
            options: Options::default(),
        };
        warpspec_interp::startup(spec, cfg, config, |out| {
            let warpspec_interp::StartupOutcome::Ready(ready) = out else {
                panic!("expected ready search");
            };
            let (run, exit) = ready.search()?;
            run.finish(exit)
        })
        .expect("interp run")
    }

    #[test]
    fn compare_both_catches_verdict_counts_and_unanswered_mismatches() {
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = write_simple_spec(
            dir.path(),
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        );
        let sources = loaded(&spec, &cfg);

        // 1. Verdict mismatch: tier-0 Passed vs compiled Violated
        let effects = CheckEffects::new().unwrap();
        let probe = Probe::run(effects.probe_ledger(), &spec, &cfg, probe_config()).unwrap();
        let mut wrong_verdict = run_interp_report(&spec, &cfg);
        wrong_verdict.report.verdict = warpspec_interp::Verdict::Violated {
            invariant: "Inv".into(),
        };
        let (mut race, tx) =
            race_with_channel_policy(RacePolicy::CompareBoth, &effects, &spec, &cfg);
        let mut output = test_output(&spec);
        tx.send(Ok(probe)).unwrap();
        output.start(Path::Compiled(Engine::Jit));
        let err = race
            .finish_compare(Ok(Completion::finished(wrong_verdict)), &mut output)
            .err()
            .expect("verdict mismatch must fail");
        assert!(matches!(err, Stop::Fault(_)), "{err:?}");
        let tier0_json = report::test_support::tier0_json(&output, true).expect("compare metadata");
        assert_eq!(tier0_json["policy"], "compare_both");
        assert_eq!(tier0_json["compare"]["status"], "mismatch");
        assert_eq!(tier0_json["compare"]["mismatch"], "verdict");
        assert!(tier0_json["compare"]["tier0"].get("verdict").is_none());
        assert!(tier0_json["compare"]["tier0"].get("counts").is_none());

        // 2. Counts mismatch: both Passed, different distinct count
        let effects = CheckEffects::new().unwrap();
        let probe = Probe::run(effects.probe_ledger(), &spec, &cfg, probe_config()).unwrap();
        let mut wrong_counts = run_interp_report(&spec, &cfg);
        wrong_counts.report.stats.distinct = 99;
        let (mut race, tx) =
            race_with_channel_policy(RacePolicy::CompareBoth, &effects, &spec, &cfg);
        let mut output = test_output(&spec);
        tx.send(Ok(probe)).unwrap();
        output.start(Path::Compiled(Engine::Jit));
        let err = race
            .finish_compare(Ok(Completion::finished(wrong_counts)), &mut output)
            .err()
            .expect("counts mismatch must fail");
        assert!(matches!(err, Stop::Fault(_)), "{err:?}");
        let tier0_json = report::test_support::tier0_json(&output, true).expect("compare metadata");
        assert_eq!(tier0_json["compare"]["status"], "mismatch");
        assert_eq!(tier0_json["compare"]["mismatch"], "counts");

        // 3. Compiled declined while tier-0 answered -> mismatch, never masked
        let effects = CheckEffects::new().unwrap();
        let probe = Probe::run(effects.probe_ledger(), &spec, &cfg, probe_config()).unwrap();
        let (mut race, tx) =
            race_with_channel_policy(RacePolicy::CompareBoth, &effects, &spec, &cfg);
        let mut output = test_output(&spec);
        tx.send(Ok(probe)).unwrap();
        let err = race
            .finish_compare(
                Ok(Completion::declined("unsupported construct".into())),
                &mut output,
            )
            .err()
            .expect("compiled decline while tier-0 answered must fail");
        assert!(matches!(err, Stop::Fault(_)), "{err:?}");
        let tier0_json = report::test_support::tier0_json(&output, true).expect("compare metadata");
        assert_eq!(tier0_json["compare"]["status"], "mismatch");
        assert_eq!(tier0_json["compare"]["mismatch"], "compiled_unanswered");
        assert_eq!(tier0_json["compare"]["tier0"]["outcome"], "answered");
        assert_eq!(tier0_json["compare"]["compiled"]["outcome"], "declined");

        // 4. Tier-0 dispute while compiled answered -> mismatch
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) =
            race_with_channel_policy(RacePolicy::CompareBoth, &effects, &spec, &cfg);
        let mut output = test_output(&spec);
        tx.send(Err(ProbeFailure::Stopped {
            stop: Stop::MaybeEval("disputed eval".into()),
            sources: Some(Arc::clone(&sources)),
        }))
        .unwrap();
        output.start(Path::Compiled(Engine::Jit));
        let err = race
            .finish_compare(
                Ok(Completion::finished(run_interp_report(&spec, &cfg))),
                &mut output,
            )
            .err()
            .expect("tier-0 dispute while compiled answered must fail");
        assert!(matches!(err, Stop::Fault(_)), "{err:?}");
        let tier0_json = report::test_support::tier0_json(&output, true).expect("compare metadata");
        assert_eq!(tier0_json["compare"]["status"], "mismatch");
        assert_eq!(tier0_json["compare"]["mismatch"], "dispute");
        assert_eq!(tier0_json["compare"]["tier0"]["outcome"], "dispute");
        assert_eq!(tier0_json["compare"]["compiled"]["outcome"], "answered");

        // 5. Both stopped -> returns compiled stop with BothStopped metadata
        let effects = CheckEffects::new().unwrap();
        let (mut race, tx) =
            race_with_channel_policy(RacePolicy::CompareBoth, &effects, &spec, &cfg);
        let mut output = test_output(&spec);
        tx.send(Err(ProbeFailure::Stopped {
            stop: Stop::Unsupported("not supported".into()),
            sources: Some(sources),
        }))
        .unwrap();
        let res = race.finish_compare(
            Ok(Completion::declined("compiled unsupported".into())),
            &mut output,
        );
        assert!(matches!(res, Ok(Completion::Declined(_))));
        let tier0_json = report::test_support::tier0_json(&output, true).expect("compare metadata");
        assert_eq!(tier0_json["compare"]["status"], "both_stopped");
        assert!(tier0_json["compare"]["mismatch"].is_null());
        assert_eq!(tier0_json["compare"]["tier0"]["outcome"], "unsupported");
        assert_eq!(tier0_json["compare"]["compiled"]["outcome"], "declined");
    }
}
