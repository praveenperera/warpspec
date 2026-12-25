//! Tier 0 beside the compiled CPU pipeline: an effect-free run of the interpreter that may
//! answer a cold default check before the native code is ready
//!
//! A check whose CPU engine is `auto` (alone with `--cpu`, or behind the GPU) starts a probe
//! ([`Probe`]) as the check begins, unless `WARPSPEC_TIER0` turns tier 0 off. The probe runs
//! with no effects: a print, a register write, a read of the host, a random draw, a file write
//! or a process each costs it its answer. The check has one effect gate ([`CheckEffects`]),
//! which issues the probe's ledger and grants the check's own machine its effects. The check
//! adopts an answer only through it, while the machine has made no effect, once the compiled
//! pipeline found no image of the model in the cache:
//!
//! - cold, after the probe's head start from the check's beginning
//! - before the compiled search, once the native code is built
//! - where the compiled pipeline declines the spec, after waiting for the probe
//!
//! The probe and the check's own run each load the spec, so the probe's finding stands only
//! where every source the loader reads (the spec, the cfg and each module they reach) still
//! holds what it held before either loaded it. A probe that met an evaluation error TLC may
//! raise later or not at all ([`Stop::MaybeEval`]) stops the check, which never accepts a
//! compiled pass in its place
//!
//! A warm check, whose cache holds the model's image, gives the probe up and searches
//! compiled, as do `--cpu-backend jit` and `rustc`, which start no probe;
//! `--cpu-backend interp` runs the interpreter alone. Only a plain breadth-first check starts
//! one: `--continue`, `--dfid`, random walks, checkpoints, dumps, coverage and the storage only
//! a compiled search has (`--compact`, `--spill`, `--frontier`) do not. A probe that stopped
//! otherwise, was given up or refused an effect leaves no part of an answer, so a stopped
//! report never carries one
//!
//! With `--cpu` the probe races the native build with no limit. Where a GPU may still take
//! the check, it is a cold check bounded by `WARPSPEC_TIER0_MAX_STATES` and
//! `WARPSPEC_TIER0_MAX_MS`, and it is given up as the GPU search starts

use std::ffi::OsString;
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, TryRecvError};
use std::time::{Duration, Instant};

use warpspec_abi::ProbeLedger;
use warpspec_interp::{
    Cancel, Limits, MemoryLimit, NoEffects, Options, ProbeAnswer, ProbeFailure, RunConfig, Stop,
};

use crate::cache::key::Sources;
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
/// Whether a `--cpu` probe races the native build with no limit: `on` or `off`. Unset, it
/// races unless [`ENV_MAX_STATES`] or [`ENV_MAX_MS`] asks for a bounded cold check
pub(crate) const ENV_RACE: &str = "WARPSPEC_TIER0_RACE";

/// A cold Cranelift check spends roughly 25 to 270 ms compiling before it searches, so a
/// 25 ms head start lets small specs finish on tier 0 while bounding the wait on fast JIT
/// workloads. The interpreter holds about 1 KB a distinct state, so the state limit also
/// caps a bounded probe's memory near 25 MB
const MAX_STATES: u64 = 25_000;
const MAX_MS: u64 = 25;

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
        let alone = match backend {
            Backend::Cpu(Cpu::Auto) => true,
            Backend::Automatic { cpu: Cpu::Auto, .. } => false,
            Backend::Cpu(Cpu::Jit | Cpu::Rustc | Cpu::Interp)
            | Backend::Automatic {
                cpu: Cpu::Jit | Cpu::Rustc | Cpu::Interp,
                ..
            }
            | Backend::Gpu { .. } => return None,
        };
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
        let reach = if race && alone {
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

/// What every source the loader resolves held as the race began, before the probe or the
/// check's own run loaded the spec: the spec, the cfg, each module they reach and the options
struct Inputs {
    spec: PathBuf,
    cfg: PathBuf,
    options: Options,
    digest: [u8; 32],
}

impl Inputs {
    fn read(spec: &std::path::Path, cfg: &std::path::Path, options: &Options) -> Option<Self> {
        let digest = Sources::read(spec, cfg, options).ok()?.digest();
        Some(Self {
            spec: spec.to_owned(),
            cfg: cfg.to_owned(),
            options: options.clone(),
            digest,
        })
    }

    /// Whether every source still holds what it held as the race began, so the probe and the
    /// check's own run, which both loaded in between, read the same input
    fn unchanged(&self) -> bool {
        Sources::read(&self.spec, &self.cfg, &self.options)
            .is_ok_and(|now| now.digest() == self.digest)
    }
}

/// A probe still running for this check
struct Running {
    cancel: Cancel,
    started: Instant,
    head_start: Duration,
    answer: Receiver<Result<Probe, ProbeFailure>>,
    inputs: Inputs,
}

/// What a probe that ended found for the check
enum Found {
    /// A complete, effect-free answer
    Answer(Box<Probe>),
    /// An evaluation error TLC may raise where the compiled search would pass, so the check
    /// stops rather than answer
    Dispute(Stop),
}

impl Found {
    /// What `result` finds, none where it leaves the check to its compiled pipeline or its own
    /// run
    fn of(result: Result<Probe, ProbeFailure>) -> Option<Self> {
        let stop = match result {
            Ok(probe) => return Some(Self::Answer(Box::new(probe))),
            Err(ProbeFailure::Reuse(_) | ProbeFailure::Cancelled) => return None,
            Err(ProbeFailure::Stopped(stop)) => stop,
        };
        Self::of_stop(stop)
    }

    fn of_stop(stop: Stop) -> Option<Self> {
        match stop {
            stop @ Stop::MaybeEval(_) => Some(Self::Dispute(stop)),
            // what startup warned of before it stopped says nothing of why
            Stop::Startup { stop, .. } => Self::of_stop(*stop),
            // past a limit of its own, or short of what the interpreter evaluates, the probe
            // knows nothing of TLC's answer, which the compiled pipeline or the check's own
            // run gives; a full `--slots` table fills the compiled checker's at the same state
            Stop::Limit(_) | Stop::Memory(_) | Stop::Unsupported(_) | Stop::TableFull(_) => None,
            // a probe that broke found nothing; an answer the compiled pipeline gives is
            // verified apart from it, and the check's own run meets the same fault itself
            Stop::Fault(_) => None,
            // the check's own startup, which ran on the same input, reports these
            Stop::InvariantLevel { .. }
            | Stop::Spec(_)
            | Stop::NumberTooBig { .. }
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
            | Stop::Spec(_)
            | Stop::NumberTooBig { .. }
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
        ProbeFailure::Stopped(stop) if limit(stop) => Outrun::Promoted(stop.message().into()),
        ProbeFailure::Stopped(stop) => Outrun::Declined(stop.message().into()),
    }
}

/// Tier 0's probe for one check, from its start until the check adopts its answer through the
/// check's one effect gate or gives it up. Dropping the race gives the probe up
pub(crate) struct Race {
    effects: Arc<CheckEffects>,
    probe: Option<Running>,
}

impl Race {
    /// The probe of `r` where `eligible` says the interpreter can answer it and its backend
    /// lets tier 0, started after the check's options are final and before the check's own run,
    /// which performs its effects through `effects`, loads the spec
    pub(crate) fn begin(r: &Request, eligible: bool, effects: &Arc<CheckEffects>) -> Self {
        let mut race = Self::without_probe(effects);
        if eligible && let Some(plan) = Plan::of(r.backend, &|key| std::env::var_os(key)) {
            race.probe = Running::start(effects.probe_ledger(), r, plan);
        }
        race
    }

    /// The race of a check no probe runs beside, which every step leaves to the check
    pub(crate) fn without_probe(effects: &Arc<CheckEffects>) -> Self {
        Self {
            effects: Arc::clone(effects),
            probe: None,
        }
    }

    /// The cache holds no image: what the probe found if it ends within its head start,
    /// counted from the check's beginning
    pub(crate) fn cold(&mut self, output: &mut report::Output) -> Option<Settled> {
        let running = self.probe.as_ref()?;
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
        let running = self.probe.as_ref()?;
        match running.answer.try_recv() {
            Ok(result) => self.settle(result, Path::Interpreter, output),
            Err(TryRecvError::Empty) => {
                self.promote(output);
                None
            }
            Err(TryRecvError::Disconnected) => self.lost(output),
        }
    }

    /// The compiled pipeline declined the spec for `why`, which the interpreter answers: what
    /// the probe found once it ends, none where it found nothing. A check that shows progress
    /// waits no longer than its first report takes, since only its own run gives counts
    pub(crate) fn fallback(&mut self, why: &str, output: &mut report::Output) -> Option<Settled> {
        let running = self.probe.as_ref()?;
        let ended = match output.first_report() {
            Some(first) => running.answer.recv_timeout(first),
            None => (running.answer.recv()).map_err(|_| RecvTimeoutError::Disconnected),
        };
        match ended {
            Ok(result) => self.settle(result, Path::Fallback(why.to_owned()), output),
            Err(RecvTimeoutError::Timeout) => {
                self.give_up();
                None
            }
            Err(RecvTimeoutError::Disconnected) => self.lost(output),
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
        let Running {
            started, inputs, ..
        } = self.probe.take()?;
        // stands unless the check adopts the probe's answer
        output.outrun(
            match &result {
                Ok(_) => Outrun::Declined("the check could not adopt the probe's answer".into()),
                Err(why) => outrun(why),
            },
            started,
        );
        let found = Found::of(result)?;
        // the probe loaded the spec apart from the check's own run, so its finding stands only
        // where no source changed while either loaded it
        if !inputs.unchanged() {
            return None;
        }
        let answer = match found {
            Found::Dispute(stop) => return Some(Err(stop)),
            Found::Answer(probe) => self.effects.adopt(*probe).ok()?,
        };
        output.adopt_at(path, started);
        Some(Ok(match answer {
            ProbeAnswer::Settled(done) => Completion::settled(*done),
            ProbeAnswer::Finished(done) => Completion::finished(*done),
        }))
    }

    /// The probe's thread ended without an answer
    fn lost(&mut self, output: &mut report::Output) -> Option<Settled> {
        let running = self.probe.take()?;
        let why = "the probe ended without an answer".into();
        output.outrun(Outrun::Declined(why), running.started);
        None
    }

    /// Gives the probe up as the search that answers the check starts, compiled or on a GPU
    pub(crate) fn promote(&mut self, output: &mut report::Output) {
        if let Some(running) = &self.probe {
            let why = "still searching when the compiled model was ready".into();
            output.outrun(Outrun::Promoted(why), running.started);
        }
        self.give_up();
    }

    /// Gives up a probe the check has no use for, whatever it would find
    pub(crate) fn give_up(&mut self) {
        if let Some(running) = self.probe.take() {
            running.cancel.cancel();
        }
    }
}

/// The check's result where tier 0 decided it
pub(crate) type Settled = Result<Completion, Stop>;

impl Running {
    /// The probe of `r` under `plan`, reporting its refusals to `ledger`, none where its input
    /// cannot be read or its thread cannot start
    fn start(ledger: ProbeLedger, r: &Request, plan: Plan) -> Option<Self> {
        let inputs = Inputs::read(&r.spec, &r.cfg, &r.options)?;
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
            inputs,
        })
    }
}

impl Drop for Race {
    fn drop(&mut self) {
        self.give_up();
    }
}

#[cfg(test)]
mod tests {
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
        let cold = Some(Plan {
            head_start: Duration::from_millis(MAX_MS),
            reach: Reach::Race,
        });
        assert_eq!(plan(Backend::Cpu(Cpu::Auto), &[]), cold);
        let behind_gpu = Backend::Automatic {
            cpu: Cpu::Auto,
            cuda: Some(CudaBackend::Ptx),
        };
        assert_eq!(
            plan(behind_gpu, &[]),
            Some(Plan {
                head_start: Duration::from_millis(MAX_MS),
                reach: Reach::Bounded {
                    states: MAX_STATES,
                    elapsed: Duration::from_millis(MAX_MS),
                },
            })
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
        }
        assert_eq!(plan(Backend::Cpu(Cpu::Auto), &[(ENV, "on")]), cold);
    }

    #[test]
    fn a_set_limit_bounds_the_probe_unless_the_race_is_asked_for() {
        let cpu = Backend::Cpu(Cpu::Auto);
        let bounded = |states, ms| Plan {
            head_start: Duration::from_millis(ms),
            reach: Reach::Bounded {
                states,
                elapsed: Duration::from_millis(ms),
            },
        };
        assert_eq!(
            plan(cpu, &[(ENV_MAX_STATES, "0")]),
            Some(bounded(0, MAX_MS))
        );
        assert_eq!(
            plan(cpu, &[(ENV_MAX_MS, "900")]),
            Some(bounded(MAX_STATES, 900))
        );
        assert_eq!(
            plan(cpu, &[(ENV_MAX_STATES, "1"), (ENV_RACE, "on")]),
            Some(Plan {
                head_start: Duration::from_millis(MAX_MS),
                reach: Reach::Race,
            })
        );
        assert_eq!(
            plan(cpu, &[(ENV_RACE, "off")]),
            Some(bounded(MAX_STATES, MAX_MS))
        );
    }

    #[test]
    fn only_an_evaluation_error_tlc_may_raise_stops_the_check() {
        let stopped = |stop| Found::of(Err(ProbeFailure::Stopped(stop)));
        assert!(matches!(
            stopped(Stop::MaybeEval("unsettled".into())),
            Some(Found::Dispute(Stop::MaybeEval(why))) if why == "unsettled"
        ));
        assert!(matches!(
            stopped(Stop::Startup {
                stop: Box::new(Stop::MaybeEval("unsettled".into())),
                prints: Vec::new(),
                warned: vec!["Inv".into()],
            }),
            Some(Found::Dispute(Stop::MaybeEval(why))) if why == "unsettled"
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

    #[test]
    fn a_source_changed_after_the_race_began_voids_the_probe() {
        let dir = tempfile::tempdir().unwrap();
        let write = |name: &str, text: &str| std::fs::write(dir.path().join(name), text).unwrap();
        write(
            "M.tla",
            "---- MODULE M ----\nEXTENDS Lib\nVARIABLE x\nInit == x = K\nNext == x' = x\n====\n",
        );
        write("Lib.tla", "---- MODULE Lib ----\nK == 0\n====\n");
        write("M.cfg", "INIT Init\nNEXT Next\n");
        let (spec, cfg) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
        let inputs = Inputs::read(&spec, &cfg, &Options::default()).expect("the sources read");
        assert!(inputs.unchanged());
        // a module the spec reaches, not only the spec and cfg, decides what was read
        write("Lib.tla", "---- MODULE Lib ----\nK == 1\n====\n");
        assert!(!inputs.unchanged());
        write("Lib.tla", "---- MODULE Lib ----\nK == 0\n====\n");
        assert!(inputs.unchanged());
        write("M.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
        assert!(!inputs.unchanged());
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
}
