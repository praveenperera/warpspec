//! Tier 0 beside the compiled CPU pipeline: an effect-free run of the interpreter that may
//! answer a cold default check before the native code is ready
//!
//! A check whose CPU engine is `auto` (alone with `--cpu`, or behind the GPU) starts a probe
//! ([`Probe`]) as the check begins, unless `WARPSPEC_TIER0` turns tier 0 off. The probe runs
//! with no effects: a print, a register write, a read of the host, a random draw, a file write
//! or a process each costs it its answer. The check adopts an answer only through its own
//! [`EffectGate`] and only once the compiled pipeline found no image of the model in the cache:
//!
//! - cold, after the probe's head start from the check's beginning
//! - before the compiled search, once the native code is built
//! - where the compiled pipeline declines the spec, after waiting for the probe
//!
//! A warm check, whose cache holds the model's image, gives the probe up and searches
//! compiled, as do `--cpu-backend jit` and `rustc`, which start no probe;
//! `--cpu-backend interp` runs the interpreter alone. A probe that stopped, was given up or
//! refused an effect leaves no part of an answer, so a stopped report never carries one
//!
//! With `--cpu` the probe races the native build with no limit. Where a GPU may still take
//! the check, it is a cold check bounded by `WARPSPEC_TIER0_MAX_STATES` and
//! `WARPSPEC_TIER0_MAX_MS`, so it cannot outlive the check's start beside a GPU search

use std::ffi::OsString;
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, TryRecvError};
use std::time::{Duration, Instant};

use warpspec_abi::effect_gate::{AfterSearch, RunHandle, SpeculativeRun};
use warpspec_abi::{EffectGate, EffectGateError};
use warpspec_interp::{
    Cancel, Limits, MemoryLimit, NoEffects, ProbeAnswer, ProbeFailure, RunConfig,
};

use crate::dispatch::Path;
use crate::report::{self, Completion};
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

/// A probe still running for this check
struct Running {
    gate: EffectGate,
    cancel: Cancel,
    started: Instant,
    head_start: Duration,
    answer: Receiver<Result<Probe, ProbeFailure>>,
}

/// Tier 0's probe for one check, from its start until the check adopts its answer or gives
/// it up. Dropping the race gives the probe up
pub(crate) struct Race {
    probe: Option<Running>,
}

impl Race {
    /// A race with no probe, for a check tier 0 takes no part in
    pub(crate) fn idle() -> Self {
        Self { probe: None }
    }

    /// Starts the probe of `r` where its backend lets tier 0 answer, after the check's
    /// options are final
    pub(crate) fn begin(r: &Request) -> Self {
        let Some(plan) = Plan::of(r.backend, &|key| std::env::var_os(key)) else {
            return Self::idle();
        };
        let Ok(gate) = EffectGate::new(AfterSearch::Nothing) else {
            return Self::idle();
        };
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
        let ledger = gate.probe_ledger(SpeculativeRun::Tier0);
        let config = RunConfig {
            grant: NoEffects,
            options: r.options.clone(),
            limits,
        };
        let (spec, cfg) = (r.spec.clone(), r.cfg.clone());
        let (tx, answer) = mpsc::sync_channel(1);
        let spawned = std::thread::Builder::new()
            .name("warpspec-tier0".into())
            .spawn(move || {
                // the check may have stopped listening, which leaves nothing to report
                let _ = tx.send(Probe::run(ledger, &spec, &cfg, config));
            });
        if spawned.is_err() {
            return Self::idle();
        }
        Self {
            probe: Some(Running {
                gate,
                cancel,
                started: Instant::now(),
                head_start: plan.head_start,
                answer,
            }),
        }
    }

    /// The cache holds the model's image, so the compiled search starts at once
    pub(crate) fn warm(&mut self) {
        self.give_up();
    }

    /// The cache holds no image: the probe's answer if it proves complete within its head
    /// start, counted from the check's beginning
    pub(crate) fn cold(&mut self, output: &mut report::Output) -> Option<Completion> {
        let running = self.probe.as_ref()?;
        let left = running.head_start.saturating_sub(running.started.elapsed());
        let result = match running.answer.recv_timeout(left) {
            Ok(result) => result,
            // still running past its head start, it races the native build
            Err(RecvTimeoutError::Timeout) => return None,
            Err(RecvTimeoutError::Disconnected) => return self.lost(),
        };
        self.settle(result, Path::Interpreter, output)
    }

    /// The native code is built: the probe's answer if it already proved complete, else the
    /// probe is given up before the compiled search starts
    pub(crate) fn before_search(&mut self, output: &mut report::Output) -> Option<Completion> {
        let running = self.probe.as_ref()?;
        match running.answer.try_recv() {
            Ok(result) => self.settle(result, Path::Interpreter, output),
            Err(TryRecvError::Empty) => {
                self.give_up();
                None
            }
            Err(TryRecvError::Disconnected) => self.lost(),
        }
    }

    /// The compiled pipeline declined the spec for `why`, which the interpreter answers: the
    /// probe's answer once it proves complete, none where it cannot
    pub(crate) fn fallback(
        &mut self,
        why: &str,
        output: &mut report::Output,
    ) -> Option<Completion> {
        let running = self.probe.as_ref()?;
        match running.answer.recv() {
            Ok(result) => self.settle(result, Path::Fallback(why.to_owned()), output),
            Err(_) => self.lost(),
        }
    }

    /// The probe's answer, adopted through the check's gate, where `result` proves it
    /// complete and effect-free; any other result ends the race with no part of an answer
    fn settle(
        &mut self,
        result: Result<Probe, ProbeFailure>,
        path: Path,
        output: &mut report::Output,
    ) -> Option<Completion> {
        let Running {
            mut gate, started, ..
        } = self.probe.take()?;
        let answer = match result {
            Ok(probe) => adopt(&mut gate, probe).ok()?,
            Err(ProbeFailure::Reuse(_) | ProbeFailure::Cancelled | ProbeFailure::Stopped(_)) => {
                return None;
            }
        };
        output.start_at(path, started);
        Some(match answer {
            ProbeAnswer::Settled(done) => {
                Completion::Answer(Box::new(report::Answer::settled(done)))
            }
            ProbeAnswer::Finished(done) => Completion::finished(*done),
        })
    }

    /// The probe's thread ended without an answer
    fn lost(&mut self) -> Option<Completion> {
        self.probe = None;
        None
    }

    fn give_up(&mut self) {
        if let Some(running) = self.probe.take() {
            running.cancel.cancel();
        }
    }
}

impl Drop for Race {
    fn drop(&mut self) {
        self.give_up();
    }
}

/// Makes tier 0 the check's owner through `gate`, which issued the probe's ledger and has no
/// owner yet, and releases the answer
fn adopt(gate: &mut EffectGate, probe: Probe) -> Result<ProbeAnswer, EffectGateError> {
    let (grant, answer) = probe.adopt(gate)?;
    RunHandle::adopted(gate, grant)?;
    Ok(answer)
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
}
