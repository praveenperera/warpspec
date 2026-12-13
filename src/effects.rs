//! One check owns startup, including the runs whose answers it discards

use std::sync::{Arc, Mutex, MutexGuard};
use warpspec_abi::effect_gate::{
    AfterSearch, EffectEvent, EffectGate, ExternalEffect, Finalizers, FirstOwner, Handoff,
    LiveAuthority, LiveExecutionPhase, LiveGrant, RunEnding, SpeculativeLedger,
    SpeculativeReuseProof, SpeculativeRun, StartupDirective, StartupOutcome, StartupPhase,
    StartupStatus, can_reuse_speculative,
};

use warpspec_interp::StartupWrite;

use crate::generator::{Effect, Effects};
use crate::outcome::{EvalError, Stop, StopKind, Verdict};

pub(crate) fn refused(e: impl std::fmt::Display) -> Stop {
    Stop::new(
        StopKind::Runner,
        format!("cannot repeat the evaluation: {e}"),
    )
}

#[derive(Debug)]
pub(crate) struct Execution {
    pub(crate) gate: EffectGate,
    pub(crate) files: warpspec_gen::StartupFiles,
    live: Option<LiveAuthority>,
    probe: Option<SpeculativeLedger>,
    // a count alone cannot tell whether a recheck reached the same writes
    writes: std::collections::VecDeque<std::path::PathBuf>,
}

/// The interpreter can run on a thread with a larger stack
#[derive(Debug)]
pub(crate) struct CheckEffects(Mutex<Execution>);

impl CheckEffects {
    pub(crate) fn new(after: AfterSearch) -> Result<Arc<Self>, Stop> {
        Ok(Arc::new(Self(Mutex::new(Execution {
            gate: EffectGate::new(after).map_err(refused)?,
            files: Default::default(),
            live: None,
            probe: None,
            writes: Default::default(),
        }))))
    }

    pub(crate) fn lock(&self) -> MutexGuard<'_, Execution> {
        self.0.lock().expect("the check owns its effects")
    }
}

impl warpspec_interp::EffectObserver for CheckEffects {
    fn before_write(&self, path: &std::path::Path) {
        let mut state = self.lock();
        if state.gate.after_search() != AfterSearch::Nothing {
            state.files.before_write(path);
        }
    }

    fn startup_write(&self, path: &std::path::Path) -> StartupWrite {
        let mut state = self.lock();
        if matches!(state.gate.startup(), StartupPhase::Committed(_))
            && state.writes.front().is_some_and(|p| p == path)
            && let Some(ledger) = &mut state.probe
        {
            ledger.withhold_committed(warpspec_abi::effect_gate::WorldEffect::FileWrite);
            state.writes.pop_front();
            return StartupWrite::Committed;
        }
        StartupWrite::Pending
    }

    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        let mut state = self.lock();
        let Execution {
            gate, live, probe, ..
        } = &mut *state;
        if let Some(ledger) = probe {
            if !startup {
                ledger.begin_search();
            }
            match event {
                EffectEvent::External(ExternalEffect::Print) => {
                    ledger.capture_print();
                }
                EffectEvent::External(ExternalEffect::World(effect)) => {
                    if matches!(gate.startup(), StartupPhase::Committed(_)) {
                        ledger.withhold_committed(effect);
                    } else {
                        ledger.record(event);
                    }
                    // the interpreter has no record of a process result or a write error
                    return Err(
                        "an effect this speculative interpreter check does not perform".into(),
                    );
                }
                EffectEvent::Observe(warpspec_abi::effect_gate::Observation::Nondeterministic)
                    if startup
                        && (ledger.run() != SpeculativeRun::Tier0
                            || gate.after_search() == AfterSearch::Reevaluates) =>
                {
                    return Err(
                        "a speculative startup cannot replay an unrecorded observation".into(),
                    );
                }
                _ => {
                    ledger.record(event);
                }
            }
            return Ok(());
        }
        let auth = live.as_ref().ok_or("no interpreter owns this check")?;
        if startup {
            if event == EffectEvent::External(ExternalEffect::PROCESS_RUN) {
                // the interpreter has no replay record for the process result
                gate.record_startup(
                    auth,
                    EffectEvent::Observe(warpspec_abi::effect_gate::Observation::Nondeterministic),
                )
                .map_err(|_| "a startup process whose result the interpreter cannot replay")?;
            }
            gate.record_startup(auth, event).map_err(|e| {
                format!("which an ALIAS, VIEW or POSTCONDITION would read differently ({e})")
            })?;
        } else if let EffectEvent::External(effect) = event {
            if !matches!(gate.startup(), StartupPhase::Committed(_)) {
                gate.commit_startup(auth, StartupOutcome::Evaluated)
                    .map_err(|e| e.to_string())?;
            }
            let _ = gate.emit(auth, effect).map_err(|e| e.to_string())?;
        }
        Ok(())
    }
}

impl Execution {
    fn install(&mut self, grant: LiveGrant) -> StartupDirective {
        self.live = Some(grant.authority);
        self.probe = None;
        grant.startup
    }

    pub(crate) fn speculate(&mut self, run: SpeculativeRun) {
        self.probe = Some(self.gate.speculative_ledger(run));
    }

    pub(crate) fn first(&mut self, owner: FirstOwner) -> Result<(), Stop> {
        let grant = self.gate.grant_live(owner).map_err(refused)?;
        self.install(grant);
        Ok(())
    }

    pub(crate) fn adopt(&mut self, outcome: StartupOutcome) -> Result<(), Stop> {
        let ledger = self.probe.take().expect("a completed probe");
        let proof = can_reuse_speculative(ledger.complete(outcome)).map_err(refused)?;
        let grant = if let Some(auth) = self.live.take() {
            self.gate.adopt_fallback(auth, proof).map_err(|r| {
                self.live = Some(r.kept.0);
                refused(r.error)
            })?
        } else {
            self.gate
                .adopt_speculative(proof)
                .map_err(|r| refused(r.error))?
        };
        self.install(grant);
        Ok(())
    }

    pub(crate) fn fallback(&mut self, bounded: bool) -> Result<(), Stop> {
        if bounded || matches!(self.gate.startup(), StartupPhase::Committed(_)) {
            self.speculate(SpeculativeRun::Recheck);
        } else {
            self.handoff(Handoff::FallbackToInterp)?;
        }
        Ok(())
    }

    pub(crate) fn interpreter_result(&mut self, verdict: &Verdict) -> Result<(), Stop> {
        let outcome = if matches!(verdict, Verdict::Error(EvalError::Assumption(_))) {
            StartupOutcome::Failed
        } else {
            StartupOutcome::Evaluated
        };
        self.accept_interpreter(outcome)
    }

    pub(crate) fn accept_interpreter(&mut self, outcome: StartupOutcome) -> Result<(), Stop> {
        if self.probe.is_some() {
            self.adopt(outcome)?;
        } else if !matches!(self.gate.startup(), StartupPhase::Committed(_)) {
            self.gate
                .commit_startup(self.live.as_ref().expect("live interpreter"), outcome)
                .map_err(refused)?;
        }
        Ok(())
    }

    fn handoff(&mut self, to: Handoff) -> Result<StartupDirective, Stop> {
        let auth = self.live.take().ok_or_else(|| refused("no live run"))?;
        let grant = self.gate.hand_off(auth, to).map_err(|r| {
            self.live = Some(r.kept);
            refused(r.error)
        })?;
        Ok(self.install(grant))
    }

    pub(crate) fn can_retry(&self) -> Result<(), String> {
        let auth = self.live.as_ref().ok_or("no live run")?;
        self.gate
            .can_hand_off(auth, Handoff::Retry)
            .map_err(|e| e.to_string())
    }

    pub(crate) fn compiled(&mut self) -> Result<StartupDirective, Stop> {
        if self.live.is_some() {
            return self.handoff(Handoff::Retry);
        }
        let grant = match self.probe.take() {
            Some(ledger) => self
                .gate
                .promote_tier0(ledger)
                .map_err(|r| refused(r.error))?,
            None => self
                .gate
                .grant_live(FirstOwner::Compiled)
                .map_err(refused)?,
        };
        Ok(self.install(grant))
    }

    pub(crate) fn adopt_generation(&mut self, proof: SpeculativeReuseProof) -> Result<(), Stop> {
        let grant = self
            .gate
            .adopt_speculative(proof)
            .map_err(|r| refused(r.error))?;
        self.install(grant);
        Ok(())
    }

    pub(crate) fn generation(
        &mut self,
        effects: &Effects,
        status: StartupStatus,
    ) -> Result<(), Stop> {
        if !matches!(self.gate.startup(), StartupPhase::Committed(_)) {
            let Some(events) = effects.events() else {
                // no complete record means no assurance that a retry is safe
                self.gate
                    .finish(
                        self.live.take().expect("compiled owner"),
                        RunEnding::Unresolved,
                    )
                    .map_err(|r| refused(r.error))?;
                return Err(refused("the generator did not report its startup effects"));
            };
            if status == StartupStatus::Evaluated
                && let Effects::Reported(list) = effects
            {
                self.writes
                    .extend(list.iter().filter_map(|event| match event {
                        Effect::Writes(path) => Some(std::path::PathBuf::from(path)),
                        _ => None,
                    }));
            }
            self.gate
                .report_startup(
                    self.live.as_ref().expect("compiled owner"),
                    &events.collect::<Vec<_>>(),
                    status,
                )
                .map_err(refused)?;
        }
        Ok(())
    }

    pub(crate) fn search_prints(&mut self, lines: &[String]) -> Result<(), Stop> {
        for _ in lines {
            let _ = self
                .gate
                .emit(
                    self.live.as_ref().expect("compiled owner"),
                    ExternalEffect::Print,
                )
                .map_err(refused)?;
        }
        Ok(())
    }

    pub(crate) fn finish_conformance(&mut self, settled: bool) -> Result<(), Stop> {
        let ending = if settled {
            RunEnding::Verdict(Finalizers::Skip)
        } else {
            RunEnding::Unresolved
        };
        self.end(ending)?;
        if settled {
            let _ = self.gate.publish_output().map_err(refused)?;
        }
        Ok(())
    }

    pub(crate) fn finish(&mut self, verdict: &Verdict, follow: bool) -> Result<(), Stop> {
        // a replay can still identify an encoding limit as TLC's integer error
        let ending = if unresolved(verdict) && !matches!(verdict, Verdict::EncodingLimit(_)) {
            RunEnding::Unresolved
        } else {
            RunEnding::Verdict(if follow {
                Finalizers::Follow
            } else {
                Finalizers::Skip
            })
        };
        self.end(ending)
    }

    fn end(&mut self, ending: RunEnding) -> Result<(), Stop> {
        if let Some(auth) = self.live.take() {
            self.gate
                .finish(auth, ending)
                .map_err(|r| refused(r.error))?;
        } else if ending != RunEnding::Unresolved {
            return Err(refused("no run reached a verdict"));
        }
        Ok(())
    }

    pub(crate) fn publish(
        &mut self,
        verdict: &Verdict,
        draft: &mut crate::report::Draft,
    ) -> Result<(), Stop> {
        let writes = std::mem::take(&mut draft.pending_writes);
        let finalizers = std::mem::take(&mut draft.finalizer_writes);
        if unresolved(verdict) {
            if matches!(
                self.gate.live(),
                LiveExecutionPhase::Finished { .. } | LiveExecutionPhase::Finalized { .. }
            ) {
                self.gate.revoke_verdict().map_err(refused)?;
            }
        } else {
            let permit = self.gate.publish_output().map_err(refused)?;
            for path in writes
                .entries()
                .map(|(path, ..)| path)
                .chain(finalizers.paths())
            {
                self.files.before_write(path);
            }
            writes.commit(&permit).map_err(refused)?;
            finalizers.commit(&permit).map_err(refused)?;
        }
        Ok(())
    }
}

pub(crate) fn unresolved(verdict: &Verdict) -> bool {
    matches!(
        verdict,
        Verdict::Stopped(_) | Verdict::EncodingLimit(_) | Verdict::Paused { .. }
    )
}

impl Execution {
    /// Only the selected search can submit its state writes and Init replay
    pub(crate) fn prepare(
        &mut self,
        draft: &mut crate::report::Draft,
        verdict: &Verdict,
    ) -> Result<(), Stop> {
        if unresolved(verdict) {
            return Ok(());
        }
        for _ in draft.pending_writes.entries() {
            let _ = self
                .gate
                .emit(
                    self.live
                        .as_ref()
                        .ok_or_else(|| refused("no live search"))?,
                    ExternalEffect::FILE_WRITE,
                )
                .map_err(refused)?;
        }
        if let Some(warpspec_interp::InitDiagnostic::Predicate { prints, .. }) =
            &mut draft.init_diagnostic
        {
            let lines = crate::interp::print_lines(&std::mem::take(prints));
            self.search_prints(&lines)?;
            draft.init_replay = lines.len();
            draft.prints.extend(lines);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_interp::{Cancel, Limits, Options, check};

    #[test]
    fn discarded_and_cancelled_searches_leave_no_files() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let spec = root.join("Main.tla");
        let cfg = root.join("Main.cfg");
        std::fs::write(
            &spec,
            r#"---- MODULE Main ----
EXTENDS Naturals, CSV, Json
VARIABLE x
Init == x = 0 /\ CSVWrite("%s", <<x>>, "log.csv") /\ JsonSerialize("last.json", <<x>>)
Next == x' = x
====
"#,
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init NEXT Next").unwrap();
        for run in [SpeculativeRun::Tier0, SpeculativeRun::Recheck] {
            let owner = CheckEffects::new(AfterSearch::Nothing).unwrap();
            owner.lock().speculate(run);
            let opts = Options {
                effects: Some(owner),
                ..Options::default()
            };
            let report = check(&spec, &cfg, &opts, Limits::default()).unwrap();
            assert_eq!(report.verdict, warpspec_interp::Verdict::Passed);
            assert_eq!(
                report
                    .pending_writes
                    .entries()
                    .map(|(_, bytes, append)| (bytes, append))
                    .collect::<Vec<_>>(),
                [(b"0\n".as_slice(), true), (b"[0]".as_slice(), false)]
            );
            drop(report);
            let cancel = Cancel::default();
            cancel.cancel();
            let stopped = check(
                &spec,
                &cfg,
                &opts,
                Limits {
                    cancel: Some(cancel),
                    ..Limits::default()
                },
            );
            assert!(
                matches!(stopped, Err(warpspec_interp::Stop::Limit(_))),
                "{stopped:?}"
            );
            assert!(!root.join("log.csv").exists() && !root.join("last.json").exists());
        }
    }
}
