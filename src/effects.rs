//! One check owns startup, including the runs whose answers it discards

use std::sync::{Arc, Mutex, MutexGuard};
use warpspec_abi::effect_gate::{
    AfterSearch, EffectEvent, EffectGate, ExternalEffect, Finalizers, FirstOwner, Handoff,
    LiveExecutionPhase, LiveGrant, Observation, ProcessPermit, RunEnding, RunHandle,
    SpeculativeLedger, SpeculativeReuseProof, SpeculativeRun, StartupDirective, StartupHandle,
    StartupOutcome, StartupPhase, StartupStatus, WorldEffect, WorldWritePermit,
    can_reuse_speculative,
};

use warpspec_interp::{StartupWrite, WriteGrant};

use crate::generator::{Effect, Effects};
use crate::outcome::{EvalError, Stop, StopKind, Verdict};

pub(crate) fn refused(e: impl std::fmt::Display) -> Stop {
    Stop::new(
        StopKind::Runner,
        format!("cannot repeat the evaluation: {e}"),
    )
}

fn replay_conflict(e: warpspec_abi::EffectGateError) -> String {
    format!("which an ALIAS, VIEW or POSTCONDITION would read differently ({e})")
}

#[derive(Debug)]
pub(crate) struct Execution {
    pub(crate) gate: EffectGate,
    pub(crate) files: warpspec_gen::StartupFiles,
    live: Option<RunHandle>,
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
    fn write(
        &self,
        path: &std::path::Path,
        grant: WriteGrant,
        apply: &mut dyn FnMut(WorldWritePermit<'_>),
    ) -> Result<(), String> {
        let mut state = self.lock();
        match grant {
            WriteGrant::Startup => {
                let (gate, start, files) = state.world(WorldEffect::FileWrite)?;
                let save = gate.after_search() != AfterSearch::Nothing;
                let permit = gate.authorize_write(start).map_err(replay_conflict)?;
                if save {
                    files.before_write(path);
                }
                apply(permit);
            }
            // TLC writes an ALIAS's files in each of its passes over a counterexample, after
            // the search, so the write is one of the search's effects
            WriteGrant::Alias(_) => {
                if let Some(probe) = &mut state.probe {
                    probe.begin_search();
                    probe.record(EffectEvent::External(ExternalEffect::World(
                        WorldEffect::FileWrite,
                    )));
                    return Err(
                        "an effect this speculative interpreter check does not perform".into(),
                    );
                }
                state
                    .accept_interpreter(StartupOutcome::Evaluated)
                    .map_err(|e| e.message)?;
                let Execution { gate, live, .. } = &mut *state;
                let Some(RunHandle::Search(search)) = live else {
                    return Err("no interpreter search owns this ALIAS".into());
                };
                apply(gate.authorize_write(search).map_err(|e| e.to_string())?);
            }
        }
        Ok(())
    }

    fn process(&self, launch: &mut dyn FnMut(ProcessPermit<'_>)) -> Result<(), String> {
        let mut state = self.lock();
        let (gate, start, _) = state.world(WorldEffect::ProcessRun)?;
        start
            .observe(gate, Observation::Nondeterministic)
            .map_err(|_| "a startup process whose result the interpreter cannot replay")?;
        launch(gate.authorize_process(start).map_err(|e| e.to_string())?);
        Ok(())
    }

    fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        let mut state = self.lock();
        if let Some(probe) = &mut state.probe {
            if !startup {
                probe.begin_search();
            }
            probe.buffer_print(output, line);
            return Ok(());
        }
        if !startup {
            state
                .accept_interpreter(StartupOutcome::Evaluated)
                .map_err(|e| e.message)?;
        }
        let Execution { gate, live, .. } = &mut *state;
        let permit = match live {
            Some(RunHandle::Startup(StartupHandle::Perform(start))) if startup => {
                gate.authorize_print(start)
            }
            Some(RunHandle::Startup(StartupHandle::AlreadyCommitted(replay))) if startup => {
                Ok(replay.authorize_print())
            }
            Some(RunHandle::Search(search)) if !startup => gate.authorize_print(search),
            _ => return Err("no interpreter owns this print".into()),
        }
        .map_err(|e| e.to_string())?;
        permit.buffer(output, line);
        Ok(())
    }

    fn permit_output(&self, path: &std::path::Path) -> Result<(), String> {
        // a speculative check writes no file of its own; the command stages the dumps it
        // asked for and moves only the chosen run's into place
        match self.lock().probe {
            Some(_) => Err(format!(
                "{} from a speculative interpreter check",
                path.display()
            )),
            None => Ok(()),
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
            ledger.record(event);
            if startup && ledger.cannot_replay_reads() {
                return Err("a speculative check cannot replay its startup reads".into());
            }
            return Ok(());
        }
        if !startup {
            return Ok(());
        }
        let Some(RunHandle::Startup(StartupHandle::Perform(start))) = live else {
            return Err("no interpreter owns this startup".into());
        };
        match event {
            EffectEvent::Observe(o) => start.observe(gate, o),
            EffectEvent::RegisterWrite => start.register_write(gate),
            EffectEvent::External(_) => {
                return Err("an external operation requires a permit".into());
            }
        }
        .map_err(replay_conflict)
    }
}

impl Execution {
    fn world(
        &mut self,
        effect: WorldEffect,
    ) -> Result<
        (
            &mut EffectGate,
            &warpspec_abi::effect_gate::LiveStartup,
            &mut warpspec_gen::StartupFiles,
        ),
        String,
    > {
        if let Some(ledger) = &mut self.probe {
            if matches!(self.gate.startup(), StartupPhase::Committed(_)) {
                ledger.withhold_committed(effect);
            } else {
                ledger.record(EffectEvent::External(ExternalEffect::World(effect)));
            }
            return Err("an effect this speculative interpreter check does not perform".into());
        }
        let Some(RunHandle::Startup(StartupHandle::Perform(start))) = &self.live else {
            return Err("no live interpreter owns startup".into());
        };
        Ok((&mut self.gate, start, &mut self.files))
    }

    fn install(&mut self, grant: LiveGrant) -> Result<StartupDirective, Stop> {
        let directive = grant.startup;
        self.live = Some(RunHandle::begin(&mut self.gate, grant).map_err(refused)?);
        self.probe = None;
        Ok(directive)
    }

    pub(crate) fn speculate(&mut self, run: SpeculativeRun) {
        self.probe = Some(self.gate.speculative_ledger(run));
    }
    pub(crate) fn discard_probe(&mut self) {
        self.probe = None;
    }

    pub(crate) fn first(&mut self, owner: FirstOwner) -> Result<(), Stop> {
        let grant = self.gate.grant_live(owner).map_err(refused)?;
        self.install(grant)?;
        Ok(())
    }

    pub(crate) fn adopt(&mut self, outcome: StartupOutcome) -> Result<(), Stop> {
        let ledger = self.probe.take().expect("a completed probe");
        let proof = can_reuse_speculative(ledger.complete(outcome)).map_err(refused)?;
        let grant = if let Some(auth) = self.live.take() {
            auth.adopt_fallback(&mut self.gate, proof).map_err(|r| {
                self.live = Some(r.kept);
                refused(r.error)
            })?
        } else {
            self.gate
                .adopt_speculative(proof)
                .map_err(|r| refused(r.error))?
        };
        self.live = Some(RunHandle::adopted(&mut self.gate, grant).map_err(refused)?);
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
        } else {
            let live = self
                .live
                .take()
                .ok_or_else(|| refused("no live interpreter"))?;
            self.live = Some(live.evaluated(&mut self.gate, outcome).map_err(refused)?);
        }
        Ok(())
    }

    fn handoff(&mut self, to: Handoff) -> Result<StartupDirective, Stop> {
        let auth = self.live.take().ok_or_else(|| refused("no live run"))?;
        let grant = auth.hand_off(&mut self.gate, to).map_err(|r| {
            self.live = Some(r.kept);
            refused(r.error)
        })?;
        self.install(grant)
    }

    pub(crate) fn can_retry(&self) -> Result<(), String> {
        let auth = self.live.as_ref().ok_or("no live run")?;
        auth.can_hand_off(&self.gate, Handoff::Retry)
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
        self.install(grant)
    }

    pub(crate) fn adopt_generation(&mut self, proof: SpeculativeReuseProof) -> Result<(), Stop> {
        let grant = self
            .gate
            .adopt_speculative(proof)
            .map_err(|r| refused(r.error))?;
        self.live = Some(RunHandle::adopted(&mut self.gate, grant).map_err(refused)?);
        Ok(())
    }

    pub(crate) fn generation(
        &mut self,
        effects: &Effects,
        status: StartupStatus,
    ) -> Result<(), Stop> {
        let Some(events) = effects.events() else {
            self.end(RunEnding::Unresolved)?;
            return Err(refused("the generator did not report its startup effects"));
        };
        if matches!(
            self.live,
            Some(RunHandle::Startup(StartupHandle::Perform(_)))
        ) && status == StartupStatus::Evaluated
            && let Effects::Reported(list) = effects
        {
            self.writes
                .extend(list.iter().filter_map(|event| match event {
                    Effect::Writes(path) => Some(std::path::PathBuf::from(path)),
                    _ => None,
                }));
        }
        let live = self
            .live
            .take()
            .ok_or_else(|| refused("no compiled owner"))?;
        self.live = Some(
            live.reported(&mut self.gate, &events.collect::<Vec<_>>(), status)
                .map_err(refused)?,
        );
        Ok(())
    }

    pub(crate) fn search_prints(
        &mut self,
        output: &mut Vec<String>,
        lines: Vec<String>,
    ) -> Result<(), Stop> {
        for line in lines {
            let Some(RunHandle::Search(search)) = &self.live else {
                return Err(refused("no live search"));
            };
            let permit = self.gate.authorize_print(search).map_err(refused)?;
            permit.buffer(output, line);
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
        // only a completed search can replay an encoding limit as TLC's integer
        // error. A rejected wider layout may have no owner or only a startup
        // replay, neither of which can submit the earlier run as its verdict
        let replayable = matches!(verdict, Verdict::EncodingLimit(_))
            && matches!(self.live, Some(RunHandle::Search(_)));
        let ending = if unresolved(verdict) && !replayable {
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
            auth.end(&mut self.gate, ending).map_err(refused)?;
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
        let finalizers = std::mem::take(&mut draft.finalizer_writes);
        if unresolved(verdict) {
            if matches!(
                self.gate.live(),
                LiveExecutionPhase::Finished { .. } | LiveExecutionPhase::Finalized { .. }
            ) {
                self.gate.revoke_verdict().map_err(refused)?;
            }
        } else if draft.possible_stop == Some(crate::postcondition::PossibleStop::Init) {
            let _ = finalizers.discard(&mut self.gate).map_err(refused)?;
        } else if finalizers.paths().next().is_none() {
            let _ = self.gate.publish_output().map_err(refused)?;
        } else {
            let _ = finalizers
                .publish(&mut self.gate, &mut self.files)
                .map_err(refused)?;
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
        for (path, data, append) in std::mem::take(&mut draft.pending_writes).into_entries() {
            let Some(RunHandle::Search(search)) = &self.live else {
                return Err(refused("no live search"));
            };
            let ticket = search.reserve_write(&mut self.gate).map_err(refused)?;
            draft
                .finalizer_writes
                .stage_search(ticket, path, data, append);
        }
        use warpspec_interp::InitDiagnostic;
        if let Some(
            InitDiagnostic::Predicate { prints, .. } | InitDiagnostic::Evaluation { prints, .. },
        ) = &mut draft.init_diagnostic
        {
            let lines = crate::interp::print_lines(&std::mem::take(prints));
            self.search_prints(&mut draft.diagnostic_prints, lines)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_interp::{Cancel, Limits, Options, check_with};

    #[test]
    fn an_unfinished_wider_retry_keeps_the_narrow_encoding_limit() {
        for report in [Effects::Reported(vec![]), Effects::Unknown] {
            let owner = CheckEffects::new(AfterSearch::Nothing).unwrap();
            let mut run = owner.lock();
            run.compiled().unwrap();
            run.generation(&Effects::Reported(vec![]), StartupStatus::Evaluated)
                .unwrap();
            run.compiled().unwrap();
            let result = run.generation(&report, StartupStatus::Unresolved);
            assert_eq!(result.is_err(), matches!(report, Effects::Unknown));
            let limit =
                Verdict::EncodingLimit(crate::outcome::OverflowSite::Invariant("Inv".into()));
            run.finish(&limit, false).unwrap();
            assert!(matches!(
                run.gate.live(),
                LiveExecutionPhase::Stopped { .. }
            ));
        }
    }

    #[test]
    fn operator_effects_use_the_permit_boundary() {
        for path in [
            "crates/gen/src/const_eval.rs",
            "crates/interp/src/java.rs",
            "crates/interp/src/builtins.rs",
        ] {
            let source = std::fs::read_to_string(path).unwrap();
            let code: String = source.split_whitespace().collect();
            assert!(code.contains("fn"));
            for direct in [
                "fs::write(",
                "File::create",
                "fs::rename(",
                "remove_file(",
                "OpenOptions",
                "Command::new(",
                "process::Command",
                "fs::create_dir",
                "SystemTime::now(",
                "println!(",
                "print!(",
            ] {
                assert!(
                    !code.contains(direct),
                    "{path} bypasses the permit boundary with {direct}"
                );
            }
        }
    }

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
            let live = |limits| warpspec_interp::RunConfig {
                grant: warpspec_interp::LiveEffects::new(owner.clone()),
                limits,
                options: Options::default(),
            };
            let report = check_with(&spec, &cfg, live(Limits::default())).unwrap();
            let row: &[u8] = if cfg!(windows) { b"0\r\n" } else { b"0\n" };
            assert_eq!(report.verdict, warpspec_interp::Verdict::Passed);
            assert_eq!(
                report
                    .pending_writes
                    .entries()
                    .map(|(_, bytes, append)| (bytes, append))
                    .collect::<Vec<_>>(),
                [(row, true), (b"[0]".as_slice(), false)]
            );
            drop(report);
            let cancel = Cancel::default();
            cancel.cancel();
            let stopped = check_with(
                &spec,
                &cfg,
                live(Limits {
                    cancel: Some(cancel),
                    ..Limits::default()
                }),
            );
            assert!(
                matches!(stopped, Err(warpspec_interp::Stop::Limit(_))),
                "{stopped:?}"
            );
            assert!(!root.join("log.csv").exists() && !root.join("last.json").exists());
        }
    }
}
