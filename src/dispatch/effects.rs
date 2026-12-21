//! The check's one owner of the effects its interpreter machine makes. The machine that runs
//! startup also searches (or binds a compiled search's claim) and runs the finalizers, so
//! startup's file writes, processes, reads and prints happen once, live, as TLC makes them,
//! and every later evaluation reads the values startup left rather than evaluating it again.
//! The writes the search and the finalizers hold reach disk only once the check's answer
//! is ready, before the first line of the answer is printed ([`CheckEffects::commit`])

use std::path::Path;
use std::sync::{Arc, Mutex, MutexGuard};

use warpspec_abi::effect_gate::{
    AfterSearch, EffectEvent, EffectGate, Finalizers, FirstOwner, Observation, ProcessPermit,
    RunEnding, RunHandle, StartupHandle, StartupOutcome, WorldWritePermit,
};
use warpspec_interp::{
    EffectObserver, LiveEffects, PendingWrites, ProcessGrant, StartupWrite, Stop,
};

warpspec_abi::effect_io!();

/// Why the owner refused a transition of the check's effects
fn refused(e: impl std::fmt::Display) -> Stop {
    Stop::Unsupported(format!("the check's effects: {e}"))
}

#[derive(Debug)]
struct Owner {
    gate: EffectGate,
    /// The machine's run, `None` after it commits the held writes
    run: Option<RunHandle>,
}

impl Owner {
    /// Moves the run past startup, which the machine ended once it makes a search effect, and
    /// gives its search authority
    fn search(&mut self) -> Result<(), String> {
        match self.run.take() {
            Some(start @ RunHandle::Startup(_)) => {
                match start.evaluated(&mut self.gate, StartupOutcome::Evaluated) {
                    Ok(search) => {
                        self.run = Some(search);
                        Ok(())
                    }
                    Err(e) => Err(e.to_string()),
                }
            }
            Some(search @ RunHandle::Search(_)) => {
                self.run = Some(search);
                Ok(())
            }
            other => {
                self.run = other;
                Err("no search owns this effect".into())
            }
        }
    }
}

/// The owner of one check's effects, lent to its interpreter machine as [`LiveEffects`]
#[derive(Debug)]
pub(crate) struct CheckEffects(Mutex<Owner>);

impl CheckEffects {
    /// An owner whose machine runs startup first, performing its effects
    pub(crate) fn new() -> Result<Arc<Self>, Stop> {
        // the machine keeps startup's values for every evaluation after the search, so
        // nothing evaluates startup again
        let mut gate = EffectGate::new(AfterSearch::Nothing).map_err(refused)?;
        let grant = gate.grant_live(FirstOwner::Tier0).map_err(refused)?;
        let run = RunHandle::begin(&mut gate, grant).map_err(refused)?;
        Ok(Arc::new(Self(Mutex::new(Owner {
            gate,
            run: Some(run),
        }))))
    }

    /// The grant the check's machine runs under
    pub(crate) fn grant(self: &Arc<Self>) -> LiveEffects {
        LiveEffects::new(Arc::clone(self) as Arc<dyn EffectObserver>)
    }

    fn lock(&self) -> MutexGuard<'_, Owner> {
        self.0.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// Makes the writes the check held, in the order it made them, once its answer stands:
    /// every ticket is verified before the first file is touched
    pub(crate) fn commit(&self, writes: PendingWrites) -> std::io::Result<()> {
        use std::io::Error;
        if writes.is_empty() {
            return Ok(());
        }
        let mut owner = self.lock();
        owner.search().map_err(Error::other)?;
        let Owner { gate, run } = &mut *owner;
        let Some(RunHandle::Search(search)) = run else {
            return Err(Error::other("no search owns the held writes"));
        };
        let mut batch = Vec::new();
        for w in writes.into_writes() {
            let ticket = search.reserve_write(gate).map_err(Error::other)?;
            let mode = if w.append {
                effect_io::WriteMode::Append
            } else {
                effect_io::WriteMode::Replace
            };
            batch.push(
                effect_io::DeferredWrite::new(ticket, w.path, w.data, mode)
                    .create_parents(w.create_parents),
            );
        }
        let run = run.take().expect("the search owns the run");
        run.end(gate, RunEnding::Verdict(Finalizers::Follow))
            .map_err(Error::other)?;
        let _published = effect_io::DeferredWrite::commit(gate, &batch)?;
        Ok(())
    }
}

impl EffectObserver for CheckEffects {
    fn write(&self, _: &Path, apply: &mut dyn FnMut(WorldWritePermit<'_>)) -> Result<(), String> {
        let mut owner = self.lock();
        let Owner { gate, run } = &mut *owner;
        let Some(RunHandle::Startup(StartupHandle::Perform(start))) = run else {
            return Err("a write after startup, which the check holds until finalization".into());
        };
        apply(gate.authorize_write(start).map_err(|e| e.to_string())?);
        Ok(())
    }

    fn process(
        &self,
        grant: ProcessGrant,
        launch: &mut dyn FnMut(ProcessPermit<'_>),
    ) -> Result<(), String> {
        let mut owner = self.lock();
        match grant {
            ProcessGrant::Startup => {
                let Owner { gate, run } = &mut *owner;
                let Some(RunHandle::Startup(StartupHandle::Perform(start))) = run else {
                    return Err("a startup process after startup ended".into());
                };
                // what a process gives depends on the world when it runs, which no evaluation
                // after startup can read again
                start
                    .observe(gate, Observation::Nondeterministic)
                    .map_err(|e| e.to_string())?;
                launch(gate.authorize_process(start).map_err(|e| e.to_string())?);
            }
            ProcessGrant::Finalizer => {
                owner.search()?;
                let Owner { gate, run } = &mut *owner;
                let Some(RunHandle::Search(search)) = run else {
                    return Err("no search owns this process".into());
                };
                launch(gate.authorize_process(search).map_err(|e| e.to_string())?);
            }
        }
        Ok(())
    }

    fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        let mut owner = self.lock();
        if !startup {
            owner.search()?;
        }
        let Owner { gate, run } = &mut *owner;
        let permit = match run {
            Some(RunHandle::Startup(StartupHandle::Perform(start))) if startup => {
                gate.authorize_print(start)
            }
            Some(RunHandle::Search(search)) if !startup => gate.authorize_print(search),
            _ => return Err("no evaluation owns this print".into()),
        };
        permit.map_err(|e| e.to_string())?.buffer(output, line);
        Ok(())
    }

    fn startup_write(&self, _: &Path) -> StartupWrite {
        // the machine runs startup once, so no write of it was made before
        StartupWrite::Pending
    }

    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        if !startup {
            // the search's reads and register writes stay on the machine
            return Ok(());
        }
        let mut owner = self.lock();
        let Owner { gate, run } = &mut *owner;
        let Some(RunHandle::Startup(StartupHandle::Perform(start))) = run else {
            return Err("a startup event after startup ended".into());
        };
        match event {
            EffectEvent::Observe(o) => start.observe(gate, o),
            EffectEvent::RegisterWrite => start.register_write(gate),
            EffectEvent::External(_) => return Err("an external effect needs its permit".into()),
        }
        .map_err(|e| e.to_string())
    }

    fn permit_output(&self, _: &Path) -> Result<(), String> {
        // the check's own output files are the command's to create
        Ok(())
    }
}
