//! The check's one owner of the effects its interpreter machine makes. The machine that runs
//! startup also searches (or binds a compiled search's claim) and runs the finalizers, so
//! startup's file writes, processes, reads and prints happen once, live, as TLC makes them,
//! and every later evaluation reads the values startup left rather than evaluating it again.
//! The writes the search and the finalizers hold reach disk only once the check's answer
//! is ready, before the first line of the answer is printed ([`CheckEffects::commit`])

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};

use warpspec_abi::effect_gate::{
    AfterSearch, EffectEvent, EffectGate, EffectGateError, Finalizers, FirstOwner, Observation,
    PendingWrite, ProcessPermit, RunEnding, RunHandle, StartupHandle, StartupOutcome,
    WorldWritePermit,
};
use warpspec_interp::{
    EffectObserver, HeldUpdate, HeldWrite, LiveEffects, PendingWrites, ProcessGrant, StartupWrite,
};

use crate::atomic::{AtomicFile, Installed};

warpspec_abi::effect_io!();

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

/// A write the check held, with the ticket that publishes it
enum Held {
    /// One of the spec's own writers, which writes in place as TLC's do
    Write(effect_io::DeferredWrite),
    Output(Output),
}

/// A file the command asked for, which is there whole or not at all
struct Output {
    ticket: PendingWrite,
    path: PathBuf,
    bytes: Vec<u8>,
    create_parents: bool,
}

impl Held {
    fn new(ticket: PendingWrite, w: HeldWrite) -> Self {
        let mode = match w.update {
            HeldUpdate::Append => effect_io::WriteMode::Append,
            HeldUpdate::Replace => effect_io::WriteMode::Replace,
            HeldUpdate::ReplaceWhole => {
                return Self::Output(Output {
                    ticket,
                    path: w.path,
                    bytes: w.data,
                    create_parents: w.create_parents,
                });
            }
        };
        let write = effect_io::DeferredWrite::new(ticket, w.path, w.data, mode);
        Self::Write(write.create_parents(w.create_parents))
    }
}

impl AsRef<PendingWrite> for Held {
    fn as_ref(&self) -> &PendingWrite {
        match self {
            Self::Write(write) => write.as_ref(),
            Self::Output(output) => &output.ticket,
        }
    }
}

impl Output {
    fn install(&self, _: WorldWritePermit<'_>) -> io::Result<Installed> {
        if self.create_parents
            && let Some(parent) = self.path.parent()
        {
            fs::create_dir_all(parent)?;
        }
        let file = AtomicFile::new(&self.path)?;
        fs::write(file.path(), &self.bytes)?;
        file.install()
    }
}

/// The owner of one check's effects, lent to its interpreter machine as [`LiveEffects`]
#[derive(Debug)]
pub(crate) struct CheckEffects(Mutex<Owner>);

impl CheckEffects {
    /// An owner whose machine runs startup first, performing its effects
    pub(crate) fn new() -> Result<Arc<Self>, EffectGateError> {
        // the machine keeps startup's values for every evaluation after the search, so
        // nothing evaluates startup again
        let mut gate = EffectGate::new(AfterSearch::Nothing)?;
        let grant = gate.grant_live(FirstOwner::Tier0)?;
        let run = RunHandle::begin(&mut gate, grant)?;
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
    /// every ticket is verified before the first file is touched, and a write that fails takes
    /// back the command's own files that landed before it
    pub(crate) fn commit(&self, writes: PendingWrites, files: Vec<HeldWrite>) -> io::Result<()> {
        use io::Error;
        if writes.is_empty() && files.is_empty() {
            return Ok(());
        }
        let mut owner = self.lock();
        owner.search().map_err(Error::other)?;
        let Owner { gate, run } = &mut *owner;
        let Some(RunHandle::Search(search)) = run else {
            return Err(Error::other("no search owns the held writes"));
        };
        let mut batch = Vec::new();
        for w in files.into_iter().chain(writes.into_writes()) {
            let ticket = search.reserve_write(gate).map_err(Error::other)?;
            batch.push(Held::new(ticket, w));
        }
        let run = run.take().expect("the search owns the run");
        run.end(gate, RunEnding::Verdict(Finalizers::Follow))
            .map_err(Error::other)?;
        let mut installed = Vec::new();
        gate.verify_writes(&batch)
            .map_err(Error::other)?
            .commit(|permit, held| match held {
                Held::Write(write) => write.apply(permit),
                Held::Output(output) => {
                    installed.push(output.install(permit)?);
                    Ok(())
                }
            })
            .map(drop)
            .map_err(|e| installed.into_iter().rev().fold(e, |e, file| file.undo(e)))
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
