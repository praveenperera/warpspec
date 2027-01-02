//! The check's one owner of the effects its interpreter machine makes. The machine that runs
//! startup also searches (or binds a compiled search's claim) and runs the finalizers, so
//! startup's file writes, processes, reads and prints happen once, live, as TLC makes them,
//! and every later evaluation reads the values startup left rather than evaluating it again.
//! The writes the search and the finalizers hold reach disk only once the check's answer
//! is ready, before the first line of the answer is printed ([`CheckEffects::commit`]).
//!
//! The one gate has no owner until the machine makes its first effect. Until then the check may
//! hand it to tier 0's probe ([`CheckEffects::adopt`]), whose ledger the same gate issued; a
//! machine that made an effect keeps the check for itself, and the gate refuses the probe

use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, MutexGuard};

use warpspec_abi::ProbeLedger;
use warpspec_abi::effect_gate::{
    AfterSearch, EffectEvent, EffectGate, EffectGateError, Finalizers, FirstOwner, Observation,
    PendingWrite, ProcessPermit, RunEnding, RunHandle, SearchAuthority, SpeculativeRun,
    StartupHandle, StartupOutcome, WorldWritePermit,
};
use warpspec_abi::wire::{PathRows, ProposedEffects};
use warpspec_host::Registers;
use warpspec_interp::{
    CommandRunner, CompiledRegisters, CompilerInput, EffectObserver, HeldUpdate, HeldWrite,
    LiveEffects, PendingWrites, ProbeAnswer, ProcessGrant, ReadyRun, StartupWrite, Stop,
};

use super::{Engine, Fallback, FallbackKind};

use crate::atomic::{AtomicFile, Installed};
use crate::runner::runtime::Probe;
use crate::tlc::tool::UserOutput;

warpspec_abi::effect_io!();

/// What a compiled search proposes to have printed and set
pub(super) fn proposed(registers: Registers, engine: Engine) -> Result<ProposedEffects, Stop> {
    match registers {
        Registers::Unchanged {} => Ok(ProposedEffects {
            rows: PathRows::Alike,
            ..ProposedEffects::default()
        }),
        Registers::Recorded(effects) => Ok(effects),
        Registers::Unavailable {} => Err(Stop::Fault(format!(
            "the {} runner answered without its registers",
            engine.name()
        ))),
    }
}

/// What a compiled search proposes to have printed and set, for the machine that checks its claim,
/// with the registers startup left where a finalizer may read one. A register of a kind the
/// claim cannot carry declines
pub(super) fn searched<'run>(
    ready: &ReadyRun<'run, LiveEffects>,
    input: &CompilerInput<'_>,
    registers: Registers,
    engine: Engine,
) -> Result<Result<(CompiledRegisters<'run>, ProposedEffects), Fallback>, Stop> {
    let effects = proposed(registers, engine)?;
    let left = match ready.prove_unused() {
        Some(proof) => CompiledRegisters::Unused(proof),
        None => {
            let Ok(entries) = (input.startup.registers.iter())
                .map(|(k, v)| v.clone().map(|v| (k.clone(), v)))
                .collect::<Result<Vec<_>, _>>()
            else {
                return Ok(Err(Fallback::new(
                    FallbackKind::Unsupported,
                    "noncanonical startup register".into(),
                )));
            };
            CompiledRegisters::Supplied(entries)
        }
    };
    Ok(Ok((left, effects)))
}

/// Who holds the check's one gate
#[derive(Debug)]
enum Run {
    /// Nobody yet: the check's machine takes it with its first effect, unless the check adopts
    /// tier 0's probe before then
    Unclaimed,
    /// The check's own machine
    Machine(RunHandle),
    /// Tier 0's probe, whose answer the check took; the machine it replaced makes no effect
    Probe(RunHandle),
    /// Nobody again: the held writes were committed, or a transition of the gate was refused
    Ended,
}

#[derive(Debug)]
struct Owner {
    gate: EffectGate,
    run: Run,
}

impl Owner {
    /// The gate and the machine's run on it, which the machine's first effect starts
    fn machine(&mut self) -> Result<(&mut EffectGate, &mut RunHandle), String> {
        if matches!(self.run, Run::Unclaimed) {
            let start = self.gate.grant_live(FirstOwner::Tier0);
            let run = start.and_then(|grant| RunHandle::begin(&mut self.gate, grant));
            self.run = Run::Machine(run.map_err(|e| e.to_string())?);
        }
        match &mut self.run {
            Run::Machine(run) => Ok((&mut self.gate, run)),
            Run::Probe(_) => Err("tier 0's probe answered the check in this run's place".into()),
            Run::Unclaimed | Run::Ended => Err("no run owns this effect".into()),
        }
    }

    /// Moves the machine's run past startup, which it ended once it makes a search effect, and
    /// gives its search authority
    fn search(&mut self) -> Result<(&mut EffectGate, &mut SearchAuthority), String> {
        if let (_, RunHandle::Startup(_)) = self.machine()? {
            let Run::Machine(start) = std::mem::replace(&mut self.run, Run::Ended) else {
                unreachable!("the machine holds the gate");
            };
            let search = start.evaluated(&mut self.gate, StartupOutcome::Evaluated);
            self.run = Run::Machine(search.map_err(|e| e.to_string())?);
        }
        match self.machine()? {
            (gate, RunHandle::Search(search)) => Ok((gate, search)),
            _ => Err("no search owns this effect".into()),
        }
    }

    /// Ends the run whose answer stands, the machine's or the probe's, and gives its search
    fn finish(&mut self) -> Result<RunHandle, String> {
        if !matches!(self.run, Run::Probe(_)) {
            self.search()?;
        }
        match std::mem::replace(&mut self.run, Run::Ended) {
            Run::Machine(run) | Run::Probe(run) => Ok(run),
            Run::Unclaimed | Run::Ended => Err("no run owns the held writes".into()),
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
pub(crate) struct CheckEffects {
    owner: Mutex<Owner>,
    user_output: UserOutput,
}

impl CheckEffects {
    /// An owner nobody holds yet, whose machine performs startup's effects unless the check
    /// adopts tier 0's probe before the first one
    pub(crate) fn new() -> Result<Arc<Self>, EffectGateError> {
        Self::with_user_output(UserOutput::Console)
    }

    pub(super) fn with_user_output(user_output: UserOutput) -> Result<Arc<Self>, EffectGateError> {
        // the machine keeps startup's values for every evaluation after the search, so
        // nothing evaluates startup again
        let gate = EffectGate::new(AfterSearch::Nothing)?;
        Ok(Arc::new(Self {
            owner: Mutex::new(Owner {
                gate,
                run: Run::Unclaimed,
            }),
            user_output,
        }))
    }

    /// The ledger tier 0's probe of this check reports its refusals to
    pub(crate) fn probe_ledger(&self) -> ProbeLedger {
        self.lock().gate.probe_ledger(SpeculativeRun::Tier0)
    }

    /// Releases the probe's answer and makes the probe the check's owner. The gate refuses a
    /// probe of another check, and any probe once the check's own machine made an effect
    pub(crate) fn adopt(&self, probe: Probe) -> Result<ProbeAnswer, EffectGateError> {
        let mut owner = self.lock();
        let Owner { gate, run } = &mut *owner;
        let (grant, answer) = probe.adopt(gate)?;
        *run = Run::Ended;
        *run = Run::Probe(RunHandle::adopted(gate, grant)?);
        Ok(answer)
    }

    /// The grant the check's machine runs under
    pub(crate) fn grant(self: &Arc<Self>) -> LiveEffects {
        LiveEffects::new(Arc::clone(self) as Arc<dyn EffectObserver>)
    }

    /// Whether no startup or search effect, print, register write, or host observation has
    /// claimed the check's gate
    pub(crate) fn is_unclaimed(&self) -> bool {
        matches!(self.lock().run, Run::Unclaimed)
    }

    fn lock(&self) -> MutexGuard<'_, Owner> {
        self.owner.lock().unwrap_or_else(|e| e.into_inner())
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
        let mut run = owner.finish().map_err(Error::other)?;
        let gate = &mut owner.gate;
        let RunHandle::Search(search) = &mut run else {
            return Err(Error::other("no search owns the held writes"));
        };
        let mut batch = Vec::new();
        for w in files.into_iter().chain(writes.into_writes()) {
            let ticket = search.reserve_write(gate).map_err(Error::other)?;
            batch.push(Held::new(ticket, w));
        }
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
    fn write(
        &self,
        path: &Path,
        apply: &mut dyn FnMut(WorldWritePermit<'_>),
    ) -> Result<(), String> {
        let mut owner = self.lock();
        let (gate, RunHandle::Startup(StartupHandle::Perform(start))) = owner.machine()? else {
            return Err("a write after startup, which the check holds until finalization".into());
        };
        let permit = gate.authorize_write(start).map_err(|e| e.to_string())?;
        self.user_output
            .before_startup_write(path)
            .map_err(|e| e.to_string())?;
        apply(permit);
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
                let (gate, RunHandle::Startup(StartupHandle::Perform(start))) = owner.machine()?
                else {
                    return Err("a startup process after startup ended".into());
                };
                // what a process gives depends on the world when it runs, which no evaluation
                // after startup can read again
                start
                    .observe(gate, Observation::Nondeterministic)
                    .map_err(|e| e.to_string())?;
                let permit = gate.authorize_process(start).map_err(|e| e.to_string())?;
                self.user_output
                    .before_startup_process()
                    .map_err(|e| e.to_string())?;
                launch(permit);
            }
            ProcessGrant::Finalizer => {
                let (gate, search) = owner.search()?;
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
        let permit = if startup {
            match owner.machine()? {
                (gate, RunHandle::Startup(StartupHandle::Perform(start))) => {
                    gate.authorize_print(start)
                }
                _ => return Err("a startup print after startup ended".into()),
            }
        } else {
            let (gate, search) = owner.search()?;
            gate.authorize_print(search)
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
        let (gate, RunHandle::Startup(StartupHandle::Perform(start))) = owner.machine()? else {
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

    fn command_runner(&self) -> Option<CommandRunner> {
        Some(crate::proc::output)
    }
}
