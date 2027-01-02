//! What an operator may do to the host: the run's [`EffectObserver`], and the grant each read,
//! write and process needs before it happens

use std::path::Path;

use warpspec_abi::effect_gate::{EffectEvent, ProcessPermit, WorldWritePermit};
use warpspec_abi::wire::ProposedPrints;
use warpspec_sema::hir::JavaNative;

use crate::capability::{HeldBy, ProcessGrant, WriteGrant};
use crate::check::{PrintPhase, WitnessMismatch};
use crate::error::{Fault, R};
use crate::eval::{Effects, Machine, Stage};
use crate::execution::{Context, Counterexample, Final};
use crate::host::{CommandRunner, GrantedWrite, HostReads, HostServices};

/// Whether a file operation still needs permission to change the world
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StartupWrite {
    /// Ask for a live write before touching the file
    Pending,
    /// Check that the file opens, which decides the operator's value, and leave it as it is
    Withheld,
}

/// The caller that owns the run and decides whether a startup operation can proceed
pub trait EffectObserver: std::fmt::Debug + Send + Sync {
    /// Execute one startup write while the owner holds its permit
    fn write(&self, path: &Path, apply: &mut dyn FnMut(WorldWritePermit<'_>))
    -> Result<(), String>;

    /// Launch one command while the owner holds the permit for `grant`
    fn process(
        &self,
        grant: ProcessGrant,
        launch: &mut dyn FnMut(ProcessPermit<'_>),
    ) -> Result<(), String>;

    /// Keep the structured line with this evaluation until publication
    fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String>;

    /// Whether the run makes a startup write or only checks that it could
    fn startup_write(&self, path: &Path) -> StartupWrite;

    /// Accounts for an event before it happens, refusing any unavailable effect
    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String>;

    /// Lets the checker create its own output file `path`, a `-dump` or a simulated trace
    /// that no spec evaluation writes, or refuses it with why
    fn permit_output(&self, path: &Path) -> Result<(), String>;

    /// Custom runner for authorized child commands (such as process-group tracking); `None`
    /// runs commands directly
    fn command_runner(&self) -> Option<CommandRunner> {
        None
    }
}

impl<'p> Machine<'p> {
    pub(crate) fn observe(&self, event: EffectEvent) -> R<()> {
        self.authority
            .record(event, self.stage.get() == Stage::Startup)
            .map_err(Fault::unsupported)
    }

    pub(crate) fn print_line(&self, line: Vec<String>) -> R<()> {
        if self.effects() == Effects::Rehearsed {
            let mut proposed = self.output.proposed.borrow_mut();
            let Some(proposed) = proposed.as_mut() else {
                return Ok(());
            };
            let claimed = proposed.next();
            if claimed.as_ref() != Some(&line) {
                return Err(WitnessMismatch::Print {
                    claimed,
                    actual: line,
                }
                .into_fault());
            }
        }
        // the host gives back the lines it lets print
        let mut allowed = Vec::with_capacity(1);
        self.authority
            .print(self.stage.get() == Stage::Startup, &mut allowed, line)
            .map_err(Fault::unsupported)?;
        for values in allowed {
            self.output.prints.record(values);
        }
        Ok(())
    }

    /// Makes the lines of `prints` as the run that confirms their claim comes to each
    pub(crate) fn confirm_prints(&self, prints: ProposedPrints) {
        let ProposedPrints { initial, search } = prints;
        let mut lines = initial;
        lines.extend(search.into_iter().flat_map(|search| search.lines));
        *self.output.proposed.borrow_mut() = Some(lines.into_iter());
    }

    /// Prints what a compiled search printed, each line in the phase it belongs to, and leaves
    /// the check where the search stopped
    pub(crate) fn print_proposed(&self, prints: ProposedPrints) -> R<()> {
        let ProposedPrints { initial, search } = prints;
        let log = &self.output.prints;
        log.within(PrintPhase::Initial, || {
            initial
                .into_iter()
                .try_for_each(|line| self.print_line(line))
        })?;
        let Some(search) = search else {
            return Ok(());
        };
        log.end_initial();
        let mut levels = search.levels.into_iter().peekable();
        for (at, line) in (0u64..).zip(search.lines) {
            while let Some((depth, _)) = levels.next_if(|(_, start)| *start <= at) {
                log.start_level(depth);
            }
            self.print_line(line)?;
        }
        levels.for_each(|(depth, _)| log.start_level(depth));
        Ok(())
    }

    /// The run's host, which `op` needs to `what`; refused where this machine may not change it
    pub(super) fn host(&self, op: &str, what: &str) -> R<&'p HostServices> {
        self.authority.host().ok_or_else(|| {
            Fault::unsupported(format!(
                "{op} {what}, in an evaluation that may not change the host"
            ))
        })
    }

    /// What the run reads of the host, which `op` needs to `what`; refused where this machine
    /// may not read it
    pub(super) fn reads(&self, op: &str, what: &str) -> R<&HostReads> {
        self.authority.reads().ok_or_else(|| {
            Fault::unsupported(format!(
                "{op} {what}, in an evaluation that may not read the host"
            ))
        })
    }

    /// The host that runs a process for `op`, and when: once at startup, or in a POSTCONDITION
    /// of a check that found nothing once nothing the check holds is left unwritten, since
    /// TLC's process sees every file the check wrote before it, and a held write or staged
    /// dump has not reached the disk; never for each state, nor in a run the caller may discard
    pub(super) fn process_grant(
        &self,
        op: JavaNative,
        what: &str,
    ) -> R<(&'p HostServices, ProcessGrant)> {
        let refuse = |why: &str| Err(Fault::unsupported(format!("{} {what}, {why}", op.name())));
        let grant = match &*self.context() {
            Context::Postcondition(Final {
                counterexample: Counterexample::Empty,
                ..
            }) => ProcessGrant::Finalizer,
            // TLC wrote the trace files of its counterexample before the POSTCONDITION
            Context::Postcondition(_) => {
                return refuse("which would run before the trace files TLC writes first");
            }
            Context::Running if self.stage.get() == Stage::Startup => ProcessGrant::Startup,
            Context::Alias(_) | Context::Label(_) | Context::Running => {
                return refuse("which cannot run for each state outside ordered evaluation");
            }
        };
        if self.cancellable() {
            return refuse("which cannot run for each state outside ordered evaluation");
        }
        if grant == ProcessGrant::Finalizer
            && (!self.output.pending_writes.borrow().is_empty() || self.prog.dump.is_some())
        {
            return refuse("which would run before a write the check holds reaches the disk");
        }
        // the process must not see an argument no answer may rest on
        self.prog.check_order().map_err(Fault::unsupported)?;
        Ok((self.host(&op.name(), what)?, grant))
    }

    /// The grant for a file write of `op`: startup's, which runs once, or a hold on the write
    /// of an ALIAS in one of TLC's passes over a counterexample or of a POSTCONDITION; never
    /// one for each state, nor in a run the caller may discard
    fn write_grant(&self, op: JavaNative, what: &str) -> R<(&'p HostServices, WriteGrant)> {
        let grant = match &*self.context() {
            Context::Alias(_) | Context::Postcondition(_) => {
                Some(WriteGrant::Held(HeldBy::Finalizer))
            }
            Context::Running if self.stage.get() == Stage::Startup => Some(WriteGrant::Startup),
            Context::Label(_) | Context::Running => None,
        };
        match grant {
            Some(grant) if !self.cancellable() => {
                // nor may a file hold one
                self.prog.check_order().map_err(Fault::unsupported)?;
                Ok((self.host(&op.name(), what)?, grant))
            }
            Some(_) | None => Err(Fault::unsupported(format!(
                "{} {what}, which cannot run for each state outside ordered evaluation",
                op.name()
            ))),
        }
    }

    pub(super) fn write_with<T>(
        &self,
        op: JavaNative,
        path: &Path,
        shown: &str,
        mut apply: impl FnMut(GrantedWrite<'_>) -> R<T>,
    ) -> R<T> {
        let (host, grant) = self.write_grant(op, &format!("writes {shown}"))?;
        let by = match grant {
            WriteGrant::Startup => {
                let mut result = None;
                host.write(path, &mut |granted| {
                    self.output.changed_world.set(true);
                    result = Some(apply(granted));
                })
                .map_err(|why| {
                    Fault::unsupported(format!("{} writes {shown}, {why}", op.name()))
                })?;
                return result
                    .ok_or_else(|| Fault::Internal("missing startup write permit".into()))?;
            }
            WriteGrant::Held(by) => by,
        };
        let mut slot = None;
        let result = apply(GrantedWrite::held(host, &mut slot))?;
        if let Some(held) = slot {
            self.hold(held, by)?;
        }
        Ok(result)
    }
}
