//! Whether a Java operator may run where it is evaluated
//!
//! An operator that reads or acts outside the spec does not run in a trace label's arguments,
//! which TLC never evaluates, nor among the entries of a function built in full, which TLC
//! evaluates only at the entries it applies. Nor does it run on a machine without the grant
//! its effect class needs

use warpspec_abi::effect_gate::{EffectEvent, Observation};
use warpspec_sema::hir::JavaNative;
use warpspec_sema::overrides::JavaOverride;

use super::Reach;
use crate::error::{Fault, R};
use crate::eval::{Deferral, Effects, Machine, Stage};
use crate::startup::StartupSite;

/// An operator that may run where it is being evaluated. [`Machine::admit`] alone makes one,
/// and a [`super::Call`] and every owner that reads, writes or runs a process takes one, so
/// none can act for an operator that was not admitted
#[derive(Clone, Copy)]
pub(super) struct Admitted(JavaNative);

impl Admitted {
    pub(super) fn op(self) -> JavaNative {
        self.0
    }
}

impl Machine<'_> {
    /// Admits `op`, or refuses it as unsupported before any of its arguments is evaluated, and
    /// records that startup read the world
    pub(super) fn admit(&self, op: JavaNative) -> R<Admitted> {
        let refused = |why: &str| Err(Fault::unsupported(format!("{} in {why}", op.name())));
        let reach = op.reach();
        if reach == Reach::Process
            && matches!(self.startup.at.get(), Some(StartupSite::Substitution(_)))
        {
            return refused("a constant substitution that TLC evaluates again at each use");
        }
        match (reach, self.effects()) {
            (Reach::Pure, _) | (_, Effects::Run) => {}
            // TLC reads the host once building its tableau, and a read changes nothing a later
            // evaluation sees, so another count of reads gives the same values
            (Reach::Read, Effects::Deferred(Deferral::Liveness)) => {}
            (
                Reach::Read | Reach::Registers | Reach::State | Reach::Random,
                Effects::Deferred(Deferral::Recount),
            ) => {}
            // a rehearsal runs on the registers of the row it repeats
            (Reach::Registers, Effects::Rehearsed) => {}
            (_, Effects::Rehearsed) => return refused(Deferral::Verification.site()),
            (_, Effects::Deferred(at)) => return refused(at.site()),
        }
        match reach {
            Reach::Read if !self.may_read(op) => {
                return refused("an evaluation that may not read the host");
            }
            Reach::Read if self.stage.get() == Stage::Startup => {
                self.observe(EffectEvent::Observe(Observation::World))?;
            }
            Reach::Write | Reach::Process if self.authority.host().is_none() => {
                return refused("an evaluation that may not change the host");
            }
            Reach::Read
            | Reach::Write
            | Reach::Process
            | Reach::Pure
            | Reach::Names
            | Reach::Registers
            | Reach::State
            | Reach::Random => {}
        }
        Ok(Admitted(op))
    }

    /// Whether this machine may make `op`'s read: IOEnv reads the run's environment, which a
    /// recorded run may have been given, and any other read needs the live host
    fn may_read(&self, op: JavaNative) -> bool {
        if op.id() == JavaOverride::IoEnv {
            self.authority.environment().is_some()
        } else {
            self.authority.reads().is_some()
        }
    }
}
