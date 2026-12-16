//! What a machine may do outside the evaluation it runs, chosen by type where the machine is
//! made: [`NoEffects`] refuses every print, read of the world and file or process effect,
//! [`Recorded`] keeps prints and observations in a private ledger and touches nothing outside,
//! and [`Live`] performs them through the owner of the run's
//! [`warpspec_abi::effect_gate::EffectGate`]
//!
//! A machine holds its authority for its whole life, so no evaluation can widen it: a probe
//! made with [`NoEffects`] or [`Recorded`] has no owner to ask for a write permit at all

use std::cell::RefCell;
use std::sync::Arc;

use warpspec_abi::SpeculativeLedger;
use warpspec_abi::effect_gate::{AfterSearch, EffectEvent, EffectGate, SpeculativeRun};

use crate::java::{EffectObserver, EffectPolicy};

/// A machine's authority over effects, as one of the [`Capability`] types grants it; public
/// only so the sealed grant can name it, and never exported from the crate
pub enum Authority {
    /// Every effect fails the evaluation that reaches it
    NoEffects,
    /// Prints and observations stay in a private ledger, and world effects are refused
    Recorded(RefCell<SpeculativeLedger>),
    /// The owner of the run's gate performs each effect and accounts for it
    Live(Arc<dyn EffectObserver>),
}

impl Authority {
    /// The authority a caller's [`EffectPolicy`] asks for: the owner's where there is one,
    /// else a private record
    pub(crate) fn of(policy: EffectPolicy) -> Self {
        match policy {
            Some(owner) => grant(Live(owner)),
            None => grant(Recorded),
        }
    }

    /// What a machine on another thread of the same run is granted: the same owner, or a
    /// private record or no effects of its own
    pub(crate) fn share(&self) -> Shared {
        match self {
            Authority::NoEffects => Shared::NoEffects,
            Authority::Recorded(_) => Shared::Recorded,
            Authority::Live(owner) => Shared::Live(owner.clone()),
        }
    }

    /// The owner that performs world effects, none where this authority grants none
    pub(crate) fn owner(&self) -> Option<&dyn EffectObserver> {
        match self {
            Authority::Live(owner) => Some(owner.as_ref()),
            Authority::NoEffects | Authority::Recorded(_) => None,
        }
    }

    /// Whether this authority lets an evaluation read or change anything outside the
    /// machine: the environment, a file or a process
    pub(crate) fn reaches_world(&self) -> bool {
        match self {
            Authority::NoEffects => false,
            Authority::Recorded(_) | Authority::Live(_) => true,
        }
    }

    /// Whether this authority lets the run touch the world outside it
    pub(crate) fn is_live(&self) -> bool {
        matches!(self, Authority::Live(_))
    }

    /// The private ledger a recorded run keeps
    fn recorded() -> RefCell<SpeculativeLedger> {
        RefCell::new(
            EffectGate::new(AfterSearch::Nothing)
                .expect("a private gate needs no owner")
                .speculative_ledger(SpeculativeRun::Tier0),
        )
    }

    /// Accounts for `event` before it happens, `Err` with why where this authority refuses it
    pub(crate) fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        match self {
            Authority::NoEffects => Err(format!(
                "{} in an evaluation that may have no effects",
                event_name(event)
            )),
            Authority::Recorded(ledger) => {
                ledger.borrow_mut().record(event);
                Ok(())
            }
            Authority::Live(owner) => owner.record(event, startup),
        }
    }

    /// Prints `line` to `output` as this authority allows, `Err` with why where it refuses
    pub(crate) fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        match self {
            Authority::NoEffects => Err("a print in an evaluation that may have no effects".into()),
            Authority::Recorded(ledger) => {
                ledger.borrow_mut().buffer_print(output, line);
                Ok(())
            }
            Authority::Live(owner) => owner.print(startup, output, line),
        }
    }
}

/// An [`Authority`] as it crosses to another thread of the same run, where each machine
/// keeps a ledger of its own
#[derive(Clone, Debug)]
pub(crate) enum Shared {
    NoEffects,
    Recorded,
    Live(Arc<dyn EffectObserver>),
}

impl Shared {
    /// The authority a machine on this thread holds
    pub(crate) fn authority(&self) -> Authority {
        match self {
            Shared::NoEffects => grant(NoEffects),
            Shared::Recorded => grant(Recorded),
            Shared::Live(owner) => grant(Live(owner.clone())),
        }
    }
}

fn event_name(event: EffectEvent) -> &'static str {
    match event {
        EffectEvent::RegisterWrite => "a TLCSet",
        EffectEvent::External(_) => "a print or a world effect",
        EffectEvent::Observe(_) => "a read of the world outside the spec",
    }
}

mod sealed {
    /// Keeps the set of capabilities closed: each grants exactly one [`super::Authority`]
    pub trait Grant {
        fn authority(self) -> super::Authority;
    }
}

/// A grant of what a machine may do outside its evaluation: [`NoEffects`], [`Recorded`] or
/// [`Live`]
pub trait Capability: sealed::Grant {}

/// No effect at all: a print, a TLCSet, a read of the world, a file write or a process fails
/// the evaluation that reaches it
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoEffects;

/// Prints, register writes and reads of the world are kept privately, for the caller to
/// adopt or drop; a file write or a process is refused
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Recorded;

/// Effects run through their owner, which holds the run's gate and grants each permit
#[derive(Clone, Debug)]
pub struct Live(Arc<dyn EffectObserver>);

impl Live {
    /// The capability whose effects `owner` performs
    pub fn new(owner: Arc<dyn EffectObserver>) -> Self {
        Live(owner)
    }
}

impl sealed::Grant for NoEffects {
    fn authority(self) -> Authority {
        Authority::NoEffects
    }
}

impl sealed::Grant for Recorded {
    fn authority(self) -> Authority {
        Authority::Recorded(Authority::recorded())
    }
}

impl sealed::Grant for Live {
    fn authority(self) -> Authority {
        Authority::Live(self.0)
    }
}

impl Capability for NoEffects {}
impl Capability for Recorded {}
impl Capability for Live {}

/// The authority `cap` grants
pub(crate) fn grant(cap: impl Capability) -> Authority {
    sealed::Grant::authority(cap)
}

#[cfg(test)]
mod tests {
    use warpspec_abi::effect_gate::{EffectEvent, Observation};

    use super::{NoEffects, Recorded, grant};

    /// An effect-free machine refuses every effect, and a recorded one keeps prints and
    /// reads privately and has no owner to perform a world effect
    #[test]
    fn capabilities_bound_what_a_machine_may_do() {
        let none = grant(NoEffects);
        let mut out = Vec::new();
        assert!(none.print(false, &mut out, vec!["x".into()]).is_err());
        assert!(
            none.record(EffectEvent::Observe(Observation::World), false)
                .is_err()
        );
        assert!(none.record(EffectEvent::RegisterWrite, false).is_err());
        assert!(out.is_empty());
        assert!(none.owner().is_none());

        let recorded = grant(Recorded);
        recorded
            .print(false, &mut out, vec!["x".into()])
            .expect("a recorded print");
        assert_eq!(out, vec![vec!["x".to_string()]]);
        recorded
            .record(EffectEvent::Observe(Observation::World), false)
            .expect("a recorded read");
        assert!(recorded.owner().is_none());
        assert!(!recorded.is_live());
    }
}
