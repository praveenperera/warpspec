//! The PROPERTIES' checks the ordered walk of a GPU search makes, in TLC's order
//!
//! The device's own passes report that a PROPERTY failed but not which failure TLC meets first.
//! The walk that settles the failure evaluates the atoms again on each state and step it
//! passes, in the admitted module's own code compiled for the CPU, so every GPU backend settles
//! alike and no kernel records more

use warpspec_abi::check_order::Fate;
use warpspec_abi::check_order::live::{
    AtomAt, NextStates, PropCheck, RaisedOn, atom_holds, first_failed_prop,
};
use warpspec_abi::wire::claim::{
    Check, Edge as ClaimEdge, Fault, InitialCheck, Predicate, RaisedStep, StoppedStep,
    SuccessorCheck,
};
use warpspec_abi::{FaultCause, RaisedKind, TrapReason};
use warpspec_cranelift::LiveModel;
use warpspec_lir::meta::LiveMeta;
use warpspec_trace::{Candidate, Edge, Properties, next_states};

use super::{DeviceRequest, DeviceStop};

/// The first PROPERTY check the ordered walk fails
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum PropertyFailure {
    /// On the last initial state
    Initial(InitialCheck),
    /// On the last successor
    Successor(SuccessorCheck),
    /// In TLC's liveness step, once the last row passed
    Expanded(RaisedStep),
    /// An atom that gives no answer of TLC's
    Stopped(AtomStop),
}

/// Why an atom gives no answer of TLC's
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum AtomStop {
    /// It left the state encoding or hit a compiled trap
    Trap(Option<TrapReason>),
    /// The module cannot tell what this atom raised
    Unclassified(String),
    /// Its code names no check of the model
    Invalid,
}

/// What a search checks of the PROPERTIES
pub(super) enum PropertyChecks<'m> {
    /// The model has none
    None,
    /// The model's atoms, and its tables
    Compiled(Box<Atoms<'m>>),
}

pub(super) struct Atoms<'m> {
    live: &'m LiveMeta,
    model: LiveModel,
    /// Whether the PROPERTIES need TLC's liveness checker, not only checks on states and steps
    temporal: bool,
    state_bits: Vec<u64>,
    step_bits: Vec<u64>,
}

impl<'m> PropertyChecks<'m> {
    /// The checks of the module `request` admitted. `why` says what stays unanswered where they
    /// cannot run: a request for metadata alone has no module
    pub(super) fn of(
        request: &DeviceRequest<'m>,
        why: impl FnOnce() -> String,
    ) -> Result<Self, DeviceStop> {
        if !request.meta().live() {
            return Ok(Self::None);
        }
        let (Some(live), Some(module)) = (request.meta().live_meta(), request.module()) else {
            return Err(DeviceStop::Liveness(why()));
        };
        let model = LiveModel::compile(module)
            .map_err(|e| DeviceStop::Liveness(format!("{}: {e}", why())))?
            .ok_or_else(|| DeviceStop::Liveness(why()))?;
        Ok(Self::Compiled(Box::new(Atoms {
            live,
            temporal: request.claim().liveness,
            state_bits: vec![0; model.state_words()],
            step_bits: vec![0; model.step_words()],
            model,
        })))
    }

    /// TLC's liveness step on `source`, whose `row` ended in a failure, over the successors it
    /// kept first. None without temporal checks
    pub(super) fn stopped_step(
        &mut self,
        source: &[u64],
        initial: bool,
        row: &[Edge],
    ) -> Result<Option<StoppedStep>, AtomStop> {
        let Self::Compiled(atoms) = self else {
            return Ok(None);
        };
        if !atoms.temporal {
            return Ok(None);
        }
        Ok(Some(match atoms.liveness_step(source, initial, row)? {
            Some(raised) => StoppedStep::Raised(raised),
            None => StoppedStep::Passed,
        }))
    }

    fn check(
        &mut self,
        made: impl FnOnce(&mut Atoms<'m>) -> Result<Option<PropertyFailure>, AtomStop>,
    ) -> Option<PropertyFailure> {
        match self {
            Self::None => None,
            Self::Compiled(atoms) => {
                made(atoms).unwrap_or_else(|stop| Some(PropertyFailure::Stopped(stop)))
            }
        }
    }
}

impl Properties for PropertyChecks<'_> {
    type Failure = PropertyFailure;

    fn found(&mut self, state: &[u64]) -> Option<PropertyFailure> {
        self.check(|atoms| Ok(atoms.found(state)?.map(PropertyFailure::Initial)))
    }

    fn initial(&mut self, state: &[u64], fate: Fate) -> Option<PropertyFailure> {
        self.check(|atoms| Ok(atoms.initial(state, fate)?.map(PropertyFailure::Initial)))
    }

    fn step(&mut self, source: &[u64], state: &[u64], fate: Fate) -> Option<PropertyFailure> {
        self.check(|atoms| {
            Ok(atoms
                .step(source, state, fate)?
                .map(PropertyFailure::Successor))
        })
    }

    fn expanded(&mut self, source: &[u64], initial: bool, row: &[Edge]) -> Option<PropertyFailure> {
        self.check(|atoms| {
            if !atoms.temporal {
                return Ok(None);
            }
            Ok(atoms
                .liveness_step(source, initial, row)?
                .map(PropertyFailure::Expanded))
        })
    }
}

impl Atoms<'_> {
    fn found(&mut self, state: &[u64]) -> Result<Option<InitialCheck>, AtomStop> {
        if !self.temporal || self.live.state_atoms == 0 {
            return Ok(None);
        }
        self.state_bits.fill(0);
        let code = self.model.live_state(state, true, &mut self.state_bits);
        let at = self
            .live
            .atom_at(code, true, |a| atom_holds(&self.state_bits, a));
        match at {
            Some(AtomAt::Found) => {
                let (which, fault) = self.raised_atom(0, code, state, state)?;
                Ok(Some(InitialCheck::Atom { which, fault }))
            }
            Some(AtomAt::Initial | AtomAt::Expanded) | None => Ok(None),
        }
    }

    fn initial(&mut self, state: &[u64], fate: Fate) -> Result<Option<InitialCheck>, AtomStop> {
        let props = &self.live.init;
        if props.is_empty() {
            return Ok(None);
        }
        self.state_bits.fill(0);
        let code = self
            .model
            .live_init(state, &mut self.state_bits)
            .ok_or(AtomStop::Invalid)?;
        let (k, predicate) = match first_failed_prop(props, code, &self.state_bits) {
            PropCheck::Holds => return Ok(None),
            PropCheck::Violated(k) => (k, Predicate::Violated {}),
            PropCheck::Raised(k) => {
                let atom = props[k].1;
                let fault = self.fault(self.model.atom_fault(state, state, atom), atom)?;
                (k, Predicate::Raised { fault })
            }
        };
        Ok(Some(InitialCheck::Property {
            which: named(k, &props[k].0)?,
            fate,
            predicate,
        }))
    }

    fn step(
        &mut self,
        source: &[u64],
        state: &[u64],
        fate: Fate,
    ) -> Result<Option<SuccessorCheck>, AtomStop> {
        let props = &self.live.action;
        if props.is_empty() {
            return Ok(None);
        }
        self.step_bits.fill(0);
        let code = self
            .model
            .live_step(source, state, true, &mut self.step_bits);
        let (k, predicate) = match first_failed_prop(props, code, &self.step_bits) {
            PropCheck::Holds => return Ok(None),
            PropCheck::Violated(k) => (k, Predicate::Violated {}),
            PropCheck::Raised(k) => {
                let atom = self.live.state_atoms + props[k].1;
                let fault = self.fault(self.model.step_fault(source, state), atom)?;
                (k, Predicate::Raised { fault })
            }
        };
        Ok(Some(SuccessorCheck::ActionProperty {
            which: named(k, &props[k].0)?,
            fate,
            predicate,
        }))
    }

    fn liveness_step(
        &self,
        source: &[u64],
        initial: bool,
        row: &[Edge],
    ) -> Result<Option<RaisedStep>, AtomStop> {
        if self.live.solutions.is_empty() {
            return Ok(None);
        }
        let mut next = StepAtoms::new(&self.model, source, initial, next_states(source, row));
        let Some(raised) = self
            .live
            .ordered_solutions()
            .find_map(|s| s.first_raised(&mut next))
        else {
            return Ok(None);
        };
        let state_atoms = self.live.state_atoms;
        let (on, (atom, fault)) = match raised.on {
            RaisedOn::Source => (source, self.raised_atom(0, raised.code, source, source)?),
            RaisedOn::Step(i) => {
                let to = next.to[i];
                (to, self.raised_atom(state_atoms, raised.code, source, to)?)
            }
            RaisedOn::State(i) => {
                let to = next.to[i];
                (to, self.raised_atom(0, raised.code, to, to)?)
            }
        };
        // the first step the constraints kept, else the stuttering step TLC adds
        let edge = row
            .iter()
            .find(|e| matches!(&e.result, Candidate::Kept { state, .. } if state == on))
            .map_or(ClaimEdge::Stutter {}, |e| ClaimEdge::Real {
                occurrence: e.claim_occurrence(),
            });
        Ok(Some(RaisedStep { edge, atom, fault }))
    }

    /// The atom of `code`, past the first `base`, and what it raised on `s` or `s -> t`
    fn raised_atom(
        &self,
        base: u32,
        code: u32,
        s: &[u64],
        t: &[u64],
    ) -> Result<(Check, Fault), AtomStop> {
        let atom = code
            .checked_sub(1)
            .and_then(|k| base.checked_add(k))
            .ok_or(AtomStop::Invalid)?;
        let name = self
            .live
            .atom_names
            .get(atom as usize)
            .ok_or(AtomStop::Invalid)?;
        let fault = self.fault(self.model.atom_fault(s, t, atom), atom)?;
        Ok((named(atom as usize, name)?, fault))
    }

    /// What `atom` raised, from its `FAULT_*` code
    fn fault(&self, code: u32, atom: u32) -> Result<Fault, AtomStop> {
        let unclassified = || AtomStop::Unclassified(self.live.atom_name(0, atom + 1).to_owned());
        let cause = FaultCause::from_code(code).ok_or_else(unclassified)?;
        match cause.raised() {
            Some(RaisedKind::Unknown) => Err(unclassified()),
            Some(
                raised @ (RaisedKind::Assert
                | RaisedKind::Core
                | RaisedKind::Module
                | RaisedKind::Undefined),
            ) => Ok(Fault { site: 0, raised }),
            None => Err(AtomStop::Trap(cause.trap_reason())),
        }
    }
}

fn named(index: usize, name: &str) -> Result<Check, AtomStop> {
    Ok(Check {
        index: u32::try_from(index).map_err(|_| AtomStop::Invalid)?,
        name: name.to_owned().try_into().map_err(|_| AtomStop::Invalid)?,
    })
}

/// The atoms of one liveness step, a next state's evaluated only once a tableau reads it
struct StepAtoms<'a> {
    model: &'a LiveModel,
    source: u32,
    steps: Vec<u32>,
    to: Vec<&'a [u64]>,
    states: Vec<Option<(u32, Vec<u64>)>>,
}

impl<'a> StepAtoms<'a> {
    fn new(model: &'a LiveModel, source: &[u64], initial: bool, to: Vec<&'a [u64]>) -> Self {
        let mut bits = vec![0; model.step_words()];
        let steps = to
            .iter()
            .map(|t| {
                bits.fill(0);
                model.live_step(source, t, false, &mut bits)
            })
            .collect();
        Self {
            model,
            source: model.live_state(source, initial, &mut vec![0; model.state_words()]),
            steps,
            states: vec![None; to.len()],
            to,
        }
    }
}

impl NextStates for StepAtoms<'_> {
    fn count(&self) -> usize {
        self.to.len()
    }

    fn source(&mut self) -> u32 {
        self.source
    }

    fn step(&mut self, i: usize) -> u32 {
        self.steps[i]
    }

    fn state(&mut self, i: usize) -> (u32, &[u64]) {
        let (code, bits) = self.states[i].get_or_insert_with(|| {
            let mut bits = vec![0; self.model.state_words()];
            (self.model.live_state(self.to[i], false, &mut bits), bits)
        });
        (*code, bits)
    }
}
