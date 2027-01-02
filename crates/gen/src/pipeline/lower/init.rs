//! Pack the verified Init event stream in TLC order, without filtering out duplicates
//!
//! The walk keeps the whole of Init's evidence, in TLC's order: every state it generates, kept
//! or pruned, at its ordinal ([`InitStates::order`]), repeats included as TLC generates them
//! (the search keeps the first), and how the walk ended ([`InitEnd`]). An Init that generates
//! nothing is [`InitEmission::Empty`], never a state of zero words; an Init that stops with an
//! error after generating some states keeps them, and the fault names its site, kind, stage
//! and how many states came before it. Init's prints and register writes are kept, each
//! numbered by how many states Init generated before it, for the run to do again; one the
//! CONSTRAINT makes on a state is numbered as `InitEffect::Check` at that state's place. A
//! state the CONSTRAINT prunes is generated and dropped, kept with its place for the
//! invariants TLC still checks on it. An Init that computes a value only a run would know is
//! declined rather than modelled

#![deny(clippy::wildcard_enum_match_arm)]

use std::collections::HashSet;

use warpspec_abi::{FaultKind, InitEffect};
pub use warpspec_lir::meta::InitEmission;
use warpspec_value::canon::{CanonValue, Tree};

use super::rep::Universes;
use super::state::Field;
use crate::pipeline::control::{ControlledError, Polling};
use crate::pipeline::core_ir::{InitAction, InitDecision, InitEvent, VerifiedProgram};
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{DeclineReason, DeclineRule, FaultSite, FaultSiteId};

/// Init's states, packed, with how many TLC generates and how the walk ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitStates {
    /// The kept states, `state_words` words each, in Init's order
    pub words: Vec<u64>,
    /// Every state Init generated before it ended, pruned, repeated and constraint-faulted ones too
    pub generated: u64,
    /// Init's prints and register writes in TLC's order, each numbered by how many initial
    /// states Init generated before it, which is when a run does it again
    pub start: Vec<(InitEffect, InitAction)>,
    /// The place in Init's order of each kept state: how many states Init generated before it
    pub at: Vec<u32>,
    /// The states the CONSTRAINT prunes, which TLC counts as generated and still checks the
    /// invariants on
    pub pruned: Vec<PrunedInit>,
    /// Whether Init ran to its end or stopped with an error
    pub end: InitEnd,
    /// Words per packed state
    pub state_words: usize,
}

/// How the walk of Init ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InitEnd {
    /// Every path of Init ran: the states generated are all of Init's
    Complete,
    /// Init stopped with an error, which TLC reports after the states generated before it
    Fault(InitFault),
    /// The last generated state failed before insertion into the visited table
    View {
        at: u32,
        state: Vec<u64>,
        raised: warpspec_abi::RaisedKind,
    },
}

/// Where Init stopped with an error
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitFault {
    /// The initial states generated before the error, kept and pruned alike: the error is on
    /// the state at this ordinal
    pub after: u32,
    /// The fault site that raised
    pub site: FaultSiteId,
    /// The fault the site raises
    pub fault: FaultKind,
    /// The site's label, as a report names it
    pub label: String,
    /// What TLC was evaluating
    pub stage: InitStage,
}

/// What TLC was evaluating when Init stopped
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InitStage {
    /// Init's own formula, before the state was generated
    Init,
    /// A CONSTRAINT on a state Init generated
    Constraint { index: usize, state: Vec<u64> },
    /// Listing a set the kept state holds unbuilt, so the state has no words
    Fingerprint,
}

/// One initial state at its ordinal in Init's order
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitEntry {
    /// The `index`th kept state
    Kept { at: u32, index: usize },
    /// The `index`th state the CONSTRAINT prunes
    Pruned { at: u32, index: usize },
}

impl InitEntry {
    /// The state's ordinal in Init's order
    pub fn at(self) -> u32 {
        match self {
            Self::Kept { at, .. } | Self::Pruned { at, .. } => at,
        }
    }
}

impl InitStates {
    /// Whether a later register read could observe a write in the generated prefix
    pub fn writes_registers(&self) -> bool {
        self.start
            .iter()
            .any(|(_, action)| matches!(action, InitAction::WriteRegister { .. }))
    }

    /// Whether Init generated any state
    pub fn emission(&self) -> InitEmission {
        InitEmission::of(self.generated)
    }

    /// Every state Init generated, kept and pruned, at its ordinal in Init's order
    pub fn order(&self) -> Vec<InitEntry> {
        let mut order: Vec<InitEntry> = self
            .at
            .iter()
            .enumerate()
            .map(|(index, &at)| InitEntry::Kept { at, index })
            .chain(
                self.pruned
                    .iter()
                    .enumerate()
                    .map(|(index, p)| InitEntry::Pruned { at: p.at, index }),
            )
            .collect();
        order.sort_by_key(|e| e.at());
        order
    }

    /// The kept states, repeats included, each `state_words` words
    pub fn kept(&self) -> impl Iterator<Item = &[u64]> + '_ {
        self.words.chunks_exact(self.state_words.max(1))
    }

    /// The kept states once repeats are dropped, as TLC counts them distinct
    pub fn distinct(&self) -> usize {
        self.kept().collect::<HashSet<_>>().len()
    }
}

/// An initial state the CONSTRAINT prunes
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrunedInit {
    /// Its place in Init's order
    pub at: u32,
    /// Its words, when the layout holds it
    pub words: Option<Vec<u64>>,
    /// Its variables' values, which a counterexample ending at it prints. None for one TLC
    /// left unbuilt
    pub vals: Vec<Option<CanonValue>>,
}

struct Packer<'a> {
    fields: &'a [Field],
    u: &'a Universes,
    sites: &'a [FaultSite],
    /// The group whose factors are taken apart in every kept state, where the layout does not
    /// show that they may be
    judge: Option<&'a Group>,
    out: InitStates,
}

impl Packer<'_> {
    fn event(&mut self, event: InitEvent) -> Result<(), DeclineReason> {
        let at = u32::try_from(self.out.generated).map_err(|_| DeclineReason::LayoutLimit {
            var: None,
            why: "more initial states than a place holds".into(),
        })?;
        match event {
            InitEvent::Effect(action) => self.out.start.push((InitEffect::Own(at), action)),
            InitEvent::Raise(site) => self.raise(site, at, InitStage::Init),
            InitEvent::Generated {
                values,
                checks,
                decision,
            } => {
                // TLC counts the occurrence before checking its constraint, even on a fault
                self.out.generated = u64::from(at) + 1;
                self.out
                    .start
                    .extend(checks.into_iter().map(|e| (InitEffect::Check(at), e)));
                match decision {
                    InitDecision::Keep => {
                        if let Some(group) = self.judge {
                            group.judge(values.iter().flatten())?;
                        }
                        let words =
                            self.pack(&values)?
                                .map_err(|why| DeclineReason::LayoutLimit {
                                    var: None,
                                    why: format!("an initial state does not fit the layout: {why}"),
                                })?;
                        self.out.words.extend(words);
                        self.out.at.push(at);
                    }
                    InitDecision::Prune => {
                        let words = self.pack(&values)?.ok();
                        self.out.pruned.push(PrunedInit {
                            at,
                            words,
                            vals: values,
                        });
                    }
                    InitDecision::Raise { index, site } => {
                        let state = self.pack(&values)?.map_err(|why| {
                            DeclineReason::LayoutLimit {
                                var: None,
                                why: format!(
                                    "the failing initial candidate does not fit the layout: {why}"
                                ),
                            }
                        })?;
                        self.raise(site, at, InitStage::Constraint { index, state });
                    }
                    InitDecision::Unbuildable(site) => {
                        self.raise(site, at, InitStage::Fingerprint);
                    }
                }
            }
        }
        Ok(())
    }

    fn raise(&mut self, site: FaultSiteId, after: u32, stage: InitStage) {
        let s = &self.sites[site.0 as usize];
        self.out.end = InitEnd::Fault(InitFault {
            after,
            site,
            fault: s.fault(),
            label: s.label.clone(),
            stage,
        });
    }

    /// The state `vals` packed, or why the layout does not hold it
    fn pack(&self, vals: &[Option<CanonValue>]) -> Result<Result<Vec<u64>, String>, DeclineReason> {
        if vals.len() != self.fields.len() {
            return Err(DeclineRule::IncompatibleRegisterForm
                .with_detail("an initial state of another number of variables than the layout's"));
        }
        let mut words = vec![0u64; self.out.state_words];
        for (f, v) in self.fields.iter().zip(vals) {
            // the bits of a variable left unbuilt say nothing, as in a pruned successor
            if let Some(v) = v
                && let Err(why) = f.pack(v, self.u, &mut words)
            {
                return Ok(Err(why));
            }
        }
        Ok(Ok(words))
    }
}

/// Pack every occurrence of the verified Init, through its first fault
pub(crate) fn states(
    program: &VerifiedProgram,
    fields: &[Field],
    u: &Universes,
    (judge, tree): (Option<&Group>, &Tree),
    state_words: usize,
    control: Polling<'_>,
) -> Result<InitStates, ControlledError> {
    let mut packer = Packer {
        fields,
        u,
        sites: &program.program().sites,
        judge,
        out: InitStates {
            words: Vec::new(),
            generated: 0,
            start: Vec::new(),
            at: Vec::new(),
            pruned: Vec::new(),
            end: InitEnd::Complete,
            state_words,
        },
    };
    program.init_events(tree, control, |event| packer.event(event))?;
    Ok(packer.out)
}
