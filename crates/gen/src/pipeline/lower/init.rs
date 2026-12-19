//! Init's states, enumerated at compile time: the specializer leaves Init with every value
//! known, so its action region is walked here in TLC's order and each state it generates packed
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

use std::collections::{HashMap, HashSet};

use warpspec_abi::{FaultKind, InitEffect};
pub use warpspec_lir::meta::InitEmission;
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{CanonValue, Node, Reader, to_tlc_string};

use super::rep::Universes;
use super::state::Field;
use crate::pipeline::core_ir::{
    Action, CoreExpr, CoreVal, Def, Effect, EffectPhase, EffectSite, Generated, Judge, Stmt, TempId,
};
use crate::pipeline::types::{DeclineReason, FaultSite, FaultSiteId};

/// Init's states, packed, with how many TLC generates and how the walk ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InitStates {
    /// The kept states, `state_words` words each, in Init's order
    pub words: Vec<u64>,
    /// Every state Init generated before it ended, pruned, repeated and constraint-faulted ones too
    pub generated: u64,
    /// Whether Init writes a register, which only a later read could observe
    pub writes_registers: bool,
    /// Init's prints and register writes in TLC's order, each numbered by how many initial
    /// states Init generated before it, which is when a run does it again
    pub start: Vec<(u64, Start)>,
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitStage {
    /// Init's own formula, before the state was generated
    Init,
    /// A CONSTRAINT on a state Init generated
    Constraint,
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
    /// Its variables' values, which a counterexample ending at it prints
    pub vals: Vec<CanonValue>,
}

/// One of Init's effects, as a run does it again
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Start {
    /// `TLCSet(i, v)`
    Set(StartupRegister, CanonValue),
    /// A print: the one-line text of each value, `Print`'s two or `PrintT`'s one
    Print(Vec<String>),
}

/// Whether the walk goes on after a step, or Init stopped with an error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Go {
    On,
    Stopped,
}

/// Which stage of Init the walk is evaluating and, inside CONSTRAINT, the ordinal already counted
/// for the candidate state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EvalStage {
    Init,
    Constraint { at: u32 },
}

struct Walk<'a> {
    fields: &'a [Field],
    u: &'a Universes,
    sites: &'a [FaultSite],
    out: InitStates,
}

fn unsupported(why: impl Into<String>) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why: why.into() }
}

/// The temporaries one path through Init bound
type Temps = HashMap<TempId, CanonValue>;

impl Walk<'_> {
    fn val(&self, p: &Temps, v: &CoreVal) -> Result<CanonValue, DeclineReason> {
        match v {
            CoreVal::Static(c) => Ok(c.clone()),
            CoreVal::Dynamic(t, _) => p
                .get(t)
                .cloned()
                .ok_or_else(|| unsupported("an Init value known only at run time")),
        }
    }

    /// `v` as TLC prints it on one line
    fn text(&self, p: &Temps, v: &CoreVal) -> Result<String, DeclineReason> {
        Ok(to_tlc_string(&Reader, &self.val(p, v)?))
    }

    fn truth(&self, p: &Temps, v: &CoreVal) -> Result<bool, DeclineReason> {
        match self.val(p, v)?.node() {
            Node::Bool(b) => Ok(b),
            Node::Int(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => Err(unsupported("an Init condition that is no Boolean")),
        }
    }

    /// Init stops with the error `site` raises: the walk records it and goes no further
    fn raise(&mut self, site: FaultSiteId, stage: EvalStage) -> Result<Go, DeclineReason> {
        let Some(s) = self.sites.iter().find(|s| s.id == site) else {
            return Err(unsupported(
                "an Init error at a fault site the program does not name",
            ));
        };
        let (after, stage) = match stage {
            EvalStage::Init => (self.place()?, InitStage::Init),
            EvalStage::Constraint { at } => (at, InitStage::Constraint),
        };
        self.out.end = InitEnd::Fault(InitFault {
            after,
            site,
            fault: s.fault,
            label: s.label.clone(),
            stage,
        });
        Ok(Go::Stopped)
    }

    /// Does `stmts` on path `p`, evaluating `stage`
    fn stmts(
        &mut self,
        stmts: &[Stmt],
        p: &mut Temps,
        stage: EvalStage,
    ) -> Result<Go, DeclineReason> {
        for s in stmts {
            match s {
                Stmt::Let {
                    dst,
                    def: Def::Expr(CoreExpr::Val(v)),
                    ..
                } => {
                    let v = self.val(p, v)?;
                    p.insert(*dst, v);
                }
                Stmt::Let {
                    def: Def::Expr(_), ..
                }
                | Stmt::If { .. }
                | Stmt::Fold { .. } => {
                    return Err(unsupported("an Init value known only at run time"));
                }
                Stmt::Let {
                    def: Def::ReadRegister { .. },
                    ..
                } => {
                    return Err(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: "an Init that reads a register as it runs".into(),
                    });
                }
                Stmt::Check { cond, site } => {
                    if !self.truth(p, cond)? {
                        return self.raise(*site, stage);
                    }
                }
                Stmt::Effect { effect, site } => self.effect(effect, site, p, stage)?,
            }
        }
        Ok(Go::On)
    }

    /// Keeps one of Init's effects at its place in Init's order
    fn effect(
        &mut self,
        effect: &Effect,
        site: &EffectSite,
        p: &Temps,
        stage: EvalStage,
    ) -> Result<(), DeclineReason> {
        let (place, check) = match (site.phase, stage) {
            (EffectPhase::Init, EvalStage::Init) => (self.out.generated, false),
            // the CONSTRAINT's effect on the state already counted at `at`
            (EffectPhase::InitCheck, EvalStage::Constraint { at }) => (u64::from(at), true),
            (EffectPhase::Init, EvalStage::Constraint { .. })
            | (EffectPhase::InitCheck, EvalStage::Init)
            | (EffectPhase::Successor | EffectPhase::State, _) => {
                return Err(unsupported("an effect of another phase in Init"));
            }
        };
        let at = InitEffect::at(place, check)
            .ok_or_else(|| DeclineReason::LayoutLimit {
                var: None,
                why: format!(
                    "an effect after {place} initial states, past the places the runtime numbers",
                ),
            })?
            .number();
        let e = match effect {
            Effect::WriteRegister { key, value } => {
                self.out.writes_registers = true;
                Start::Set(key.clone(), self.val(p, value)?)
            }
            Effect::Print { label, value } => {
                Start::Print(vec![self.text(p, label)?, self.text(p, value)?])
            }
            Effect::PrintT { value } => Start::Print(vec![self.text(p, value)?]),
        };
        self.out.start.push((at, e));
        Ok(())
    }

    /// Walks the action `a` from path `p`
    fn action(&mut self, a: &Action, mut p: Temps) -> Result<Go, DeclineReason> {
        match a {
            Action::Disabled => Ok(Go::On),
            Action::Raise(site) => self.raise(*site, EvalStage::Init),
            Action::Do(stmts, rest) => match self.stmts(stmts, &mut p, EvalStage::Init)? {
                Go::On => self.action(rest, p),
                Go::Stopped => Ok(Go::Stopped),
            },
            Action::Choose(xs) => {
                for x in xs {
                    if self.action(x, p.clone())? == Go::Stopped {
                        return Ok(Go::Stopped);
                    }
                }
                Ok(Go::On)
            }
            Action::If { cond, then, els } => {
                let arm = if self.truth(&p, cond)? { then } else { els };
                self.action(arm, p)
            }
            Action::ForEach { .. } => Err(unsupported(
                "an Init loop over a set known only at run time",
            )),
            Action::Generate(Generated::Incomplete { site, .. }) => {
                self.raise(*site, EvalStage::Init)
            }
            Action::Generate(Generated::Complete { state, judge }) => {
                let vals = state
                    .iter()
                    .map(|v| self.val(&p, v))
                    .collect::<Result<Vec<_>, _>>()?;
                // TLC counts each generated initial candidate before checking CONSTRAINT
                let at = self.place()?;
                self.out.generated = self.out.generated.saturating_add(1);
                self.judge(judge, &vals, at, p)
            }
        }
    }

    /// The constraints on the initial state `vals`, already counted at ordinal `at`
    fn judge(
        &mut self,
        j: &Judge,
        vals: &[CanonValue],
        at: u32,
        mut p: Temps,
    ) -> Result<Go, DeclineReason> {
        match j {
            Judge::Keep => self.emit(vals, at).map(|()| Go::On),
            Judge::Prune => self.prune(vals, at).map(|()| Go::On),
            Judge::Raise(site) => self.raise(*site, EvalStage::Constraint { at }),
            Judge::Do(stmts, rest) => {
                match self.stmts(stmts, &mut p, EvalStage::Constraint { at })? {
                    Go::On => self.judge(rest, vals, at, p),
                    Go::Stopped => Ok(Go::Stopped),
                }
            }
            Judge::If { cond, then, els } => {
                let arm = if self.truth(&p, cond)? { then } else { els };
                self.judge(arm, vals, at, p)
            }
        }
    }

    /// The state `vals` packed, or why the layout does not hold it
    fn pack(&self, vals: &[CanonValue]) -> Result<Result<Vec<u64>, String>, DeclineReason> {
        if vals.len() != self.fields.len() {
            return Err(unsupported(
                "an initial state of another number of variables than the layout's",
            ));
        }
        let mut words = vec![0u64; self.out.state_words];
        for (f, v) in self.fields.iter().zip(vals) {
            if let Err(why) = f.pack(v, self.u, &mut words) {
                return Ok(Err(why));
            }
        }
        Ok(Ok(words))
    }

    /// How many states Init generated so far, as a place in its order
    fn place(&self) -> Result<u32, DeclineReason> {
        u32::try_from(self.out.generated)
            .map_err(|_| unsupported("more initial states than a place holds"))
    }

    fn emit(&mut self, vals: &[CanonValue], at: u32) -> Result<(), DeclineReason> {
        let words = self.pack(vals)?.map_err(|why| DeclineReason::LayoutLimit {
            var: None,
            why: format!("an initial state does not fit the layout: {why}"),
        })?;
        self.out.words.extend(words);
        self.out.at.push(at);
        Ok(())
    }

    /// A state the CONSTRAINT prunes: generated, never kept
    fn prune(&mut self, vals: &[CanonValue], at: u32) -> Result<(), DeclineReason> {
        let words = self.pack(vals)?.ok();
        self.out.pruned.push(PrunedInit {
            at,
            words,
            vals: vals.to_vec(),
        });
        Ok(())
    }
}

/// Enumerates the states the static Init region `init` generates in TLC's order, packing each
/// with `fields`, until Init ends or stops with an error at one of `sites`
pub(crate) fn states(
    init: &Action,
    fields: &[Field],
    u: &Universes,
    sites: &[FaultSite],
    state_words: usize,
) -> Result<InitStates, DeclineReason> {
    let mut w = Walk {
        fields,
        u,
        sites,
        out: InitStates {
            words: Vec::new(),
            generated: 0,
            writes_registers: false,
            start: Vec::new(),
            at: Vec::new(),
            pruned: Vec::new(),
            end: InitEnd::Complete,
            state_words,
        },
    };
    w.action(init, Temps::new())?;
    Ok(w.out)
}
