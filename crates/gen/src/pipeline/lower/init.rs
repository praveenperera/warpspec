//! Init's states, enumerated at compile time: the specializer leaves Init with every value
//! known, so its action region is walked here in TLC's order and each state it generates packed
//!
//! Duplicates stay, as TLC generates them and the search keeps the first. Init's prints and
//! register writes are kept, each numbered by how many states Init generated before it, for
//! the run to do again; one the CONSTRAINT makes on a state is numbered as `InitEffect::Check` at that
//! state's place. A state the CONSTRAINT prunes is generated and dropped, kept with its place
//! for the invariants TLC still checks on it; an Init that stops with an error, or computes a
//! value only a run would know, is declined rather than modelled

#![deny(clippy::wildcard_enum_match_arm)]

use std::collections::HashMap;

use warpspec_abi::InitEffect;
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{CanonValue, Node, Reader, to_tlc_string};

use super::rep::Universes;
use super::state::Field;
use crate::pipeline::core_ir::{
    Action, CoreExpr, CoreVal, Def, Effect, EffectPhase, EffectSite, Generated, Judge, Stmt, TempId,
};
use crate::pipeline::types::DeclineReason;

/// Init's states, packed, with how many TLC generates
pub struct InitStates {
    pub words: Vec<u64>,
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

struct Walk<'a> {
    fields: &'a [Field],
    u: &'a Universes,
    state_words: usize,
    out: InitStates,
}

fn unsupported(why: impl Into<String>) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why: why.into() }
}

fn stops() -> DeclineReason {
    unsupported("an Init that stops with an error")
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

    /// Does `stmts` on path `p`
    fn stmts(&mut self, stmts: &[Stmt], p: &mut Temps) -> Result<(), DeclineReason> {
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
                Stmt::Check { cond, .. } => {
                    if !self.truth(p, cond)? {
                        return Err(stops());
                    }
                }
                Stmt::Effect { effect, site } => self.effect(effect, site, p)?,
            }
        }
        Ok(())
    }

    /// Keeps one of Init's effects at its place in Init's order
    fn effect(
        &mut self,
        effect: &Effect,
        site: &EffectSite,
        p: &Temps,
    ) -> Result<(), DeclineReason> {
        let check = match site.phase {
            EffectPhase::Init => false,
            // the CONSTRAINT's effect on the state about to be counted
            EffectPhase::InitCheck => true,
            EffectPhase::Successor | EffectPhase::State => {
                return Err(unsupported("an effect of another phase in Init"));
            }
        };
        let at = InitEffect::at(self.out.generated, check)
            .ok_or_else(|| DeclineReason::LayoutLimit {
                var: None,
                why: format!(
                    "an effect after {} initial states, past the places the runtime numbers",
                    self.out.generated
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
    fn action(&mut self, a: &Action, mut p: Temps) -> Result<(), DeclineReason> {
        match a {
            Action::Disabled => Ok(()),
            Action::Raise(_) => Err(stops()),
            Action::Do(stmts, rest) => {
                self.stmts(stmts, &mut p)?;
                self.action(rest, p)
            }
            Action::Choose(xs) => xs.iter().try_for_each(|x| self.action(x, p.clone())),
            Action::If { cond, then, els } => {
                let arm = if self.truth(&p, cond)? { then } else { els };
                self.action(arm, p)
            }
            Action::ForEach { .. } => Err(unsupported(
                "an Init loop over a set known only at run time",
            )),
            Action::Generate(Generated::Incomplete { .. }) => Err(stops()),
            Action::Generate(Generated::Complete { state, judge }) => {
                let vals = state
                    .iter()
                    .map(|v| self.val(&p, v))
                    .collect::<Result<Vec<_>, _>>()?;
                self.judge(judge, &vals, p)
            }
        }
    }

    /// The constraints on the initial state `vals`
    fn judge(&mut self, j: &Judge, vals: &[CanonValue], mut p: Temps) -> Result<(), DeclineReason> {
        match j {
            Judge::Keep => self.emit(vals),
            Judge::Prune => self.prune(vals),
            Judge::Raise(_) => Err(stops()),
            Judge::Do(stmts, rest) => {
                self.stmts(stmts, &mut p)?;
                self.judge(rest, vals, p)
            }
            Judge::If { cond, then, els } => {
                let arm = if self.truth(&p, cond)? { then } else { els };
                self.judge(arm, vals, p)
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
        let mut words = vec![0u64; self.state_words];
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

    fn emit(&mut self, vals: &[CanonValue]) -> Result<(), DeclineReason> {
        let words = self.pack(vals)?.map_err(|why| DeclineReason::LayoutLimit {
            var: None,
            why: format!("an initial state does not fit the layout: {why}"),
        })?;
        let at = self.place()?;
        self.out.words.extend(words);
        self.out.at.push(at);
        self.out.generated = self.out.generated.saturating_add(1);
        Ok(())
    }

    /// A state the CONSTRAINT prunes: generated, never kept
    fn prune(&mut self, vals: &[CanonValue]) -> Result<(), DeclineReason> {
        let words = self.pack(vals)?.ok();
        let at = self.place()?;
        self.out.pruned.push(PrunedInit {
            at,
            words,
            vals: vals.to_vec(),
        });
        self.out.generated = self.out.generated.saturating_add(1);
        Ok(())
    }
}

/// Enumerates the states the static Init region `init` generates, packing each with `fields`
pub fn states(
    init: &Action,
    fields: &[Field],
    u: &Universes,
    state_words: usize,
) -> Result<InitStates, DeclineReason> {
    let mut w = Walk {
        fields,
        u,
        state_words,
        out: InitStates {
            words: Vec::new(),
            generated: 0,
            writes_registers: false,
            start: Vec::new(),
            at: Vec::new(),
            pruned: Vec::new(),
        },
    };
    w.action(init, Temps::new())?;
    Ok(w.out)
}
