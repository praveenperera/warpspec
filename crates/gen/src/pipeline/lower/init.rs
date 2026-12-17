//! Init's states, enumerated at compile time: the specializer leaves Init with every value
//! known, so its `Fork` tree is walked here in TLC's order and each state it emits packed
//!
//! Duplicates stay, as TLC generates them and the search keeps the first. Init's prints and
//! register writes are kept, each numbered by how many states Init generated before it, for
//! the run to do again. A state the CONSTRAINT prunes is generated and dropped, kept with its
//! place for the invariants TLC still checks on it; an Init that stops with an error is
//! declined rather than modelled

use std::collections::HashMap;

use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{CanonValue, Node, Reader, to_tlc_string};

use super::rep::Universes;
use super::state::Field;
use crate::pipeline::types::{CoreEffect, CoreExpr, CoreStmt, CoreVal, DeclineReason, TempId};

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

/// The branch state of one path through Init
#[derive(Clone, Default)]
struct Path {
    temps: HashMap<TempId, CanonValue>,
    vars: Vec<Option<CanonValue>>,
}

impl Walk<'_> {
    fn val(&self, p: &Path, v: &CoreVal) -> Result<CanonValue, DeclineReason> {
        match v {
            CoreVal::Static(c) => Ok(c.clone()),
            CoreVal::Dynamic(t, _) => p
                .temps
                .get(t)
                .cloned()
                .ok_or_else(|| unsupported("an Init value known only at run time")),
        }
    }

    /// `v` as TLC prints it on one line
    fn text(&self, p: &Path, v: &CoreVal) -> Result<String, DeclineReason> {
        Ok(to_tlc_string(&Reader, &self.val(p, v)?))
    }

    fn truth(&self, p: &Path, v: &CoreVal) -> Result<bool, DeclineReason> {
        match self.val(p, v)?.node() {
            Node::Bool(b) => Ok(b),
            _ => Err(unsupported("an Init condition that is no Boolean")),
        }
    }

    /// Walks `stmts` from `p`; false once the path stopped (a pruned or emitted state)
    fn stmts(&mut self, stmts: &[CoreStmt], mut p: Path) -> Result<(), DeclineReason> {
        for (i, s) in stmts.iter().enumerate() {
            match s {
                CoreStmt::Let { dst, expr, .. } => {
                    let CoreExpr::Val(v) = expr else {
                        return Err(unsupported("an Init value known only at run time"));
                    };
                    let v = self.val(&p, v)?;
                    p.temps.insert(*dst, v);
                }
                CoreStmt::Check { cond, .. } => {
                    if !self.truth(&p, cond)? {
                        return Err(unsupported("an Init that stops with an error"));
                    }
                }
                CoreStmt::Effect(CoreEffect::WriteRegister { key, value }) => {
                    self.out.writes_registers = true;
                    let v = self.val(&p, value)?;
                    let at = self.out.generated;
                    self.out.start.push((at, Start::Set(key.clone(), v)));
                }
                CoreStmt::Effect(CoreEffect::Print { value, label }) => {
                    let parts = vec![self.text(&p, label)?, self.text(&p, value)?];
                    let at = self.out.generated;
                    self.out.start.push((at, Start::Print(parts)));
                }
                CoreStmt::Effect(CoreEffect::PrintT { value }) => {
                    let parts = vec![self.text(&p, value)?];
                    let at = self.out.generated;
                    self.out.start.push((at, Start::Print(parts)));
                }
                CoreStmt::Effect(
                    CoreEffect::ReadRegister { .. } | CoreEffect::RandomElement { .. },
                ) => {
                    return Err(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: "an Init that reads a register or draws at random as it runs".into(),
                    });
                }
                CoreStmt::If {
                    cond,
                    then_branch,
                    else_branch,
                } => {
                    let arm = if self.truth(&p, cond)? {
                        then_branch
                    } else {
                        else_branch
                    };
                    // the arm continues the path to its end, as every branch of the walk does
                    let mut rest = arm.clone();
                    rest.extend_from_slice(&stmts[i + 1..]);
                    return self.stmts(&rest, p);
                }
                CoreStmt::Fork { branches } => {
                    for br in branches {
                        let mut rest = br.clone();
                        rest.extend_from_slice(&stmts[i + 1..]);
                        self.stmts(&rest, p.clone())?;
                    }
                    return Ok(());
                }
                CoreStmt::AssignVar { var, value } => {
                    let v = self.val(&p, value)?;
                    p.vars[var.index()] = Some(v);
                }
                CoreStmt::Prune { cond } => {
                    if !self.truth(&p, cond)? {
                        return self.prune(&p);
                    }
                }
                CoreStmt::Emit { copies: None } => {
                    self.emit(&p)?;
                    return Ok(());
                }
                CoreStmt::Emit { copies: Some(_) }
                | CoreStmt::Loop { .. }
                | CoreStmt::Thunk { .. }
                | CoreStmt::Force { .. } => {
                    return Err(unsupported("an Init loop, thunk or repeated state"));
                }
            }
        }
        Ok(())
    }

    /// The state of path `p` packed, or why the layout does not hold it
    fn pack(&self, p: &Path) -> Result<Result<Vec<u64>, String>, DeclineReason> {
        let mut words = vec![0u64; self.state_words];
        for (i, (f, v)) in self.fields.iter().zip(&p.vars).enumerate() {
            let v = v.as_ref().ok_or_else(|| {
                unsupported(format!("an initial state leaving variable {i} unset"))
            })?;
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

    fn emit(&mut self, p: &Path) -> Result<(), DeclineReason> {
        let words = self.pack(p)?.map_err(|why| DeclineReason::LayoutLimit {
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
    fn prune(&mut self, p: &Path) -> Result<(), DeclineReason> {
        let words = self.pack(p)?.ok();
        let at = self.place()?;
        let vals = p
            .vars
            .iter()
            .cloned()
            .collect::<Option<Vec<_>>>()
            .ok_or_else(|| unsupported("a pruned initial state leaving a variable unset"))?;
        self.out.pruned.push(PrunedInit { at, words, vals });
        self.out.generated = self.out.generated.saturating_add(1);
        Ok(())
    }
}

/// Enumerates the states the static Init `stmts` emit, packing each with `fields`
pub fn states(
    stmts: &[CoreStmt],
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
    let p = Path {
        temps: HashMap::new(),
        vars: vec![None; fields.len()],
    };
    w.stmts(stmts, p)?;
    Ok(w.out)
}
