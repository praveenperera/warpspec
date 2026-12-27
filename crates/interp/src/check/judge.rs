//! The cfg's checks of one state or step: constraints, invariants and PROPERTY parts

use warpspec_sema::hir::Expr;

use crate::constraints::Asked;
use crate::early::{self, Decided, Known};
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, St};
use crate::live::ResolvedProps;
use crate::value::Value;

use crate::check::search::Search;
use crate::check::verdict::{CheckError, Pruner, Raised};
use crate::check::witness::Evidence;

/// How a state fails an invariant
#[derive(Clone, Debug)]
pub(crate) enum Breach {
    /// The invariant is FALSE there
    False,
    /// Evaluating it raised an error TLC raises too
    Error { message: CheckError, raised: Raised },
}

impl Breach {
    pub(crate) fn raised(f: Fault) -> R<Self> {
        let Some(raised) = Raised::of(&f) else {
            return Err(f);
        };
        Ok(Self::Error {
            message: CheckError::raised(f)?,
            raised,
        })
    }
}

pub(crate) fn first_invariant<'p>(
    m: &Machine<'p>,
    props: &ResolvedProps<'p>,
    t: St<'_>,
) -> R<Option<(usize, Breach)>> {
    scan_invariants(m, props, t, |_| Ok(false))
}

pub(super) fn scan_invariants<'p>(
    m: &Machine<'p>,
    props: &ResolvedProps<'p>,
    t: St<'_>,
    mut pass_over: impl FnMut(&str) -> R<bool>,
) -> R<Option<(usize, Breach)>> {
    let cx = Ctx::succ(None, t);
    for (k, inv) in props.invariants.iter().enumerate() {
        let breach = match m.eval(inv.expr, &inv.env, &cx) {
            Ok(Value::Bool(true)) => continue,
            Ok(Value::Bool(false)) if pass_over(&inv.name)? => continue,
            Ok(Value::Bool(false)) => Breach::False,
            Ok(_) => Breach::Error {
                message: CheckError::predicate(m.prog, inv.expr, &inv.name),
                raised: Raised::NotBoolean,
            },
            Err(f) => Breach::raised(f)?,
        };
        return Ok(Some((k, breach)));
    }
    Ok(None)
}

/// What a search checks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Checks {
    /// What the cfg asks: the invariants, deadlock and every PROPERTY, the temporal ones over
    /// the graph `live` records
    All,
    /// Only the temporal PROPERTIES, over every state of a spec whose SYMMETRY a search by
    /// orbits has checked the rest under. TLC never meets the states of an orbit that do not
    /// stand for it, so whatever fails on one is not TLC's to report, and the search declines
    Temporal,
}

/// How a successor fares with the CONSTRAINTs and ACTION_CONSTRAINTs
pub(crate) enum InModel {
    Kept,
    Pruned,
    /// One is not a Boolean, with TLC's words for it
    NotBoolean(Pruner, CheckError),
}

/// The active predicate whose evaluation stopped admission
pub(super) enum ConstraintError {
    Raised(usize, Fault),
    NotBoolean(usize, CheckError),
}

impl Checks {
    fn asked(self) -> Asked {
        match self {
            Self::Temporal => Asked::Cfg,
            Self::All => Asked::All,
        }
    }
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// The first invariant `t`, a state at TLC level `level`, fails, as a code, with why when
    /// it fails to evaluate
    pub(super) fn invariants(&self, t: St<'_>, level: u64) -> R<Option<(usize, Breach)>> {
        self.m.search.level.set(level);
        first_invariant(self.m, self.props, t)
    }

    pub(super) fn init_properties(&self, t: St<'_>) -> R<Option<(usize, Breach)>> {
        self.m.init_properties(self.props, t)
    }

    pub(super) fn action_properties(
        &self,
        s: &[Value],
        t: St<'_>,
        level: u64,
    ) -> R<Option<(usize, Breach)>> {
        self.m.action_properties(self.props, s, t, level)
    }

    /// Whether `t`, a state at TLC level `level`, passes the CONSTRAINTs and, from `s`, the
    /// ACTION_CONSTRAINTs; `known` is what the enumeration asked of its CONSTRAINT already
    pub(super) fn in_model(
        &self,
        s: Option<&[Value]>,
        t: St<'_>,
        level: u64,
        known: &Known,
    ) -> R<InModel> {
        self.m
            .judge(s, t, level, known, self.checks)
            .map_err(|(_, f)| f)
    }
}

impl<'p> Machine<'p> {
    /// The first state predicate of a PROPERTY that initial state `t` fails, as a code, with
    /// why when it fails to evaluate. TLC checks them right after the invariants, in the same
    /// step of `DoInitFunctor.addElement`, so an error evaluating one stops Init as an
    /// invariant's does and closes with the totals of the same second pass over Init
    pub(crate) fn init_properties(
        &self,
        props: &ResolvedProps<'p>,
        t: St<'_>,
    ) -> R<Option<(usize, Breach)>> {
        self.search.level.set(1);
        let cx = Ctx::succ(None, t);
        for (k, p) in props.init_props.iter().enumerate() {
            let breach = match self.eval(p.expr, &p.env, &cx) {
                Ok(Value::Bool(true)) => continue,
                Ok(Value::Bool(false)) => Breach::False,
                Ok(v) => Breach::Error {
                    // SANY prints a bare literal as it is written
                    message: match p.expr.is_bare_literal() {
                        true => CheckError::non_boolean(&v.to_string()),
                        false => CheckError::predicate(self.prog, p.expr, &p.property),
                    },
                    raised: Raised::NotBoolean,
                },
                Err(f) => Breach::raised(f)?,
            };
            return Ok(Some((k, breach)));
        }
        Ok(None)
    }

    /// The first `[][A]_v` of a PROPERTY that fails on the step from `s` to `t`, at TLC level
    /// `level`, `s`'s, with why when it fails to evaluate
    pub(crate) fn action_properties(
        &self,
        props: &ResolvedProps<'p>,
        s: &[Value],
        t: St<'_>,
        level: u64,
    ) -> R<Option<(usize, Breach)>> {
        let (parts, cx) = (&props.action_props, Ctx::succ(Some(s), t));
        self.search.level.set(level);
        for (k, prop) in parts.iter().enumerate() {
            let breach = match self.eval(prop.expr, &prop.env, &cx) {
                Ok(Value::Bool(true)) => continue,
                Ok(Value::Bool(false)) => Breach::False,
                Ok(_) => {
                    return Err(Fault::unsupported(format!(
                        "an action property {} that is not a Boolean, which TLC words its own way",
                        prop.name
                    )));
                }
                Err(f) => Breach::raised(f)?,
            };
            return Ok(Some((k, breach)));
        }
        Ok(None)
    }

    /// Evaluate the remaining constraints and identify the check that raised an error
    pub(crate) fn judge(
        &self,
        s: Option<&[Value]>,
        t: St<'_>,
        level: u64,
        known: &Known,
        checks: Checks,
    ) -> Result<InModel, (Pruner, Fault)> {
        let holds =
            |c: &'p Expr, cx: &Ctx, by: Pruner| -> Result<Option<InModel>, (Pruner, Fault)> {
                Ok(match self.eval(c, &None, cx).map_err(|f| (by, f))? {
                    Value::Bool(true) => None,
                    Value::Bool(false) => Some(InModel::Pruned),
                    _ => Some(InModel::NotBoolean(
                        by,
                        CheckError::predicate(self.prog, c, "ACTION_CONSTRAINT"),
                    )),
                })
            };
        let asked = checks.asked();
        match self.state_constraints_hold(t, level, known, checks) {
            Ok(true) => {}
            Ok(false) => return Ok(InModel::Pruned),
            Err(ConstraintError::Raised(_, f)) => return Err((Pruner::Constraint, f)),
            Err(ConstraintError::NotBoolean(_, why)) => {
                return Ok(InModel::NotBoolean(Pruner::Constraint, why));
            }
        }
        if let Some(s) = s {
            // TLC evaluates a step's ACTION_CONSTRAINT at the level of the state it leaves,
            // as it evaluates Next, and with `Trace` ending at the source state `s`
            let popped = if self.prog.uses_trace {
                self.search
                    .trace_prefix
                    .borrow_mut()
                    .as_mut()
                    .and_then(Vec::pop)
            } else {
                None
            };
            self.search.level.set(level.saturating_sub(1));
            let cx = Ctx::succ(Some(s), t);
            let mut out = None;
            for c in self.action_constraints(asked) {
                match holds(c, &cx, Pruner::ActionConstraint) {
                    Ok(Some(res)) => {
                        out = Some(Ok(res));
                        break;
                    }
                    Ok(None) => {}
                    Err(e) => {
                        out = Some(Err(e));
                        break;
                    }
                }
            }
            if let Some(rec) = popped
                && let Some(p) = self.search.trace_prefix.borrow_mut().as_mut()
            {
                p.push(rec);
            }
            if let Some(res) = out {
                return res;
            }
        }
        Ok(InModel::Kept)
    }

    /// Keep the predicate number through a split constraint so a replay can verify it
    pub(super) fn state_constraints_hold(
        &self,
        t: St<'_>,
        level: u64,
        known: &Known,
        checks: Checks,
    ) -> Result<bool, ConstraintError> {
        // the conjuncts the enumeration asked hold, and the one after them gives its verdict
        // as TLC's would, which the enumeration kept for this successor
        match &known.decided {
            Some(Decided::False) => return Ok(false),
            Some(Decided::NotBoolean(_)) => {
                let decided = &self.constraints().conjuncts(Asked::All)[known.held];
                let expr = decided.at.expr(self.prog);
                return Err(ConstraintError::NotBoolean(
                    decided.predicate,
                    CheckError::predicate(self.prog, expr, "CONSTRAINT"),
                ));
            }
            Some(Decided::Failed(f)) => {
                let decided = &self.constraints().conjuncts(Asked::All)[known.held];
                return Err(ConstraintError::Raised(decided.predicate, f.clone()));
            }
            None => {}
        }
        // the unreduced symmetry liveness pass checks only real pruners, never `_Possible!_Track`
        let conjuncts = self.constraints().conjuncts(checks.asked());
        self.search.level.set(level);
        let cx = Ctx::succ(None, t);
        for c in &conjuncts[known.held.min(conjuncts.len())..] {
            match early::holds(self, c.at, &cx)
                .map_err(|f| ConstraintError::Raised(c.predicate, f))?
            {
                Ok(true) => {}
                Ok(false) => return Ok(false),
                Err(_) => {
                    return Err(ConstraintError::NotBoolean(
                        c.predicate,
                        CheckError::predicate(self.prog, c.at.expr(self.prog), "CONSTRAINT"),
                    ));
                }
            }
        }
        Ok(true)
    }
}
