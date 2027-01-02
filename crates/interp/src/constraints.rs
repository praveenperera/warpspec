//! The constraints a check asks, decided once by startup
//!
//! TLC reads a CONSTRAINT or ACTION_CONSTRAINT from its root table after it computed the
//! constant definitions. A definition it replaced with TRUE there never reaches the search,
//! even where evaluating its body again would give another value or print. So the bodies as
//! written ([`WrittenConstraints`]) can only be read through the set startup kept
//! ([`ActiveConstraints`]), which the search, its workers and every compiler share

use std::sync::Arc;

use warpspec_sema::hir::{Expr, ExprKind, OpDef, OpId};
use warpspec_sema::startup::{ActiveConstraint, ConstraintUse};

use crate::check::StateCheck;
use crate::early::{self, Conjunct};
use crate::eval::Machine;

/// A constraint the loader lowered, apart from whether startup keeps it
struct Written {
    /// The cfg's name for it or for the `_POSSIBLE` predicate it tracks
    name: String,
    source: Source,
    expr: Expr,
}

/// Which field of the cfg a constraint comes from
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Source {
    Constraint,
    /// `_POSSIBLE`, whose predicate has this place there. None where `_Track` does not read
    /// what its module wrote
    Possible(Option<u32>),
}

impl Written {
    fn tracks(&self) -> bool {
        matches!(self.source, Source::Possible(_))
    }

    /// The operator that counts a `_POSSIBLE` predicate and the predicate, where this tracks one
    fn tracked(&self) -> Option<(OpId, &Expr)> {
        match (self.source, &self.expr.kind) {
            (Source::Possible(_), ExprKind::Call(track, args)) => Some((*track, args.first()?)),
            _ => None,
        }
    }

    fn asks(&self) -> ConstraintUse<'_> {
        match (self.source, &self.expr.kind) {
            (Source::Constraint, _) => ConstraintUse::Prunes,
            (Source::Possible(Some(place)), ExprKind::Call(_, args)) if !args.is_empty() => {
                ConstraintUse::Counts {
                    place,
                    predicate: &args[0],
                }
            }
            (Source::Possible(_), _) => ConstraintUse::Tracks,
        }
    }
}

/// The constraints of one kind the loader lowered, those the cfg names before those that
/// track `_POSSIBLE` predicates
#[derive(Default)]
pub(crate) struct WrittenField(Vec<Written>);

impl WrittenField {
    /// Adds the body of the cfg's `name`, giving its place for the startup step that reads it
    pub(crate) fn cfg(&mut self, name: &str, expr: Expr) -> usize {
        self.push(name, Source::Constraint, expr)
    }

    /// Adds the call that tracks the `_POSSIBLE` name `name`, active whenever startup completes.
    /// `place` is the name's in the cfg, where `_Track` reads what its module wrote
    pub(crate) fn tracking(&mut self, name: &str, place: Option<u32>, expr: Expr) {
        self.push(name, Source::Possible(place), expr);
    }

    /// Whether any predicate here tracks a `_POSSIBLE` name
    pub(crate) fn tracks(&self) -> bool {
        self.0.iter().any(Written::tracks)
    }

    fn push(&mut self, name: &str, source: Source, expr: Expr) -> usize {
        self.0.push(Written {
            name: name.to_owned(),
            source,
            expr,
        });
        self.0.len() - 1
    }

    /// Everything lowered, for what the loader decides before startup has run
    pub(crate) fn lowered(&self) -> impl Iterator<Item = &Expr> {
        self.0.iter().map(|w| &w.expr)
    }
}

/// The lowered constraints of both kinds. After loading, only [`ActiveConstraints`] reads them
#[derive(Default)]
pub(crate) struct WrittenConstraints {
    pub(crate) state: WrittenField,
    pub(crate) action: WrittenField,
}

impl WrittenConstraints {
    /// The state constraint a conjunct of the active set stands for
    pub(crate) fn conjunct(&self, at: usize) -> &Expr {
        &self.state.0[at].expr
    }

    /// What the state constraint at `at` checks
    pub(crate) fn checks(&self, at: usize) -> StateCheck {
        match self.state.0[at].source {
            Source::Constraint => StateCheck::Constraint,
            Source::Possible(_) => StateCheck::Possible,
        }
    }
}

/// Which of the active constraints to ask
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Asked {
    All,
    /// Those the cfg names, without the `_POSSIBLE` tracking, which prunes nothing
    Cfg,
}

/// The places startup kept in one [`WrittenField`], in the order TLC asks them
#[derive(Debug, Default, PartialEq)]
struct ActiveField {
    at: Vec<usize>,
    /// How many of them the cfg names, all before the tracking ones
    cfg: usize,
}

impl ActiveField {
    fn new(written: &WrittenField, mut at: Vec<usize>) -> Self {
        let cfg = at.len();
        at.extend((0..written.0.len()).filter(|&i| written.0[i].tracks()));
        Self { at, cfg }
    }

    fn asked<'w>(
        &self,
        written: &'w WrittenField,
        asked: Asked,
    ) -> impl Iterator<Item = &'w Written> {
        let end = match asked {
            Asked::All => self.at.len(),
            Asked::Cfg => self.cfg,
        };
        self.at[..end].iter().map(|&i| &written.0[i])
    }

    fn project<'s>(&self, written: &'s WrittenField) -> Vec<ActiveConstraint<'s>> {
        self.asked(written, Asked::All)
            .map(|w| ActiveConstraint {
                name: &w.name,
                expr: &w.expr,
                asks: w.asks(),
            })
            .collect()
    }
}

/// The constraints startup kept as definitions. It holds places in the frozen program rather
/// than expressions, so every thread of a run shares the one decision
#[derive(Debug, PartialEq)]
pub(crate) struct ActiveConstraints {
    state: ActiveField,
    action: ActiveField,
    /// The state constraints' conjuncts, in the order TLC asks them
    conjuncts: Vec<Conjunct>,
    /// How many leading conjuncts come from constraints the cfg names
    cfg_conjuncts: usize,
}

impl ActiveConstraints {
    /// The set of `written` that keeps the cfg's constraints at `state` and `action`, and
    /// every tracking predicate after them
    pub(crate) fn new(
        ops: &[OpDef],
        written: &WrittenConstraints,
        state: Vec<usize>,
        action: Vec<usize>,
    ) -> Self {
        let state = ActiveField::new(&written.state, state);
        let action = ActiveField::new(&written.action, action);
        let conjuncts =
            early::conjuncts(ops, state.at.iter().map(|&at| (at, written.conjunct(at))));
        // a tracking predicate is a call with arguments, which stays one unsplit conjunct
        let cfg_conjuncts = conjuncts.len() - (state.at.len() - state.cfg);
        Self {
            state,
            action,
            conjuncts,
            cfg_conjuncts,
        }
    }

    /// The state constraints' conjuncts, in the order TLC asks them
    pub(crate) fn conjuncts(&self, asked: Asked) -> &[Conjunct] {
        match asked {
            Asked::All => &self.conjuncts,
            Asked::Cfg => &self.conjuncts[..self.cfg_conjuncts],
        }
    }

    /// Whether a CONSTRAINT the cfg names can prune a state
    pub(crate) fn prunes_states(&self) -> bool {
        self.state.cfg != 0
    }

    /// Whether an ACTION_CONSTRAINT the cfg names can prune a step
    pub(crate) fn prunes_steps(&self) -> bool {
        self.action.cfg != 0
    }

    /// The state and action constraints a compiler asks, each with its cfg name
    pub(crate) fn project<'s>(
        &self,
        written: &'s WrittenConstraints,
    ) -> (Vec<ActiveConstraint<'s>>, Vec<ActiveConstraint<'s>>) {
        (
            self.state.project(&written.state),
            self.action.project(&written.action),
        )
    }
}

impl<'p> Machine<'p> {
    /// Installs the set startup decided, once, for this machine's search
    pub(crate) fn activate_constraints(&self, active: Arc<ActiveConstraints>) {
        let fresh = self.constraints.set(active).is_ok();
        assert!(fresh, "startup decides the active constraints once");
    }

    /// The set startup decided. Reading it before then is an internal error, never a reason
    /// to fall back on the constraints as written
    pub(crate) fn constraints(&self) -> &Arc<ActiveConstraints> {
        self.constraints
            .get()
            .expect("startup decides the active constraints before any search")
    }

    /// The state constraints to ask, in TLC's order
    pub(crate) fn state_constraints(&self) -> impl Iterator<Item = &'p Expr> {
        let written = &self.prog.written_constraints.state;
        let active = &self.constraints().state;
        active.asked(written, Asked::All).map(|w| &w.expr)
    }

    /// The action constraints to ask, in TLC's order
    pub(crate) fn action_constraints(&self, asked: Asked) -> impl Iterator<Item = &'p Expr> {
        let written = &self.prog.written_constraints.action;
        let active = &self.constraints().action;
        active.asked(written, asked).map(|w| &w.expr)
    }

    /// Each `_POSSIBLE` predicate the constraints track, after the operator that counts it
    pub(crate) fn tracked_predicates(&self) -> impl Iterator<Item = (OpId, &'p Expr)> {
        let written = &self.prog.written_constraints;
        let active = self.constraints();
        (active.state.asked(&written.state, Asked::All))
            .chain(active.action.asked(&written.action, Asked::All))
            .filter_map(Written::tracked)
    }

    /// What decides whether a successor is kept and which state it is: [`Self::successor_reads`]
    /// without what only counts `_POSSIBLE` predicates
    pub(crate) fn deciding_reads(&self) -> impl Iterator<Item = &'p Expr> {
        let written = &self.prog.written_constraints.state;
        let cfg = self.constraints().state.asked(written, Asked::Cfg);
        let plan = &self.prog.plan;
        (plan.next.iter())
            .chain(cfg.map(|w| &w.expr))
            .chain(self.action_constraints(Asked::Cfg))
            .chain(plan.identity_reads())
    }

    /// Next and the expressions that filter and identify each successor
    pub(crate) fn successor_reads(&self) -> impl Iterator<Item = &'p Expr> {
        let plan = &self.prog.plan;
        plan.next
            .iter()
            .chain(self.state_constraints())
            .chain(self.action_constraints(Asked::All))
            .chain(plan.identity_reads())
    }

    /// What trace recovery evaluates as it rebuilds a trace by fingerprint before TLC's
    /// finalizers read it: Init and Next for the states, the constraints that keep them, and
    /// the VIEW and SYMMETRY their fingerprints come from
    pub(crate) fn recovery_reads(&self) -> impl Iterator<Item = &'p Expr> {
        self.prog.plan.init.iter().chain(self.successor_reads())
    }

    /// Every expression the search evaluates on states: Init, Next, the invariants, both
    /// kinds of constraint, the VIEW, the SYMMETRY and the fairness conjuncts
    pub(crate) fn checked_exprs(&self) -> impl Iterator<Item = &'p Expr> {
        self.prog
            .plan
            .checked_exprs()
            .chain(self.state_constraints())
            .chain(self.action_constraints(Asked::All))
    }
}
