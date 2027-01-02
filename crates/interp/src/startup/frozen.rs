//! The checks and actions startup resolved, frozen once for every other reader of the run
//!
//! [`Freezer`] walks them in one deterministic order into data apart from the machine that
//! resolved them: expressions, LET definitions and LAMBDAs by id in the shared program, values
//! encoded against the strings startup ranked, and captured frames in one table, where a frame
//! two scopes share stays one. A compiler projects it ([`FrozenChecks::project`]) and a search
//! worker takes it over ([`super::transport`])

use std::cell::Cell;
use std::collections::HashMap;
use std::ops::Range;
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::hir::{Expr, ExprId, ExprKind, LetGroup, OpId};
use warpspec_sema::startup::{
    ActionArgs, ActionCheck, ActiveCheck, ActiveChecks, CAPTURED_ARGUMENTS, CapturedBinding,
    CapturedOperator, CapturedScope, CheckSource, Compound, DeferredBinding, Fairness,
    StartupAction, TemporalAtom, TemporalCheck, TemporalFormula, TemporalNode, TemporalPlan,
    TemporalReplay, TemporalSchedule, TemporalSolution, TemporalTest,
};
use warpspec_tableau::Tf;
use warpspec_tableau::frontend::{self, AtomKind};
use warpspec_tableau::tlc_schedule;
use warpspec_value::canon::{AdmissionError, CanonValue, Decline};

use super::checks::{ActiveList, Entry, ResolvedChecks};
use super::{Started, TransportRefusal};
use crate::action::{LabelArgs, split::Naming};
use crate::constraints::ActiveConstraints;
use crate::eval::{Binding, Closure, Env, Frame, LetFrom, Machine};
use crate::live::Plan;
use crate::load::{FrozenProgram, PropPart};
use crate::par::encode_value;
use crate::snapshot::CompileDecline;
use crate::value::{Value, visit_lazy_values};

/// A value's bytes in the plan's buffer, none for one that lives in one machine
pub(super) type Encoded = Option<Range<usize>>;

/// A frame's place in [`FrozenRun::frames`], where every frame follows those it reaches
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct FrameId(pub(super) usize);

/// The innermost frame of a captured scope, none at the top level
pub(super) type FrozenScope = Option<FrameId>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum FrozenOperator {
    Global(OpId),
    /// By the id of its body
    Lambda(ExprId, FrozenScope),
    /// By the id of its body, with the LET's frame
    Let(ExprId, FrameId),
    Undefined,
}

/// What a slot is bound to. A value it keeps once computed is left out, as another machine
/// computes its own
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum FrozenBinding<V> {
    Value(V),
    Thunk(ExprId, FrozenScope),
    Argument(ExprId, FrozenScope),
    Operator(FrozenOperator),
    /// A LET definition of this frame, by the id of its body
    Definition(ExprId, LetFrom),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FrozenFrame<V> {
    pub(super) slots: Vec<FrozenBinding<V>>,
    pub(super) next: FrozenScope,
}

/// An active check: its source, its expression by id in the frozen program, and its scope
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FrozenCheck {
    pub(super) source: CheckSource,
    pub(super) expr: ExprId,
    pub(super) scope: FrozenScope,
}

/// The arguments of an action's label
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum FrozenArgs<V> {
    None,
    Values(Vec<V>),
    Operator(String),
}

/// One action of Next's split
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FrozenAction<V> {
    pub(super) name: String,
    pub(super) naming: Naming,
    pub(super) args: FrozenArgs<V>,
    /// Which of TLC's actions it is, which its place here must be
    pub(super) split: u64,
    pub(super) expr: ExprId,
    pub(super) scope: FrozenScope,
}

/// What startup decided, with each value as `V`
#[derive(Clone, Debug, PartialEq)]
pub(super) struct FrozenRun<V> {
    pub(super) frames: Vec<FrozenFrame<V>>,
    pub(super) schedule: Vec<Entry>,
    pub(super) invariants: Vec<FrozenCheck>,
    pub(super) init: Vec<FrozenCheck>,
    pub(super) action: Vec<FrozenCheck>,
    pub(super) temporal: Vec<FrozenCheck>,
    pub(super) constraints: Arc<ActiveConstraints>,
    pub(super) actions: Vec<FrozenAction<V>>,
}

impl<V> FrozenRun<V> {
    /// Everything but the values, which two machines of one run must agree on
    pub(super) fn shape(&self) -> FrozenRun<()> {
        let binding = |b: &FrozenBinding<V>| match b {
            FrozenBinding::Value(_) => FrozenBinding::Value(()),
            FrozenBinding::Thunk(e, s) => FrozenBinding::Thunk(*e, *s),
            FrozenBinding::Argument(e, s) => FrozenBinding::Argument(*e, *s),
            FrozenBinding::Operator(c) => FrozenBinding::Operator(c.clone()),
            FrozenBinding::Definition(e, from) => FrozenBinding::Definition(*e, *from),
        };
        let frame = |f: &FrozenFrame<V>| FrozenFrame {
            slots: f.slots.iter().map(binding).collect(),
            next: f.next,
        };
        let action = |a: &FrozenAction<V>| FrozenAction {
            name: a.name.clone(),
            naming: a.naming,
            args: match &a.args {
                FrozenArgs::None => FrozenArgs::None,
                FrozenArgs::Values(xs) => FrozenArgs::Values(vec![(); xs.len()]),
                FrozenArgs::Operator(s) => FrozenArgs::Operator(s.clone()),
            },
            split: a.split,
            expr: a.expr,
            scope: a.scope,
        };
        FrozenRun {
            frames: self.frames.iter().map(frame).collect(),
            schedule: self.schedule.clone(),
            invariants: self.invariants.clone(),
            init: self.init.clone(),
            action: self.action.clone(),
            temporal: self.temporal.clone(),
            constraints: Arc::clone(&self.constraints),
            actions: self.actions.iter().map(action).collect(),
        }
    }
}

/// An atom in one of the two arrays its schedule numbers
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FrozenAtom {
    pub(super) test: TemporalTest<ExprId>,
    pub(super) scope: FrozenScope,
    pub(super) label: String,
}

/// The state and step atoms of one numbering
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct FrozenAtoms {
    pub(super) state: Vec<FrozenAtom>,
    pub(super) step: Vec<FrozenAtom>,
}

/// Atom numbers in the schedule refer to `atoms`, not to the replay's
struct FrozenTemporal {
    atoms: FrozenAtoms,
    schedule: TemporalSchedule,
    replay: Option<FrozenReplay>,
}

struct FrozenReplay {
    atoms: FrozenAtoms,
    formulas: Vec<TemporalFormula>,
}

/// Encodes what startup resolved against the strings it ranked, each frame once
pub(super) struct Freezer<'m, 'p> {
    m: &'m Machine<'p>,
    base_ranked: usize,
    buf: Vec<u8>,
    fresh: bool,
    frames: Vec<FrozenFrame<Encoded>>,
    seen: HashMap<*const Frame<'static>, FrameId>,
    /// The first reason no other machine can hold what was frozen so far
    local: Option<TransportRefusal>,
}

/// What a [`Freezer`] encoded for the scopes of a plan
pub(super) struct Encoding {
    pub(super) buf: Vec<u8>,
    pub(super) local: Option<TransportRefusal>,
}

impl<'m, 'p> Freezer<'m, 'p> {
    pub(super) fn new(m: &'m Machine<'p>, base_ranked: usize) -> Self {
        Self {
            m,
            base_ranked,
            buf: Vec::new(),
            fresh: false,
            frames: Vec::new(),
            seen: HashMap::new(),
            local: None,
        }
    }

    fn stays(&mut self, why: TransportRefusal) {
        self.local.get_or_insert(why);
    }

    fn value(&mut self, v: &Value) -> Encoded {
        if v.has_opaque_lazy() {
            self.stays(TransportRefusal::ClosureHandle);
            return None;
        }
        if self.m.has_shared_cups() {
            let mut shared = false;
            visit_lazy_values(v, &mut |l| {
                shared |= self.m.shared_cup_direct(l).is_some();
            });
            if shared {
                self.stays(TransportRefusal::SharedUnion);
            }
        }
        let s = self.buf.len();
        encode_value(&mut self.buf, v, self.base_ranked, &mut self.fresh);
        if self.fresh {
            self.stays(TransportRefusal::UnrankedString);
        }
        Some(s..self.buf.len())
    }

    fn operator(&mut self, c: &Closure<'_>) -> FrozenOperator {
        match c {
            Closure::Global(id) => FrozenOperator::Global(*id),
            Closure::Lambda(l, env) => FrozenOperator::Lambda(l.body.id(), self.scope(env)),
            Closure::Let(d, frame) => FrozenOperator::Let(d.body.id(), self.frame(frame)),
            Closure::Undefined => FrozenOperator::Undefined,
        }
    }

    fn binding(&mut self, b: &Binding<'_>) -> FrozenBinding<Encoded> {
        match b {
            Binding::Val(v) => FrozenBinding::Value(self.value(v)),
            Binding::Thunk(e, env) => FrozenBinding::Thunk(e.id(), self.scope(env)),
            Binding::Arg(e, env, _) => FrozenBinding::Argument(e.id(), self.scope(env)),
            Binding::Op(c) => FrozenBinding::Operator(self.operator(c)),
            Binding::Let(d, from, _) => FrozenBinding::Definition(d.body.id(), *from),
        }
    }

    fn scope(&mut self, env: &Env<'_>) -> FrozenScope {
        env.as_ref().map(|frame| self.frame(frame))
    }

    /// The place of `innermost`, once every frame it reaches has one
    fn frame(&mut self, innermost: &Rc<Frame<'_>>) -> FrameId {
        let address = |frame: &Rc<Frame<'_>>| Rc::as_ptr(frame).cast::<Frame<'static>>();
        let mut unseen = Vec::new();
        let mut next = None;
        let mut at = Some(innermost);
        while let Some(frame) = at {
            if let Some(&id) = self.seen.get(&address(frame)) {
                next = Some(id);
                break;
            }
            unseen.push(frame);
            at = frame.next.as_ref();
        }
        for frame in unseen.into_iter().rev() {
            if frame.in_function_entry() {
                self.stays(TransportRefusal::FunctionEntry);
            }
            let slots = frame.slots.iter().map(|b| self.binding(b)).collect();
            self.frames.push(FrozenFrame { slots, next });
            let id = FrameId(self.frames.len() - 1);
            self.seen.insert(address(frame), id);
            next = Some(id);
        }
        next.expect("a scope has the frame it starts at")
    }

    fn checks<K>(&mut self, checks: &ActiveList<'_, K>) -> Vec<FrozenCheck> {
        let frozen = checks.iter().map(|p| FrozenCheck {
            source: CheckSource {
                property: p.property.clone(),
                name: p.name.clone(),
            },
            expr: p.expr.id(),
            scope: self.scope(&p.env),
        });
        frozen.collect()
    }

    pub(super) fn atoms(
        &mut self,
        state: &[frontend::Atom<&Expr, Env<'_>>],
        step: &[frontend::Atom<&Expr, Env<'_>>],
    ) -> FrozenAtoms {
        let mut frozen = |atoms: &[frontend::Atom<&Expr, Env<'_>>]| {
            let atoms = atoms.iter().map(|a| FrozenAtom {
                test: test(&a.kind),
                scope: self.scope(&a.env),
                label: a.label.clone(),
            });
            atoms.collect()
        };
        FrozenAtoms {
            state: frozen(state),
            step: frozen(step),
        }
    }

    /// Ends with the checks `props` holds and the actions the machine split Next into, none
    /// where startup left no split
    pub(super) fn finish(
        mut self,
        props: &ResolvedChecks<'_>,
    ) -> Option<(FrozenRun<Encoded>, Encoding)> {
        let invariants = self.checks(&props.invariants);
        let init = self.checks(&props.init_props);
        let action = self.checks(&props.action_props);
        let temporal = (props.temporal.iter())
            .map(|t| FrozenCheck {
                source: CheckSource {
                    property: t.property.clone(),
                    name: t.property.clone(),
                },
                expr: t.expr.id(),
                scope: self.scope(&t.env),
            })
            .collect();
        // only read the split that prepare completed, never ask for another split
        let planned = self.m.actions.get()?;
        let mut actions = Vec::with_capacity(planned.len());
        for p in planned {
            let (pred, env) = p.predicate();
            let label = p.act.label();
            let args = match &label.args {
                None => FrozenArgs::None,
                Some(LabelArgs::Values(xs)) => {
                    FrozenArgs::Values(xs.iter().map(|v| self.value(v)).collect())
                }
                Some(LabelArgs::WithOperator(s)) => FrozenArgs::Operator(s.to_string()),
            };
            actions.push(FrozenAction {
                name: label.name.to_string(),
                naming: p.naming(),
                args,
                split: label.split,
                expr: pred.id(),
                scope: self.scope(env),
            });
        }
        let run = FrozenRun {
            frames: self.frames,
            schedule: props.schedule().to_vec(),
            invariants,
            init,
            action,
            temporal,
            constraints: Arc::clone(self.m.constraints()),
            actions,
        };
        let encoding = Encoding {
            buf: self.buf,
            local: self.local,
        };
        Some((run, encoding))
    }
}

/// The checks startup made active and the actions it split Next into, frozen once with the
/// startup snapshot so a compiler reads exactly what the check itself resolved
pub(crate) struct FrozenChecks {
    buf: Vec<u8>,
    run: FrozenRun<Encoded>,
    plan: Option<FrozenTemporal>,
}

type Projection<'s> = (
    ActiveChecks<'s>,
    Vec<StartupAction<'s>>,
    Option<TemporalPlan<'s>>,
);

impl FrozenChecks {
    /// Freezes the checks `started` resolved and the actions `m` split Next into, encoding
    /// their values against the `base_ranked` strings the startup store ranks
    pub(crate) fn freeze(
        m: &Machine<'_>,
        started: &Started<'_>,
        base_ranked: usize,
    ) -> Result<Self, CompileDecline> {
        let mut f = Freezer::new(m, base_ranked);
        let plan = started.plan.as_ref().map(|p| f.temporal(p));
        let (run, Encoding { buf, .. }) =
            (f.finish(&started.props)).ok_or(CompileDecline::ActionSplit)?;
        // a compiled deadlock cannot stand in for TLC's missing-action error
        if run.actions.is_empty() && !m.prog.hir.vars.is_empty() {
            return Err(CompileDecline::ActionSplit);
        }
        Ok(FrozenChecks { buf, run, plan })
    }

    /// The checks and actions as a compiler reads them: each expression found in `exprs`, the
    /// frozen program's own, and each value admitted by `admit`
    pub(crate) fn project<'s>(
        &'s self,
        program: &'s FrozenProgram,
        exprs: &HashMap<ExprId, &'s Expr>,
        admit: &dyn Fn(&[u8]) -> Result<CanonValue, AdmissionError>,
    ) -> Result<Projection<'s>, CompileDecline> {
        let run = &self.run;
        let expr = |id: ExprId| {
            exprs
                .get(&id)
                .copied()
                .ok_or(CompileDecline::UnresolvedCheck)
        };
        let value = |r: &Encoded| match r {
            Some(r) => admit(&self.buf[r.clone()]),
            None => Err(opaque()),
        };
        fn project_scope(
            run: &FrozenRun<Encoded>,
            value: &dyn Fn(&Encoded) -> Result<CanonValue, AdmissionError>,
            innermost: FrozenScope,
            arguments: &Cell<usize>,
        ) -> CapturedScope {
            let chain = std::iter::successors(innermost.map(|id| &run.frames[id.0]), |f| {
                f.next.map(|id| &run.frames[id.0])
            });
            CapturedScope {
                frames: chain
                    .map(|f| {
                        f.slots
                            .iter()
                            .map(|b| match b {
                                FrozenBinding::Value(v) => CapturedBinding::Value(value(v)),
                                FrozenBinding::Thunk(id, env)
                                | FrozenBinding::Argument(id, env) => {
                                    if arguments.get() == 0 {
                                        return CapturedBinding::Deferred(
                                            DeferredBinding::Argument,
                                        );
                                    }
                                    arguments.set(arguments.get() - 1);
                                    let inner = project_scope(run, value, *env, arguments);
                                    CapturedBinding::Argument(*id, Box::new(inner))
                                }
                                FrozenBinding::Operator(op) => {
                                    let (op, env) = match op {
                                        FrozenOperator::Global(id) => {
                                            (CapturedOperator::Global(*id), None)
                                        }
                                        FrozenOperator::Lambda(body, env) => {
                                            (CapturedOperator::Lambda(*body), *env)
                                        }
                                        FrozenOperator::Let(body, frame) => {
                                            (CapturedOperator::Definition(*body), Some(*frame))
                                        }
                                        FrozenOperator::Undefined => {
                                            return CapturedBinding::Deferred(
                                                DeferredBinding::Operator,
                                            );
                                        }
                                    };
                                    if arguments.get() == 0 {
                                        return CapturedBinding::Deferred(
                                            DeferredBinding::Operator,
                                        );
                                    }
                                    arguments.set(arguments.get() - 1);
                                    let inner = project_scope(run, value, env, arguments);
                                    CapturedBinding::Operator(op, Box::new(inner))
                                }
                                FrozenBinding::Definition(body, _) => {
                                    CapturedBinding::Deferred(DeferredBinding::Definition(*body))
                                }
                            })
                            .collect()
                    })
                    .collect(),
            }
        }
        let scope = |innermost: FrozenScope| {
            project_scope(run, &value, innermost, &Cell::new(CAPTURED_ARGUMENTS))
        };
        let checks = |cs: &[FrozenCheck]| -> Result<Vec<ActiveCheck<'s>>, CompileDecline> {
            cs.iter()
                .map(|c| {
                    Ok(ActiveCheck {
                        source: c.source.clone(),
                        expr: expr(c.expr)?,
                        scope: scope(c.scope),
                    })
                })
                .collect()
        };
        let (constraints, action_constraints) =
            run.constraints.project(&program.written_constraints);
        let active = ActiveChecks {
            invariants: checks(&run.invariants)?,
            init: checks(&run.init)?,
            action: checks(&run.action)?,
            temporal: checks(&run.temporal)?,
            constraints,
            action_constraints,
        };
        let actions = run
            .actions
            .iter()
            .map(|a| {
                Ok(StartupAction {
                    name: a.name.clone(),
                    args: match &a.args {
                        FrozenArgs::None => ActionArgs::None,
                        FrozenArgs::Values(xs) => {
                            ActionArgs::Values(xs.iter().map(value).collect())
                        }
                        FrozenArgs::Operator(s) => ActionArgs::Operator(s.clone()),
                    },
                    split: a.split,
                    expr: expr(a.expr)?,
                    scope: scope(a.scope),
                })
            })
            .collect::<Result<_, CompileDecline>>()?;
        let plan = self
            .plan
            .as_ref()
            .map(|p| p.project(&expr, &scope))
            .transpose()?;
        Ok((active, actions, plan))
    }
}

/// Why a value that lives in one machine has no canonical form
fn opaque() -> AdmissionError {
    AdmissionError::Decline(Decline::Identity(
        "a lazy function or filter startup bound, which lives in one machine".into(),
    ))
}

/// Visits every expression of the operator bodies, the plan's checked roots and the property
/// parts. An active constraint is found by its place, so none is among them
pub(super) fn visit_program<'s>(program: &'s FrozenProgram, f: &mut dyn FnMut(&'s Expr)) {
    fn walk<'s>(e: &'s Expr, f: &mut dyn FnMut(&'s Expr)) {
        f(e);
        e.each_child(&mut |c| walk(c, f));
    }
    for (_, op) in program.hir.ops.iter() {
        walk(&op.body, f);
    }
    let parts = program.prop_parts.iter().map(PropPart::expr);
    for e in program.plan.checked_exprs().chain(parts) {
        walk(e, f);
    }
}

/// Index the program's expressions by ID and its nonempty LET groups by the ID of their first
/// definition body
pub(crate) fn program_nodes(
    program: &FrozenProgram,
) -> (HashMap<ExprId, &Expr>, HashMap<ExprId, &LetGroup>) {
    let mut exprs = HashMap::new();
    let mut lets = HashMap::new();
    visit_program(program, &mut |e| {
        exprs.insert(e.id(), e);
        if let ExprKind::Let(group, _) = &e.kind
            && let Some(first) = group.defs.first()
        {
            lets.insert(first.body.id(), &**group);
        }
    });
    (exprs, lets)
}

fn test(kind: &AtomKind<&Expr>) -> TemporalTest<ExprId> {
    match *kind {
        AtomKind::Pred(e) => TemporalTest::Pred(e.id()),
        AtomKind::Enabled { act, sub } => TemporalTest::Enabled {
            act: act.id(),
            sub: sub.id(),
        },
        AtomKind::Angle { act, sub, enabled } => TemporalTest::Angle {
            act: act.id(),
            sub: sub.id(),
            enabled,
        },
        AtomKind::Square { act, sub } => TemporalTest::Square {
            act: act.id(),
            sub: sub.id(),
        },
        AtomKind::Bare(act) => TemporalTest::Bare(act.id()),
        AtomKind::Implied { act, sub } => TemporalTest::Implied {
            act: act.id(),
            sub: sub.id(),
        },
    }
}

impl Freezer<'_, '_> {
    fn temporal(&mut self, p: &Plan<'_>) -> FrozenTemporal {
        let schedule = TemporalSchedule {
            used_step: p.used_step.clone(),
            fair: p
                .fair
                .iter()
                .map(|f| Fairness {
                    strong: f.strong,
                    enabled: f.enabled,
                    step: f.step,
                })
                .collect(),
            checks: p
                .checks
                .iter()
                .map(|c| TemporalCheck {
                    property: c.property.clone(),
                    formula: formula(&c.formula),
                    tableau_free: c.tableau_free,
                    tableau_atoms: c.tableau_atoms.clone(),
                    source_atoms: c.source_atoms.clone(),
                    step_atoms: c.step_atoms.clone(),
                    nodes: c
                        .tableau
                        .nodes
                        .iter()
                        .map(|n| TemporalNode {
                            init: n.init,
                            lits: n.lits.clone(),
                            succ: n.succ.clone(),
                        })
                        .collect(),
                    accept: c.tableau.accept.clone(),
                    safety_sink: c.tableau.safety_sink,
                })
                .collect(),
            tableau_props: p.tableau_props.clone(),
            tableau_atoms: p.tableau_atoms.clone(),
            source_atoms: p.source_atoms.clone(),
            solutions: p.schedule.solutions.iter().map(solution).collect(),
            first_compound: p.schedule.first_compound,
            compounds: p
                .schedule
                .compounds
                .iter()
                .map(|c| Compound {
                    and: c.and,
                    parts: c.parts,
                })
                .collect(),
        };
        FrozenTemporal {
            atoms: self.atoms(&p.state, &p.step),
            schedule,
            replay: p.replay.as_ref().map(|r| FrozenReplay {
                atoms: self.atoms(&r.atoms.state, &r.atoms.step),
                formulas: r.formulas.iter().map(formula).collect(),
            }),
        }
    }
}

/// Keep the ordered formula tree intact, including repeated leaves that can print
fn formula(f: &Tf) -> TemporalFormula {
    match f {
        Tf::Bool(b) => TemporalFormula::Bool(*b),
        Tf::State(i, pos) => TemporalFormula::State(*i, *pos),
        Tf::Step(i, pos) => TemporalFormula::Step(*i, *pos),
        Tf::And(xs) => TemporalFormula::And(xs.iter().map(formula).collect()),
        Tf::Or(xs) => TemporalFormula::Or(xs.iter().map(formula).collect()),
        Tf::Always(x) => TemporalFormula::Always(Box::new(formula(x))),
        Tf::Eventually(x) => TemporalFormula::Eventually(Box::new(formula(x))),
    }
}

fn solution(s: &tlc_schedule::Solution) -> TemporalSolution {
    use tlc_schedule::ActionCheck as Check;

    TemporalSolution {
        action: s.action.clone(),
        action_checks: s
            .action_checks
            .iter()
            .map(|&c| match c {
                Check::State(i) => ActionCheck::State(i),
                Check::Step(i) => ActionCheck::Step(i),
                Check::Wf { enabled, step } => ActionCheck::Wf { enabled, step },
            })
            .collect(),
        state: s.state.clone(),
        init_nodes: s.init_nodes,
        nodes: s.nodes.clone(),
    }
}

impl FrozenTemporal {
    fn project<'s>(
        &'s self,
        expr: &impl Fn(ExprId) -> Result<&'s Expr, CompileDecline>,
        scope: &impl Fn(FrozenScope) -> CapturedScope,
    ) -> Result<TemporalPlan<'s>, CompileDecline> {
        use TemporalTest::{Angle, Bare, Enabled, Implied, Pred, Square};

        let atoms = |xs: &'s [FrozenAtom]| -> Result<Vec<_>, CompileDecline> {
            xs.iter()
                .map(|a| {
                    let test = match a.test {
                        Pred(e) => Pred(expr(e)?),
                        Enabled { act, sub } => Enabled {
                            act: expr(act)?,
                            sub: expr(sub)?,
                        },
                        Angle { act, sub, enabled } => Angle {
                            act: expr(act)?,
                            sub: expr(sub)?,
                            enabled,
                        },
                        Square { act, sub } => Square {
                            act: expr(act)?,
                            sub: expr(sub)?,
                        },
                        Bare(act) => Bare(expr(act)?),
                        Implied { act, sub } => Implied {
                            act: expr(act)?,
                            sub: expr(sub)?,
                        },
                    };
                    Ok(TemporalAtom {
                        test,
                        scope: scope(a.scope),
                        label: &a.label,
                    })
                })
                .collect()
        };
        let replay = self
            .replay
            .as_ref()
            .map(|r| -> Result<_, CompileDecline> {
                Ok(TemporalReplay {
                    state: atoms(&r.atoms.state)?,
                    step: atoms(&r.atoms.step)?,
                    formulas: &r.formulas,
                })
            })
            .transpose()?;
        Ok(TemporalPlan {
            state: atoms(&self.atoms.state)?,
            step: atoms(&self.atoms.step)?,
            schedule: &self.schedule,
            replay,
        })
    }
}
