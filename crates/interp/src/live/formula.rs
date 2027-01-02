//! The liveness checks of a program: each temporal PROPERTY conjunct and the SPECIFICATION's
//! fairness, translated by the property front end every engine shares
//! ([`warpspec_tableau::frontend`]) over tier 0's compiled expressions
//!
//! This module only says what an expression is to that translation ([`Host`]): its shape, its
//! level, what a name or call stands for, what a constant domain holds and what a constant
//! part evaluates to. Which part becomes an atom, which folds, how an IF guard is read and
//! how the checks and their tableaux are built are the front end's, so the checks are the
//! generator's, atom for atom and node for node

use std::rc::Rc;

use warpspec_sema::level::LevelSemantics;
use warpspec_sema::liveness::{self, Setup};
use warpspec_tableau::Tf;
use warpspec_tableau::frontend::{
    self, AssembleError, Atoms, ConstValue, PlanInput, PropertyHost, Scoped, Shape, TableauError,
    TemporalCheck, Translator,
};

use crate::diag::LiveSteps;
use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Defer, Deferral, Env, LetFrom, Machine, let_frame, lookup, push,
};
use crate::level::{Level, Outer};
use crate::startup::{DomainPhase, ScopedTemporal, constant_error};
use crate::value::Value;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpId, Temporal};

pub(crate) use warpspec_tableau::tlc_schedule::{Fair, Schedule};

/// What an atom tests
pub(crate) type AtomKind<'p> = frontend::AtomKind<&'p Expr>;

/// An atom: what it tests, the frames it is evaluated in, and a name for a refusal
pub(crate) type Atom<'p> = frontend::Atom<&'p Expr, Env<'p>>;

/// One liveness check: a disjunct of a temporal conjunct's negation, with the SPECIFICATION's
/// conjuncts that are neither WF nor SF
pub(crate) type Check = TemporalCheck;

/// The liveness checks of a program, ready for the search to record its graph for
pub(crate) struct Plan<'p> {
    /// The state atoms the checks and the fairness read, in the front end's order
    pub state: Vec<Atom<'p>>,
    /// The step atoms the checks and the fairness read, in the front end's order
    pub step: Vec<Atom<'p>>,
    /// Every step atom, each read on every step the search records
    pub used_step: Vec<usize>,
    pub fair: Vec<Fair>,
    /// Each check, in the order they are checked
    pub checks: Vec<Check>,
    /// The PROPERTIES with a check that needs a tableau, in the cfg's order, as the generator
    /// lists them for a SYMMETRY (`UnderSymmetry`)
    pub tableau_props: Vec<String>,
    /// Whether the checks are of more than one PROPERTY
    pub several: bool,
    /// The state atoms the checks' tableaux read, ascending, which TLC tests on initial
    /// states (`LiveCheck.addInitState`) and on newly kept successors (`TableauLiveChecker`)
    pub tableau_atoms: Vec<usize>,
    /// The state atoms evaluated only when a state is expanded (`OrderOfSolution.checkState`
    /// and fairness `ENABLED`): those the checks and the fairness read, less
    /// [`Self::tableau_atoms`], matching TLC's `LiveCheck.addNextState` order
    pub source_atoms: Vec<usize>,
    /// TLC's evaluation order, shared by graph recording and fault recovery
    pub schedule: Schedule,
    /// Original formulas for TLC's counterexample replay on a directly recorded graph
    pub replay: Option<LassoProperties<'p>>,
}

pub(crate) struct LassoProperties<'p> {
    pub atoms: Atoms<&'p Expr, Env<'p>>,
    pub formulas: Vec<Tf>,
    /// The PROPERTY of each formula
    pub names: Vec<String>,
}

/// The refusal of what the liveness pass does not check as TLC does
fn refuse(why: impl std::fmt::Display) -> Fault {
    Fault::unsupported(format!("liveness: {why}"))
}

/// Why building the liveness plan failed
pub(crate) enum PlanError {
    /// Interpreter fault (refusal, limit, memory, etc.)
    Fault(Fault),
    /// The PROPERTYs simplify to TRUE, which only TLC's model checker refuses (exit 77)
    Tautology,
    /// A TLC temporal/tableau error (exit 255)
    Temporal {
        property: String,
        error: TableauError,
    },
}

impl From<Fault> for PlanError {
    fn from(f: Fault) -> Self {
        Self::Fault(f)
    }
}

impl<'p> Plan<'p> {
    /// The scopes of every atom the checks evaluate
    pub(crate) fn scopes(&self) -> impl Iterator<Item = &Env<'p>> {
        let replayed = self
            .replay
            .iter()
            .flat_map(|r| r.atoms.state.iter().chain(&r.atoms.step));
        let read = self.state.iter().chain(&self.step);
        read.chain(replayed).map(|atom| &atom.env)
    }

    /// What TLC's liveness step does for these checks
    pub(crate) fn steps(&self) -> LiveSteps {
        match self
            .schedule
            .solutions
            .iter()
            .any(|s| !s.particles.is_empty())
        {
            true => LiveSteps::Revisit,
            false => LiveSteps::Stutter,
        }
    }

    /// Whether the PROPERTIES simplified to TRUE, so no behavior can violate them and a
    /// compiled search records no graph (`TemporalSchedule::is_vacuous`)
    pub(crate) fn is_vacuous(&self) -> bool {
        self.checks.is_empty() && self.schedule.solutions.is_empty() && self.fair.is_empty()
    }

    /// Builds TLC's solutions before assumptions. Simulation accepts an empty set of
    /// solutions when the whole negated property simplifies to FALSE
    pub(crate) fn build(
        m: &Machine<'p>,
        temporal: &[ScopedTemporal<'p>],
    ) -> Result<Option<Self>, PlanError> {
        if temporal.is_empty() {
            return Ok(None);
        }
        // constant domains and constant parts are evaluated here, where no effect may run
        let _deferred = m.defer_as(Deferral::Liveness);
        Build::new(m).plan(temporal)
    }

    /// The checks of `temporal` (already resolved by startup), or None when there
    /// are no temporal PROPERTY conjuncts
    pub fn new(
        m: &Machine<'p>,
        temporal: &[ScopedTemporal<'p>],
    ) -> Result<Option<Self>, PlanError> {
        let Some(plan) = Self::build(m, temporal)? else {
            // ModelChecker alone rejects zero solutions when liveness was enabled
            return if temporal.is_empty() {
                Ok(None)
            } else {
                Err(PlanError::Tautology)
            };
        };
        Ok(Some(plan))
    }
}

/// Tier 0's compiled expressions as the property front end reads them
struct Host<'m, 'p> {
    m: &'m Machine<'p>,
}

fn env_id(env: &Env<'_>) -> usize {
    env.as_ref().map_or(0, |f| Rc::as_ptr(f) as usize)
}

impl<'m, 'p> Host<'m, 'p> {
    /// The body of the operator `c` applied to `args`, with its parameters bound to them
    fn call(&self, c: Closure<'p>, args: &'p [Expr], env: &Env<'p>) -> R<Option<Scoped<'p, Self>>> {
        let m = self.m;
        let bind = |params: &[u32]| -> R<Vec<Binding<'p>>> {
            if params.len() != args.len() {
                return Err(refuse(
                    "an operator applied to the wrong number of arguments",
                ));
            }
            args.iter()
                .zip(params)
                .map(|(a, &k)| m.arg_binding(a, k, env, &Ctx::CONSTANT, Defer::EachUse))
                .collect()
        };
        Ok(Some(match c {
            Closure::Global(id) => {
                let op = &m.prog.hir.ops[id];
                if op.params.is_empty() {
                    (&op.body, m.definition_env(id, env))
                } else {
                    (&op.body, push(&None, bind(&op.params)?))
                }
            }
            Closure::Lambda(l, lenv) => {
                let params = vec![0; l.params as usize];
                (&l.body, push(&lenv, bind(&params)?))
            }
            Closure::Let(d, frame) => {
                let fenv = Some(frame);
                if d.params.is_empty() {
                    (&d.body, fenv)
                } else {
                    (&d.body, push(&fenv, bind(&d.params)?))
                }
            }
            // no body to unfold, so evaluating the application raises its error
            Closure::Undefined => return Ok(None),
        }))
    }

    /// The expression `e` as SANY prints it (`SemanticNode.toString`): a numeral itself, any
    /// other its source range, or its value `v` where that is not known
    fn shown(&self, e: &Expr, v: &Value) -> String {
        match (&e.kind, v) {
            (ExprKind::Lit(_), Value::Int(i)) => i.to_string(),
            _ => self
                .m
                .prog
                .locations
                .get(&e.id())
                .map_or_else(|| v.describe().to_string(), |at| at.location()),
        }
    }

    /// Evaluates `e` with no effect allowed and the state unread
    fn eval_quiet(&self, e: &'p Expr, env: &Env<'p>) -> R<Value> {
        let m = self.m;
        let _deferred = m.defer_as(Deferral::Liveness);
        m.eval(e, env, &Ctx::CONSTANT)
    }
}

/// Whether `v` is a concrete non-lazy value whose structural equality faithfully equates
/// constant arguments across recursive temporal calls
fn is_concrete_key(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(is_concrete_key),
        Value::Rec(fs, _) => fs.stored().iter().all(|(_, x)| is_concrete_key(x)),
        Value::Fun(ps, _) => ps
            .iter()
            .all(|(k, x)| is_concrete_key(k) && is_concrete_key(x)),
        Value::Lazy(_) | Value::LazyFun(_) | Value::Misread(_) => false,
    }
}

#[derive(Clone, PartialEq, Eq)]
enum CalleeId {
    Global(OpId),
    Let(ExprId, usize),
}

#[derive(Clone, PartialEq, Eq)]
enum ArgSummary {
    Const(Value),
    State(Level),
}

#[derive(Clone, PartialEq, Eq)]
struct InterpCallKey {
    callee: CalleeId,
    args: Vec<ArgSummary>,
}

impl<'m, 'p> PropertyHost<'p> for Host<'m, 'p> {
    type Node = Expr;
    type Binds = [warpspec_sema::hir::Bind];
    type Env = Env<'p>;
    type Error = PlanError;
    type CallKey = InterpCallKey;

    fn shape(&self, e: &'p Expr, env: &Env<'p>) -> Shape<'p, Expr, [warpspec_sema::hir::Bind]> {
        match &e.kind {
            ExprKind::Label(x) => Shape::Label(x),
            ExprKind::And(xs) => Shape::And(xs),
            ExprKind::Or(xs) => Shape::Or(xs),
            ExprKind::Not(x) => Shape::Not(x),
            ExprKind::Implies(p, q) => Shape::Implies(p, q),
            ExprKind::If(c, x, y) => Shape::If(c, x, y),
            ExprKind::Quant(univ, binds, body) => Shape::Quant(*univ, binds, body),
            ExprKind::Temporal(Temporal::Always, xs) if xs.len() == 1 => Shape::Always(&xs[0]),
            ExprKind::Temporal(Temporal::Eventually, xs) if xs.len() == 1 => {
                Shape::Eventually(&xs[0])
            }
            ExprKind::Temporal(Temporal::LeadsTo, xs) if xs.len() == 2 => {
                Shape::LeadsTo(&xs[0], &xs[1])
            }
            ExprKind::Temporal(kind @ (Temporal::Wf | Temporal::Sf), xs) if xs.len() == 2 => {
                Shape::Fair {
                    strong: *kind == Temporal::Sf,
                    sub: &xs[0],
                    act: &xs[1],
                }
            }
            ExprKind::Enabled(x) => Shape::Enabled(x),
            ExprKind::AngleAct(act, sub) => Shape::Angle { act, sub },
            ExprKind::SquareAct(act, sub) => Shape::Square { act, sub },
            ExprKind::Let(..) => Shape::Let,
            ExprKind::Local(s) => match lookup(env, *s).0 {
                Binding::Thunk(..) | Binding::Arg(..) => Shape::Param,
                Binding::Let(..) | Binding::Op(_) => Shape::Local(&[]),
                Binding::Val(_) => Shape::Other,
            },
            ExprKind::CallLocal(_, args) => Shape::Local(args),
            _ => Shape::Other,
        }
    }

    fn level(&self, e: &'p Expr, env: &Env<'p>, sem: LevelSemantics) -> Level {
        crate::level::expr_level(self.m.prog.hir.ops.defs(), e, env, sem, Outer::Bound)
    }

    fn unfold(&self, e: &'p Expr, env: &Env<'p>) -> Result<Option<Scoped<'p, Self>>, PlanError> {
        let prog = self.m.prog;
        Ok(match &e.kind {
            ExprKind::Call(id, args) => {
                let op = &prog.hir.ops[*id];
                // TLC's `Liveness.astToLiveAppl` only expands RECURSIVE operators at temporal level
                if op.recursive && self.level(e, env, LevelSemantics::TlcBound) < Level::Temporal {
                    None
                } else {
                    self.call(Closure::Global(*id), args, env)?
                }
            }
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => {
                        let c = c.clone();
                        let is_rec = match &c {
                            Closure::Global(id) => prog.hir.ops[*id].recursive,
                            Closure::Let(d, _) => d.recursive,
                            Closure::Lambda(..) | Closure::Undefined => false,
                        };
                        if is_rec && self.level(e, env, LevelSemantics::TlcBound) < Level::Temporal
                        {
                            None
                        } else {
                            self.call(c, args, env)?
                        }
                    }
                    Binding::Let(d, ..) => {
                        if d.recursive
                            && self.level(e, env, LevelSemantics::TlcBound) < Level::Temporal
                        {
                            None
                        } else {
                            self.call(Closure::Let(d, frame.clone()), args, env)?
                        }
                    }
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) if args.is_empty() => {
                        Some((*x, tenv.clone()))
                    }
                    _ => None,
                }
            }
            ExprKind::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => Some((*x, tenv.clone())),
                    Binding::Let(d, from, _) if d.params.is_empty() => {
                        Some((&d.body, self.m.let_env(d, *from, frame)))
                    }
                    Binding::Op(Closure::Global(id)) if prog.hir.ops[*id].params.is_empty() => {
                        Some((&prog.hir.ops[*id].body, self.m.definition_env(*id, env)))
                    }
                    _ => None,
                }
            }
            ExprKind::Let(g, body) => Some((&**body, let_frame(g, env, LetFrom::Action))),
            _ => None,
        })
    }

    /// The frames of a bounded quantifier over constant domains, the first bound slowest,
    /// as the generator expands it
    fn instances(
        &self,
        binds: &'p [warpspec_sema::hir::Bind],
        env: &Env<'p>,
    ) -> Result<Vec<Env<'p>>, PlanError> {
        DomainPhase::Tableau
            .contexts(self.m, binds, env)?
            .ok_or_else(|| {
                PlanError::Fault(refuse("a quantifier over a domain that is not constant"))
            })
    }

    fn eval_constant(&self, e: &'p Expr, env: &Env<'p>) -> ConstValue {
        match self.eval_quiet(e, env) {
            Ok(Value::Bool(b)) => ConstValue::Bool(b),
            Ok(v) => ConstValue::Raised(TableauError::NotBoolean(self.shown(e, &v))),
            Err(f) if f.is_tlc_error() => ConstValue::Raised(constant_error(&f)),
            Err(f) => ConstValue::Refused(f.message().to_owned()),
        }
    }

    /// The value of the IF guard `c` as TLC computes it on no state (`Liveness.astToLiveAppl`):
    /// TLC evaluates `c` on `TLCState.Empty` inside `try { ... } catch (Exception e) {}` and
    /// picks a branch only when the result is a Boolean; any exception (reading a variable or
    /// any evaluation error) or non-Boolean falls through to keeping both branches
    fn guard(&self, c: &'p Expr, env: &Env<'p>) -> Result<Option<bool>, PlanError> {
        let m = self.m;
        let read = m.search.read_stateless.replace(false);
        let r = self.eval_quiet(c, env);
        if m.search.read_stateless.replace(read) {
            return Ok(None);
        }
        match r {
            Ok(Value::Bool(b)) => Ok(Some(b)),
            Ok(_)
            | Err(
                Fault::Eval(_)
                | Fault::Method(_)
                | Fault::Sourced(_)
                | Fault::Undefined(_)
                | Fault::Module(_)
                | Fault::Arithmetic(_, _)
                | Fault::EmptySequence(_)
                | Fault::Overflow(_)
                | Fault::Assert(_),
            ) => Ok(None),
            Err(f) => Err(PlanError::Fault(f)),
        }
    }

    fn scope_id(&self, env: &Env<'p>) -> usize {
        env_id(env)
    }

    fn refuse(&self, why: String) -> PlanError {
        PlanError::Fault(refuse(why))
    }

    fn tableau_error(&self, name: &str, error: TableauError) -> PlanError {
        PlanError::Temporal {
            property: name.to_string(),
            error,
        }
    }

    fn recursive_call_key(&self, e: &'p Expr, env: &Env<'p>) -> Option<InterpCallKey> {
        let prog = self.m.prog;
        let (callee, params, args): (CalleeId, &[u32], &[Expr]) = match &e.kind {
            ExprKind::Call(id, args) => {
                let op = &prog.hir.ops[*id];
                if !op.recursive {
                    return None;
                }
                (CalleeId::Global(*id), &op.params, args)
            }
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Let(d, ..) if d.recursive => (
                        CalleeId::Let(d.body.id(), Rc::as_ptr(frame) as usize),
                        &d.params,
                        args,
                    ),
                    Binding::Op(Closure::Global(id)) if prog.hir.ops[*id].recursive => {
                        (CalleeId::Global(*id), &prog.hir.ops[*id].params, args)
                    }
                    Binding::Op(Closure::Let(d, f)) if d.recursive => (
                        CalleeId::Let(d.body.id(), Rc::as_ptr(f) as usize),
                        &d.params,
                        args,
                    ),
                    _ => return None,
                }
            }
            _ => return None,
        };
        if params.len() != args.len()
            || params.iter().any(|&k| k > 0)
            || self.level(e, env, LevelSemantics::TlcBound) != Level::Temporal
        {
            return None;
        }
        let m = self.m;
        let mut arg_keys = Vec::with_capacity(args.len());
        for arg in args {
            let prev = m.search.read_stateless.replace(false);
            let r = self.eval_quiet(arg, env);
            let read_state = m.search.read_stateless.replace(prev);
            if read_state {
                arg_keys.push(ArgSummary::State(self.level(
                    arg,
                    env,
                    LevelSemantics::TlcBound,
                )));
            } else if let Ok(v) = r
                && is_concrete_key(&v)
            {
                arg_keys.push(ArgSummary::Const(v));
            } else {
                return None;
            }
        }
        Some(InterpCallKey {
            callee,
            args: arg_keys,
        })
    }
}

/// What translating the temporal properties gives beside their atoms
#[derive(Default)]
struct Translated {
    fair: Vec<Fair>,
    assume: Vec<Tf>,
    /// Each temporal conjunct's formula in the order TLC evaluates it
    ordered: Vec<Tf>,
}

struct Build<'m, 'p> {
    host: Host<'m, 'p>,
    atoms: Atoms<&'p Expr, Env<'p>>,
    /// Each temporal conjunct's PROPERTY and formula
    temporal: Vec<(String, Tf)>,
}

impl<'m, 'p> Build<'m, 'p> {
    fn new(m: &'m Machine<'p>) -> Self {
        Build {
            host: Host { m },
            atoms: Atoms::default(),
            temporal: Vec::new(),
        }
    }

    /// Numbers the atoms of `temporal` and the SPECIFICATION's fairness
    fn translate(&mut self, temporal: &[ScopedTemporal<'p>]) -> Result<Translated, PlanError> {
        let prog = self.host.m.prog;
        let Translated {
            mut fair,
            mut assume,
            mut ordered,
        } = Translated::default();
        let mut tr = Translator::new(&self.host, &mut self.atoms);
        for item in liveness::setup(&prog.plan.fairness, temporal) {
            match item {
                Setup::Assumption(f) => tr.fairness(f, &None, &mut fair, &mut assume)?,
                Setup::Property(part) => {
                    let f = tr.ordered_formula(&part.property, part.expr, &part.env)?;
                    ordered.push(f.clone());
                    let f = f.simplified();
                    self.temporal.push((part.property.clone(), f));
                }
            }
        }
        Ok(Translated {
            fair,
            assume,
            ordered,
        })
    }

    fn plan(mut self, temporal: &[ScopedTemporal<'p>]) -> Result<Option<Plan<'p>>, PlanError> {
        let m = self.host.m;
        let prog = m.prog;
        let Translated {
            fair,
            assume,
            ordered,
        } = self.translate(temporal)?;
        // the expansion grows with the formula's disjuncts, so it gives up at the run's
        // deadline as evaluation does, which the check reads as its limit
        let budget = m.budget();
        let mut tick = || budget.tick().map_err(|f| f.message().to_string());
        let plan = frontend::assemble(
            &PlanInput {
                state_atoms: self.atoms.state.len(),
                step_atoms: &self.atoms.step,
                temporal: &self.temporal,
                assume: &assume,
                fair: &fair,
            },
            &mut tick,
        )
        .map_err(|e| match e {
            AssembleError::ActionForm(name) => {
                self.host.tableau_error(&name, TableauError::ActionForm)
            }
            AssembleError::Refused(why) => PlanError::Fault(refuse(why)),
        })?;
        // only a proven FALSE negation gives zero solutions here. A tableau with
        // no nodes, such as <>TRUE's, is still a different case
        if plan.tautology {
            return Ok(None);
        }
        // tier 0 evaluates a tableau node's predicates one atom at a time, so the compound
        // predicates TLC's schedule evaluates whole are not its atoms
        let real = plan.state_order.len();
        let tableau_atoms: Vec<usize> = plan
            .tableau_atoms
            .iter()
            .copied()
            .filter(|&k| k < real)
            .collect();
        let source_atoms = plan
            .graph_state
            .iter()
            .copied()
            .filter(|k| tableau_atoms.binary_search(k).is_err())
            .collect();
        let state = plan
            .state_order
            .iter()
            .map(|&k| self.atoms.state[k].clone())
            .collect();
        let step: Vec<Atom<'p>> = plan
            .step_order
            .iter()
            .zip(&plan.step_guards)
            .map(|(&k, &guard)| {
                let mut atom = self.atoms.step[k].clone();
                if let AtomKind::Angle { enabled, .. } = &mut atom.kind {
                    *enabled = guard;
                }
                atom
            })
            .collect();
        // TLC names the violated properties by evaluating them again on the lasso, which
        // reads `TLCExt!Trace` with no trace to read
        let replay = !prog.uses_trace;
        Ok(Some(Plan {
            state,
            used_step: (0..step.len()).collect(),
            step,
            fair: plan.fair,
            checks: plan.checks,
            tableau_props: plan.tableau_props,
            several: plan.several,
            tableau_atoms,
            source_atoms,
            schedule: plan.schedule,
            replay: replay.then_some(LassoProperties {
                atoms: self.atoms,
                formulas: ordered,
                names: self.temporal.into_iter().map(|(name, _)| name).collect(),
            }),
        }))
    }
}
