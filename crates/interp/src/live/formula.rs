//! The liveness checks of a program: each temporal PROPERTY conjunct and the SPECIFICATION's
//! fairness, translated by the property front end every engine shares
//! ([`warpspec_tableau::frontend`]) over tier 0's compiled expressions
//!
//! This module only says what an expression is to that translation ([`Host`]): its shape, its
//! level, what a name or call stands for, what a constant domain holds and what a constant
//! part evaluates to. Which part becomes an atom, which folds, how an IF guard is read and
//! how the checks and their tableaux are built are the front end's, so the checks are the
//! generator's, atom for atom and node for node

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use warpspec_sema::level::LevelSemantics;
use warpspec_tableau::Tf;
use warpspec_tableau::frontend::{
    self, Atoms, ConstValue, PlanInput, PropertyHost, Scoped, Shape, TableauError, TemporalCheck,
    Translator,
};

use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Defer, Deferral, Effects, Env, LetFrom, Machine, let_frame, lookup, push,
};
use crate::ir::{Expr, Temporal};
use crate::level::{Level, Outer};
use crate::load::SymmetryLiveness;
use crate::value::Value;

pub(crate) use warpspec_tableau::tlc_schedule::Fair;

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
    /// The state atoms the checks' tableaux read, ascending, which TLC tests on initial
    /// states (`LiveCheck.addInitState`) and on newly kept successors (`TableauLiveChecker`)
    pub tableau_atoms: Vec<usize>,
    /// The state atoms evaluated only when a state is expanded (`OrderOfSolution.checkState`
    /// and fairness `ENABLED`): those the checks and the fairness read, less
    /// [`Self::tableau_atoms`], matching TLC's `LiveCheck.addNextState` order
    pub source_atoms: Vec<usize>,
}

/// The refusal of PROPERTYs whose temporal conjuncts no behavior can violate
fn tautology() -> Fault {
    refuse("PROPERTYs whose temporal formulas fold to TRUE, which TLC may refuse as a tautology")
}

/// How deep a PROPERTY's conjunctions and definitions may nest, as TLC's stack allows
const MAX_DEPTH: u32 = warpspec_sema::MAX_SPLIT_DEPTH;

/// The refusal of what the liveness pass does not check as TLC does
fn refuse(why: impl std::fmt::Display) -> Fault {
    Fault::unsupported(format!("liveness: {why}"))
}

impl<'p> Plan<'p> {
    /// The checks of `m`'s program, or None when it has no temporal PROPERTY conjunct
    pub fn new(m: &Machine<'p>) -> R<Option<Self>> {
        let prog = m.prog;
        if prog.temporal.is_empty() {
            return Ok(None);
        }
        // constant domains and constant parts are evaluated here, where no effect may run
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = Build::new(m).plan();
        m.effects.set(was);
        let plan = r?;
        // over every state the checks are the spec's without SYMMETRY, which the search makes
        // once a search by orbits has given the counts and the safety verdicts; over the
        // orbits without a VIEW, only a check needing no tableau is, and only the compiled
        // pipeline checks that graph (with a VIEW, tier 0 checks TLC's VIEW(min_orbit(s))
        // graph directly under `SymmetryLiveness::Orbits`)
        if prog.view.is_none()
            && prog.symmetry.is_some()
            && prog.symmetry_liveness == SymmetryLiveness::Orbits
            && plan.tableau_props.is_empty()
        {
            return Err(refuse(
                "temporal PROPERTIES under a SYMMETRY checked over its orbits, as TLC \
                 checks them, which the compiled pipeline does",
            ));
        }
        // under a VIEW the lasso is TLC's replay of each view's first successor, which would
        // run Next's effects again; it evaluates no CONSTRAINT or ACTION_CONSTRAINT, so what
        // they call is not run again
        if prog.view.is_some() && prog.live_runtime {
            return Err(refuse(
                "temporal PROPERTIES under a VIEW in a spec that calls TLC's runtime operators",
            ));
        }
        Ok(Some(plan))
    }
}

/// Tier 0's compiled expressions as the property front end reads them
struct Host<'m, 'p> {
    m: &'m Machine<'p>,
    /// The state-level parts already checked ([`Host::probe`]), by expression and frames,
    /// each holding its frames so no other frames take their address while the plan is built
    probed: RefCell<HashMap<(usize, usize), Env<'p>>>,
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
                let op = &m.prog.ops[id as usize];
                if op.params.is_empty() {
                    (&op.body, None)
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
        }))
    }

    /// Evaluates `e` with no effect allowed and the state unread
    fn eval_quiet(&self, e: &'p Expr, env: &Env<'p>) -> R<Value> {
        let m = self.m;
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = m.eval(e, env, &Ctx::CONSTANT);
        m.effects.set(was);
        r
    }

    /// The value of the constant part `e` of PROPERTY `name`, which TLC computes as it builds
    /// the tableau; one that fails or is no Boolean is refused
    fn constant_part(&self, name: &str, e: &'p Expr, env: &Env<'p>) -> R<bool> {
        match self.eval_quiet(e, env) {
            Ok(Value::Bool(b)) => Ok(b),
            Ok(v) => Err(refuse(format!(
                "PROPERTY {name} has a constant part that is a {}, no Boolean, which TLC stops on as it builds the tableau",
                v.describe()
            ))),
            Err(f) => Err(refuse(format!(
                "PROPERTY {name} has a constant part TLC computes as it builds the tableau, which fails: {}",
                f.message()
            ))),
        }
    }

    /// Checks the state-level formula `e` of PROPERTY `name` as TLC builds it into its
    /// tableau (`Liveness.astToLive`): it evaluates each constant part it reaches through
    /// `/\`, `\/`, `~`, `=>`, IF and definitions, whatever the rest would short-circuit, and
    /// stops on one that fails or is no Boolean (exit 255). Those are refused here, as is any
    /// such part TLC may not reach, which the compiled pipeline tells apart. Each expression
    /// is checked once in each frames, so definitions naming one another many times over are
    /// walked once each
    fn probe(&self, name: &str, e: &'p Expr, env: &Env<'p>, depth: u32) -> R<()> {
        if depth > MAX_DEPTH {
            return Err(refuse(format!(
                "PROPERTY {name}: its definitions name each other more than {MAX_DEPTH} deep"
            )));
        }
        let at = (e as *const Expr as usize, env_id(env));
        if self.probed.borrow().contains_key(&at) {
            return Ok(());
        }
        self.probed.borrow_mut().insert(at, env.clone());
        if frontend::is_constant(self, e, env) {
            return self.constant_part(name, e, env).map(drop);
        }
        let d = depth + 1;
        match e {
            Expr::And(xs) | Expr::Or(xs) => xs.iter().try_for_each(|x| self.probe(name, x, env, d)),
            Expr::Not(x) => self.probe(name, x, env, d),
            Expr::Implies(p, q) => {
                self.probe(name, p, env, d)?;
                self.probe(name, q, env, d)
            }
            Expr::If(c, x, y) => match self.guard(c, env)? {
                Some(b) => self.probe(name, if b { x } else { y }, env, d),
                None => {
                    self.probe(name, c, env, d)?;
                    self.probe(name, x, env, d)?;
                    self.probe(name, y, env, d)
                }
            },
            // an ENABLED and a quantifier are atoms TLC builds without evaluating their parts
            Expr::Enabled(_) | Expr::Quant(..) => Ok(()),
            _ => match self.unfold(e, env)? {
                Some((b, en)) => self.probe(name, b, &en, d),
                None => Ok(()),
            },
        }
    }
}

impl<'m, 'p> PropertyHost<'p> for Host<'m, 'p> {
    type Node = Expr;
    type Binds = [crate::ir::Bind];
    type Env = Env<'p>;
    type Error = Fault;

    fn shape(&self, e: &'p Expr, env: &Env<'p>) -> Shape<'p, Expr, [crate::ir::Bind]> {
        match e {
            Expr::And(xs) => Shape::And(xs),
            Expr::Or(xs) => Shape::Or(xs),
            Expr::Not(x) => Shape::Not(x),
            Expr::Implies(p, q) => Shape::Implies(p, q),
            Expr::If(c, x, y) => Shape::If(c, x, y),
            Expr::Quant(univ, binds, body) => Shape::Quant(*univ, binds, body),
            Expr::Temporal(Temporal::Always, xs) if xs.len() == 1 => Shape::Always(&xs[0]),
            Expr::Temporal(Temporal::Eventually, xs) if xs.len() == 1 => Shape::Eventually(&xs[0]),
            Expr::Temporal(Temporal::LeadsTo, xs) if xs.len() == 2 => {
                Shape::LeadsTo(&xs[0], &xs[1])
            }
            Expr::Temporal(kind @ (Temporal::Wf | Temporal::Sf), xs) if xs.len() == 2 => {
                Shape::Fair {
                    strong: *kind == Temporal::Sf,
                    sub: &xs[0],
                    act: &xs[1],
                }
            }
            Expr::Enabled(x) => Shape::Enabled(x),
            Expr::AngleAct(act, sub) => Shape::Angle { act, sub },
            Expr::SquareAct(act, sub) => Shape::Square { act, sub },
            Expr::Let(..) => Shape::Let,
            Expr::Local(s) => match lookup(env, *s).0 {
                Binding::Thunk(..) | Binding::Arg(..) => Shape::Param,
                Binding::Let(..) | Binding::Op(_) => Shape::Local(&[]),
                _ => Shape::Other,
            },
            Expr::CallLocal(_, args) => Shape::Local(args),
            _ => Shape::Other,
        }
    }

    fn level(&self, e: &'p Expr, env: &Env<'p>, sem: LevelSemantics) -> Level {
        crate::level::expr_level(&self.m.prog.ops, e, env, sem, Outer::Bound)
    }

    fn unfold(&self, e: &'p Expr, env: &Env<'p>) -> R<Option<Scoped<'p, Self>>> {
        let prog = self.m.prog;
        Ok(match e {
            Expr::Call(id, args) => self.call(Closure::Global(*id), args, env)?,
            Expr::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => {
                        let c = c.clone();
                        self.call(c, args, env)?
                    }
                    Binding::Let(d, ..) => self.call(Closure::Let(d, frame.clone()), args, env)?,
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) if args.is_empty() => {
                        Some((*x, tenv.clone()))
                    }
                    _ => None,
                }
            }
            Expr::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => Some((*x, tenv.clone())),
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        Some((&d.body, Some(frame.clone())))
                    }
                    Binding::Op(Closure::Global(id))
                        if prog.ops[*id as usize].params.is_empty() =>
                    {
                        Some((&prog.ops[*id as usize].body, None))
                    }
                    _ => None,
                }
            }
            Expr::Let(g, body) => Some((&**body, let_frame(g, env, LetFrom::Expression))),
            _ => None,
        })
    }

    /// The frames of a bounded quantifier over constant domains, the first bound slowest,
    /// as the generator expands it
    fn instances(&self, binds: &'p [crate::ir::Bind], env: &Env<'p>) -> R<Vec<Env<'p>>> {
        let m = self.m;
        let not_constant = || refuse("a quantifier over a domain that is not constant");
        let mut sets = Vec::new();
        for b in binds {
            if !m.prog.is_constant(&b.set, env) {
                return Err(not_constant());
            }
            match m.eval(&b.set, env, &Ctx::CONSTANT) {
                Ok(v) => sets.push(v),
                Err(Fault::Eval(_) | Fault::Assert(_)) => return Err(not_constant()),
                Err(u) => return Err(u),
            }
        }
        let mut out = Vec::new();
        let mut keys = Vec::new();
        m.each_binding_keys(binds, &sets, env, &mut keys, &mut |e, _| {
            out.push(e.clone());
            Ok(true)
        })
        .map_err(|f| match f {
            Fault::Eval(_) | Fault::Assert(_) => not_constant(),
            u => u,
        })?;
        Ok(out)
    }

    fn eval_constant(&self, e: &'p Expr, env: &Env<'p>) -> ConstValue {
        match self.eval_quiet(e, env) {
            Ok(Value::Bool(b)) => ConstValue::Bool(b),
            Ok(v) => ConstValue::Raised(TableauError::NotBoolean(v.describe().to_string())),
            Err(Fault::Eval(m) | Fault::Assert(m)) => ConstValue::Raised(TableauError::Eval(m)),
            // what tier 0 cannot evaluate is refused where the part is checked
            // ([`Host::probe`]), before it could become an atom
            Err(_) => ConstValue::Unknown,
        }
    }

    /// The value of the IF guard `c` as TLC computes it on no state, which short-circuits as
    /// evaluation does, so `TRUE \/ x = 0` is TRUE: None where it reads a variable, and
    /// refused where it fails or is no Boolean without reading one, which TLC stops on as it
    /// builds the tableau
    fn guard(&self, c: &'p Expr, env: &Env<'p>) -> R<Option<bool>> {
        let m = self.m;
        let read = m.read_stateless.replace(false);
        let r = self.eval_quiet(c, env);
        if m.read_stateless.replace(read) {
            return Ok(None);
        }
        match r {
            Ok(Value::Bool(b)) => Ok(Some(b)),
            Ok(v) => Err(refuse(format!(
                "an IF guard that is a {}, no Boolean, which TLC stops on as it builds the tableau",
                v.describe()
            ))),
            Err(f) => Err(refuse(format!(
                "an IF guard TLC computes on no state as it builds the tableau, which fails: {}",
                f.message()
            ))),
        }
    }

    fn scope_id(&self, env: &Env<'p>) -> usize {
        env_id(env)
    }

    fn refuse(&self, why: String) -> Fault {
        refuse(why)
    }

    /// TLC's error building a tableau, which the compiled pipeline words as TLC does
    fn tableau_error(&self, name: &str, error: TableauError) -> Fault {
        refuse(format!(
            "PROPERTY {name}: TLC stops as it builds the tableau: {error}"
        ))
    }

    fn check_state_leaf(&self, name: &str, e: &'p Expr, env: &Env<'p>) -> R<()> {
        self.probe(name, e, env, 0)
    }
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
            host: Host {
                m,
                probed: RefCell::default(),
            },
            atoms: Atoms::default(),
            temporal: Vec::new(),
        }
    }

    fn plan(mut self) -> R<Plan<'p>> {
        let m = self.host.m;
        let prog = m.prog;
        for part in &prog.temporal {
            if part.labeled {
                let f = Translator::new(&self.host, &mut self.atoms).formula(
                    &part.property,
                    &part.expr,
                    &None,
                )?;
                self.temporal.push((part.property.clone(), f));
            } else {
                self.conjunct(&part.property, part.whole, &part.expr, &None, 0)?;
            }
        }
        let (mut fair, mut assume) = (Vec::new(), Vec::new());
        {
            let mut tr = Translator::new(&self.host, &mut self.atoms);
            for f in &prog.fairness {
                tr.fairness(f, &None, &mut fair, &mut assume)?;
            }
        }
        if assume.iter().any(Tf::has_illegal_step) {
            return Err(refuse(
                "SPECIFICATION: temporal formulas containing actions must be of forms <>[]A or []<>A",
            ));
        }
        for (name, f) in &self.temporal {
            if f.neg().has_illegal_step() {
                return Err(refuse(format!(
                    "PROPERTY {name}: temporal formulas containing actions must be of forms <>[]A or []<>A"
                )));
            }
        }
        // the expansion grows with the formula's disjuncts, so it gives up at the run's
        // deadline as evaluation does, which the check reads as its limit
        let budget = m.budget();
        let mut tick = || budget.tick().map_err(|f| f.message().to_string());
        let plan = frontend::assemble(
            &PlanInput {
                state_atoms: self.atoms.state.len(),
                step_atoms: self.atoms.step.len(),
                temporal: &self.temporal,
                assume: &assume,
                fair: &fair,
                leading_state: &[],
                extra_step: &[],
            },
            &mut tick,
        )
        .map_err(refuse)?;
        // every temporal conjunct's negation is FALSE, which TLC refuses (exit 77); a negation
        // whose tableau has no node, such as <>TRUE's, leaves no check, and TLC passes it
        if plan.tautology {
            return Err(tautology());
        }
        // TLC expands each SF into a 2-way disjunction in DNF using 32-bit int counts, so 31
        // or more SF conjuncts overflow 2^31 > i32::MAX and TLC exits 255
        if plan.fair.iter().filter(|f| f.strong).count() >= 31 {
            return Err(Fault::eval(
                "TLC cannot handle the temporal formula because it exceeds the maximum supported size in disjunctive normal form.",
            ));
        }
        if prog.view.is_some()
            && plan.fair.is_empty()
            && plan.checks.iter().any(|c| c.tableau.safety_sink.is_some())
        {
            return Err(refuse(
                "safety-temporal PROPERTIES under a VIEW, where TLC tests each concrete successor's tableau consistency and expands aliased views separately",
            ));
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
            .map(|&k| self.atoms.step[k].clone())
            .collect();
        Ok(Plan {
            state,
            used_step: (0..step.len()).collect(),
            step,
            fair: plan.fair,
            checks: plan.checks,
            tableau_props: plan.tableau_props,
            tableau_atoms,
            source_atoms,
        })
    }

    /// TLC's bound on the level of `e` in the frames `env` (`getLevelBound`): `[A]_v` and
    /// `<<A>>_v` are actions, ENABLED a state predicate, whatever their operands
    fn bound(&self, e: &'p Expr, env: &Env<'p>) -> Level {
        crate::level::bound(&self.host.m.prog.ops, e, env)
    }

    /// Adds the conjunct `e` of PROPERTY `name`; `whole` when no conjunction or quantifier
    /// holds it
    fn conjunct(
        &mut self,
        name: &str,
        whole: bool,
        e: &'p Expr,
        env: &Env<'p>,
        depth: u32,
    ) -> R<()> {
        // TLC overflows its stack on a recursive definition here
        if depth > MAX_DEPTH {
            return Err(refuse(format!(
                "PROPERTY {name}: its definitions name each other more than {MAX_DEPTH} deep"
            )));
        }
        let level = self.bound(e, env);
        match e {
            Expr::And(xs) => {
                for x in xs {
                    self.conjunct(name, false, x, env, depth + 1)?;
                }
                return Ok(());
            }
            Expr::Quant(true, binds, body) if level == Level::Temporal => {
                let all = self.host.instances(binds, env)?;
                // TLC refuses the PROPERTY as a tautology where such a part leaves it TRUE, which
                // the compiled pipeline tells apart
                if all.is_empty() {
                    let what = if whole { "is" } else { "holds" };
                    return Err(refuse(format!(
                        "PROPERTY {name} {what} a \\A over an empty domain, which TLC may refuse \
                         as a tautology"
                    )));
                }
                for en in all {
                    self.conjunct(name, false, body, &en, depth + 1)?;
                }
                return Ok(());
            }
            _ if level == Level::Temporal => {
                if let Some((b, en)) = self.host.unfold(e, env)? {
                    return self.conjunct(name, whole, b, &en, depth + 1);
                }
            }
            _ => {}
        }
        // a state predicate, an invariant or an action property TLC checks as it searches,
        // reached through a quantifier or an operator's arguments, is left to the compiled
        // pipeline, which checks it among the others in TLC's order
        match level {
            Level::Constant | Level::State => Err(refuse(format!(
                "PROPERTY {name} has a state predicate inside a quantifier or an operator"
            ))),
            Level::Action => Err(refuse(format!(
                "PROPERTY {name} has an action-level conjunct; TLC takes [][A]_v or <><<A>>_v"
            ))),
            Level::Temporal => match e {
                Expr::Temporal(Temporal::Always, xs)
                    if xs.len() == 1
                        && (matches!(xs[0], Expr::SquareAct(..))
                            || self.bound(&xs[0], env) <= Level::State) =>
                {
                    Err(refuse(format!(
                        "PROPERTY {name} has a []P or [][A]_v inside a quantifier or an operator"
                    )))
                }
                _ => {
                    let f = Translator::new(&self.host, &mut self.atoms).formula(name, e, env)?;
                    self.temporal.push((name.to_string(), f));
                    Ok(())
                }
            },
        }
    }
}
