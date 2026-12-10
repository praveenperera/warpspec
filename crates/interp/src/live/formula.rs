//! The liveness checks of a program: each temporal PROPERTY conjunct and the SPECIFICATION's
//! fairness read as formulas over atoms, as the generator reads them (`gen/src/liveness.rs`)
//!
//! A conjunct's negation, in negation normal form, splits into its disjuncts, and each with
//! the fairness conjuncts that are neither WF nor SF becomes one check with its own tableau.
//! Atoms are numbered in the order the generator numbers them, state atoms apart from step
//! atoms, and atoms with a constant value fold away as the generator folds them, so each
//! tableau is the generator's, node for node

use std::collections::BTreeSet;

use warpspec_tableau::{Tableau, Tf, tableau_with};

use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Defer, Deferral, Effects, Env, LetFrom, Machine, let_frame, lookup, push,
};
use crate::ir::{Expr, Slot, Temporal};
use crate::load::{SymmetryLiveness, op_levels};
use crate::value::Value;

/// How a formula reads the behavior
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Level {
    /// A constant or state predicate
    State,
    /// It reads primed variables
    Action,
    /// It has a temporal operator
    Temporal,
}

/// What an atom tests
#[derive(Clone, Copy)]
pub(crate) enum AtomKind<'p> {
    /// A state predicate
    Pred(&'p Expr),
    /// `ENABLED <<act>>_sub` on a state
    Enabled { act: &'p Expr, sub: &'p Expr },
    /// The step `<<act>>_sub`
    Angle { act: &'p Expr, sub: &'p Expr },
    /// The step `[act]_sub`
    Square { act: &'p Expr, sub: &'p Expr },
}

/// An atom: what it tests, the frames it is evaluated in, and a name for a refusal
pub(crate) struct Atom<'p> {
    pub kind: AtomKind<'p>,
    pub env: Env<'p>,
    pub label: String,
}

/// One fairness constraint of the SPECIFICATION: strong or weak, its `ENABLED <<A>>_v` state
/// atom and its `<<A>>_v` step atom
#[derive(Clone, Copy, Debug)]
pub(crate) struct Fair {
    pub strong: bool,
    pub enabled: usize,
    pub step: usize,
}

/// One liveness check: a disjunct of a temporal conjunct's negation, with the fairness that
/// is neither WF nor SF
pub(crate) struct Check {
    /// The PROPERTY it is of
    pub property: String,
    pub tableau: Tableau,
    /// Whether TLC checks it without a tableau ([`Tf::tableau_free`]), over the graph's own
    /// nodes
    pub tableau_free: bool,
    /// State atoms read by this check's tableau (`f.tableau_atoms()`)
    pub tableau_atoms: Vec<usize>,
    /// Source-state atoms read by this check (non-tableau `checkState`)
    pub source_atoms: Vec<usize>,
    /// Step atoms read by this check (`checkAction`)
    pub step_atoms: Vec<usize>,
}

/// The liveness checks of a program, ready for the search to record its graph for
pub(crate) struct Plan<'p> {
    pub state: Vec<Atom<'p>>,
    pub step: Vec<Atom<'p>>,
    /// The state atoms the checks and the fairness read, split between [`Self::tableau_atoms`]
    /// (tested on initial states and newly discovered successors) and [`Self::source_atoms`]
    /// (tested when a state is expanded)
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
    /// The state atoms evaluated ONLY when a state is expanded (`OrderOfSolution.checkState`
    /// and fairness `ENABLED`), i.e. `used_state` minus `tableau_atoms`, matching TLC's
    /// `LiveCheck.addNextState` order
    pub source_atoms: Vec<usize>,
}

/// The refusal of PROPERTYs whose temporal conjuncts all fold to TRUE
fn tautology() -> Fault {
    refuse("PROPERTYs whose temporal formulas fold to TRUE, which TLC may refuse as a tautology")
}

/// How deep a formula's definitions may unfold, as TLC's stack allows
const MAX_DEPTH: u32 = 64;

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
        // constant domains and folded atoms are evaluated here, where no effect may run
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = Build::new(m).and_then(|b| b.plan());
        m.effects.set(was);
        let plan = r?;
        if let Some(p) = &plan {
            // over every state the checks are the spec's without SYMMETRY, which the search
            // makes once a search by orbits has given the counts and the safety verdicts;
            // over the orbits without a VIEW, only a check needing no tableau is, and only
            // the compiled pipeline checks that graph (with a VIEW, tier 0 checks TLC's
            // VIEW(min_orbit(s)) graph directly under `SymmetryLiveness::Orbits`)
            if prog.view.is_none()
                && prog.symmetry.is_some()
                && prog.symmetry_liveness == SymmetryLiveness::Orbits
                && p.tableau_props.is_empty()
            {
                return Err(refuse(
                    "temporal PROPERTIES under a SYMMETRY checked over its orbits, as TLC \
                     checks them, which the compiled pipeline does",
                ));
            }
            // under a VIEW the lasso is TLC's replay of each view's first successor, which
            // would run Next's effects again; it evaluates no CONSTRAINT or ACTION_CONSTRAINT,
            // so what they call is not run again
            if prog.view.is_some() && prog.live_runtime {
                return Err(refuse(
                    "temporal PROPERTIES under a VIEW in a spec that calls TLC's runtime \
                     operators",
                ));
            }
        }
        Ok(plan)
    }
}

struct Build<'m, 'p> {
    m: &'m Machine<'p>,
    levels: Vec<u8>,
    state: Vec<Atom<'p>>,
    step: Vec<Atom<'p>>,
    /// Each temporal conjunct's PROPERTY and formula
    temporal: Vec<(String, Tf)>,
    /// SPECIFICATION conjuncts that constrain behaviors as fairness does but are not WF or
    /// SF, such as `<>[][A]_v`, conjoined into every check
    assume: Vec<Tf>,
}

impl<'m, 'p> Build<'m, 'p> {
    fn new(m: &'m Machine<'p>) -> R<Self> {
        Ok(Build {
            m,
            levels: op_levels(&m.prog.ops),
            state: Vec::new(),
            step: Vec::new(),
            temporal: Vec::new(),
            assume: Vec::new(),
        })
    }

    fn plan(mut self) -> R<Option<Plan<'p>>> {
        let prog = self.m.prog;
        for part in &prog.temporal {
            if part.labeled {
                let f = self.tr(&part.property, &part.expr, &None, 0)?;
                self.temporal.push((part.property.clone(), f));
            } else {
                self.conjunct(&part.property, part.whole, &part.expr, &None, 0)?;
            }
        }
        // every temporal conjunct was a \A over no values, TRUE to TLC
        if self.temporal.is_empty() {
            return Err(tautology());
        }
        let mut fair = Vec::new();
        for f in &prog.fairness {
            self.fairness(f, &None, &mut fair, 0)?;
        }

        // atoms whose value is constant fold away, as the generator folds them
        let st: Vec<Result<usize, bool>> = (0..self.state.len())
            .map(|k| self.constant(&self.state[k]).map(|c| c.map_or(Ok(k), Err)))
            .collect::<R<_>>()?;
        let sp: Vec<Result<usize, bool>> = (0..self.step.len())
            .map(|k| self.constant(&self.step[k]).map(|c| c.map_or(Ok(k), Err)))
            .collect::<R<_>>()?;
        let st_pred: Vec<Result<usize, bool>> = (0..self.state.len())
            .map(|k| {
                if matches!(self.state[k].kind, AtomKind::Pred(_)) {
                    st[k]
                } else {
                    Ok(k)
                }
            })
            .collect();
        let sp_keep: Vec<Result<usize, bool>> = (0..self.step.len()).map(Ok).collect();
        for f in &self.assume {
            if f.fold(&st_pred, &sp_keep).has_illegal_step() {
                return Err(refuse(
                    "SPECIFICATION: temporal formulas containing actions must be of forms <>[]A or []<>A",
                ));
            }
        }
        let assume: Vec<Tf> = self.assume.iter().map(|f| f.fold(&st, &sp)).collect();
        let mut checks_tf = Vec::new();
        let mut raw_tableau_atoms = BTreeSet::new();
        for (name, f) in &self.temporal {
            let neg_unfolded = f.fold(&st_pred, &sp_keep).neg();
            if neg_unfolded.has_illegal_step() {
                return Err(refuse(format!(
                    "PROPERTY {name}: temporal formulas containing actions must be of forms <>[]A or []<>A"
                )));
            }
            let (mut raw_st, mut raw_sp, mut raw_tab) =
                (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
            f.atoms(&mut raw_st, &mut raw_sp);
            neg_unfolded.tableau_atoms(&mut raw_tab);
            raw_tableau_atoms.extend(&raw_tab);
            let neg = f.fold(&st, &sp).neg();
            for d in neg.disjuncts() {
                let mut all = assume.clone();
                all.push(d);
                checks_tf.push((
                    name.clone(),
                    Tf::and(all),
                    raw_st.clone(),
                    raw_sp.clone(),
                    raw_tab.clone(),
                ));
            }
        }
        // TLC folds less than this does, never through `[]`, `<>` or `~>`, so where this
        // folds every conjunct to TRUE TLC may refuse them as a tautology (exit 77) or check
        // them, which the compiled pipeline tells apart
        if checks_tf.is_empty() {
            return Err(tautology());
        }
        // TLC expands each SF into a 2-way disjunction in DNF using 32-bit int counts,
        // so >= 31 SF conjuncts overflow 2^31 > i32::MAX and TLC exits 255.
        if !checks_tf.is_empty() && fair.iter().filter(|f| f.strong).count() >= 31 {
            return Err(Fault::eval(
                "TLC cannot handle the temporal formula because it exceeds the maximum supported size in disjunctive normal form.",
            ));
        }
        let mut tableau_props: Vec<String> = Vec::new();
        for (name, f, ..) in &checks_tf {
            if !f.tableau_free() && !tableau_props.contains(name) {
                tableau_props.push(name.clone());
            }
        }
        let (mut used_st, mut used_sp) = (BTreeSet::new(), BTreeSet::new());
        let mut tableau_atoms = BTreeSet::new();
        for (_, f, ..) in &checks_tf {
            f.atoms(&mut used_st, &mut used_sp);
            f.tableau_atoms(&mut tableau_atoms);
        }
        for f in &fair {
            used_st.insert(f.enabled);
            used_sp.insert(f.step);
        }
        // a step or ENABLED over a constant subscript folds to the value it gives wherever it
        // computes, but TLC computes it on every state and step all the same, its action and
        // its subscript, so one that fails there (`[][Bad]_0`, `<<A>>_(1 \div 0)`) is TLC's
        // error; it is still evaluated, to decline the check where it fails
        let folded = |atoms: &[Atom<'p>], vals: &[Result<usize, bool>]| -> BTreeSet<usize> {
            (0..atoms.len())
                .filter(|&k| vals[k].is_err() && !matches!(atoms[k].kind, AtomKind::Pred(_)))
                .collect()
        };
        let folded_st = folded(&self.state, &st);
        let folded_sp = folded(&self.step, &sp);
        used_st.extend(&folded_st);
        used_sp.extend(&folded_sp);
        for &a in &raw_tableau_atoms {
            if folded_st.contains(&a) {
                tableau_atoms.insert(a);
            }
        }
        let mut checks = Vec::new();
        // the expansion grows with the formula's disjuncts, so it gives up at the run's
        // deadline as evaluation does, which the check reads as its limit
        let budget = self.m.budget();
        let mut tick = || budget.tick().map_err(|f| f.message().to_string());
        for (name, f, raw_st, raw_sp, raw_tab) in checks_tf {
            let mut c_st = BTreeSet::new();
            let mut c_sp = BTreeSet::new();
            let mut c_tab = BTreeSet::new();
            f.atoms(&mut c_st, &mut c_sp);
            f.tableau_atoms(&mut c_tab);
            // Keep folded non-predicate atoms (such as constant-subscript actions and ENABLED)
            // on this check so `admit_state` and `expanded_with_safety` never drop a fault TLC
            // raises evaluating them.
            for a in raw_tab {
                if folded_st.contains(&a) {
                    c_tab.insert(a);
                }
            }
            for a in raw_st {
                if folded_st.contains(&a) {
                    c_st.insert(a);
                }
            }
            for a in raw_sp {
                if folded_sp.contains(&a) {
                    c_sp.insert(a);
                }
            }
            let c_src: Vec<usize> = c_st
                .iter()
                .copied()
                .filter(|a| !c_tab.contains(a))
                .collect();
            let t =
                tableau_with(&f, &mut tick).map_err(|m| refuse(format!("PROPERTY {name}: {m}")))?;
            checks.push(Check {
                tableau_free: f.tableau_free(),
                property: name,
                tableau: t,
                tableau_atoms: c_tab.into_iter().collect(),
                source_atoms: c_src,
                step_atoms: c_sp.into_iter().collect(),
            });
        }
        if prog.view.is_some()
            && fair.is_empty()
            && checks.iter().any(|c| c.tableau.safety_sink.is_some())
        {
            return Err(refuse(
                "safety-temporal PROPERTIES under a VIEW, where TLC tests each concrete successor's tableau consistency and expands aliased views separately",
            ));
        }
        let used_state: Vec<usize> = used_st.into_iter().collect();
        let source_atoms: Vec<usize> = used_state
            .iter()
            .copied()
            .filter(|a| !tableau_atoms.contains(a))
            .collect();
        Ok(Some(Plan {
            state: self.state,
            step: self.step,
            used_step: used_sp.into_iter().collect(),
            fair,
            checks,
            tableau_props,
            tableau_atoms: tableau_atoms.into_iter().collect(),
            source_atoms,
        }))
    }

    /// The value of an atom that is the same on every state or step, as the generator folds
    /// it: a constant state predicate, and a step or ENABLED over a constant subscript, which
    /// never changes
    fn constant(&self, a: &Atom<'p>) -> R<Option<bool>> {
        let prog = self.m.prog;
        Ok(match a.kind {
            AtomKind::Pred(e) if prog.is_constant(e, &a.env) => {
                // a value that is no Boolean, or an error, is the atom's on every state
                match self.m.eval(e, &a.env, &Ctx::CONSTANT) {
                    Ok(Value::Bool(b)) => Some(b),
                    Ok(_) | Err(Fault::Eval(_) | Fault::Assert(_)) => None,
                    Err(u) => return Err(u),
                }
            }
            AtomKind::Pred(_) => None,
            AtomKind::Enabled { sub, .. } | AtomKind::Angle { sub, .. }
                if prog.is_constant(sub, &a.env) =>
            {
                Some(false)
            }
            AtomKind::Square { sub, .. } if prog.is_constant(sub, &a.env) => Some(true),
            AtomKind::Enabled { .. } | AtomKind::Angle { .. } | AtomKind::Square { .. } => None,
        })
    }

    fn state_atom(&mut self, kind: AtomKind<'p>, env: &Env<'p>, label: String) -> usize {
        self.state.push(Atom {
            kind,
            env: env.clone(),
            label,
        });
        self.state.len() - 1
    }

    fn step_atom(&mut self, kind: AtomKind<'p>, env: &Env<'p>, label: String) -> usize {
        self.step.push(Atom {
            kind,
            env: env.clone(),
            label,
        });
        self.step.len() - 1
    }

    /// The level of `e` in the frames `env`: an action reads primes, a temporal formula has a
    /// temporal operator, and ENABLED of an action is a state predicate
    fn level(&self, e: &'p Expr, env: &Env<'p>) -> Level {
        match self.lvl(e, env, 0, 0) {
            0 | 1 => Level::State,
            2 => Level::Action,
            _ => Level::Temporal,
        }
    }

    /// SANY's level of `e`, 0 to 3, `inner` frames deep inside the expression the walk began
    /// at, whose names bound outside it are read from `env`; an operator's level is the most
    /// of its own and its arguments', which is never below the level of the call
    fn lvl(&self, e: &'p Expr, env: &Env<'p>, inner: u32, fuel: u32) -> u8 {
        if fuel > 256 {
            // past any spec a person writes: taken as temporal, which the pass refuses
            return 3;
        }
        let f = fuel + 1;
        let kids = |xs: &'p [Expr], inner: u32| {
            xs.iter()
                .map(|x| self.lvl(x, env, inner, f))
                .max()
                .unwrap_or(0)
        };
        match e {
            Expr::Var(_) | Expr::Enabled(_) => 1,
            Expr::Primed(_) => 2,
            Expr::Prime(x) | Expr::Unchanged(x) => self.lvl(x, env, inner, f).max(2),
            Expr::SquareAct(..) | Expr::AngleAct(..) | Expr::Temporal(..) => 3,
            Expr::Call(id, args) => self.levels[*id as usize].max(kids(args, inner)),
            Expr::OpRef(id) => self.levels[*id as usize],
            Expr::Local(s) if s.depth >= inner => self.binding_level(env, outer(*s, inner), f),
            Expr::CallLocal(s, args) => {
                let own = if s.depth >= inner {
                    self.binding_level(env, outer(*s, inner), f)
                } else {
                    0
                };
                own.max(kids(args, inner))
            }
            Expr::Let(g, body) => {
                let defs = g
                    .defs
                    .iter()
                    .map(|d| {
                        let ps = u32::from(!d.params.is_empty());
                        self.lvl(&d.body, env, inner + 1 + ps, f)
                    })
                    .max()
                    .unwrap_or(0);
                defs.max(self.lvl(body, env, inner + 1, f))
            }
            Expr::Lambda(l) => self.lvl(&l.body, env, inner + 1, f),
            Expr::Quant(_, bs, body) | Expr::FuncCons(bs, body) | Expr::SetMap(body, bs) => bs
                .iter()
                .map(|b| self.lvl(&b.set, env, inner, f))
                .max()
                .unwrap_or(0)
                .max(self.lvl(body, env, inner + bs.len() as u32, f)),
            Expr::Choose(b, body) | Expr::SetFilter(b, body) => self
                .lvl(&b.set, env, inner, f)
                .max(self.lvl(body, env, inner + 1, f)),
            Expr::Except(g, ups) => {
                let mut l = self.lvl(g, env, inner, f);
                for (path, x) in ups {
                    for el in path {
                        if let crate::ir::PathEl::Idx(ix) = el {
                            l = l.max(kids(ix, inner));
                        }
                    }
                    l = l.max(self.lvl(x, env, inner + 1, f));
                }
                l
            }
            _ => {
                let mut l = 0;
                e.each_child(&mut |c| l = l.max(self.lvl(c, env, inner, f)));
                l
            }
        }
    }

    /// The level of what slot `s` of `env` is bound to
    fn binding_level(&self, env: &Env<'p>, s: Slot, fuel: u32) -> u8 {
        let (b, frame) = lookup(env, s);
        match b {
            Binding::Val(_) => 0,
            Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => self.lvl(x, tenv, 0, fuel),
            Binding::Let(d, ..) => {
                let ps = u32::from(!d.params.is_empty());
                self.lvl(&d.body, &Some(frame.clone()), ps, fuel)
            }
            Binding::Op(c) => self.closure_level(c, fuel),
        }
    }

    fn closure_level(&self, c: &Closure<'p>, fuel: u32) -> u8 {
        match c {
            Closure::Global(id) => self.levels[*id as usize],
            Closure::Lambda(l, lenv) => self.lvl(&l.body, lenv, 1, fuel),
            Closure::Let(d, frame) => {
                let ps = u32::from(!d.params.is_empty());
                self.lvl(&d.body, &Some(frame.clone()), ps, fuel)
            }
        }
    }

    /// The body a name or call in a temporal formula stands for, in the frames it is read in
    fn unfold(&self, e: &'p Expr, env: &Env<'p>) -> R<Option<(&'p Expr, Env<'p>)>> {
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

    /// The body of the operator `c` applied to `args`, with its parameters bound to them
    fn call(
        &self,
        c: Closure<'p>,
        args: &'p [Expr],
        env: &Env<'p>,
    ) -> R<Option<(&'p Expr, Env<'p>)>> {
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
        let level = self.level(e, env);
        match e {
            Expr::And(xs) => {
                for x in xs {
                    self.conjunct(name, false, x, env, depth + 1)?;
                }
                return Ok(());
            }
            Expr::Quant(true, binds, body) if level == Level::Temporal => {
                let all = self.instances(binds, env)?;
                if whole && all.is_empty() {
                    return Err(refuse(format!(
                        "PROPERTY {name} is a \\A over an empty domain, a tautology TLC refuses"
                    )));
                }
                for en in all {
                    self.conjunct(name, false, body, &en, depth + 1)?;
                }
                return Ok(());
            }
            _ if level == Level::Temporal => {
                if let Some((b, en)) = self.unfold(e, env)? {
                    return self.conjunct(name, whole, b, &en, depth + 1);
                }
            }
            _ => {}
        }
        // a state predicate, an invariant or an action property TLC checks as it searches,
        // reached through a quantifier or an operator's arguments, is left to the compiled
        // pipeline, which checks it among the others in TLC's order
        match level {
            Level::State => Err(refuse(format!(
                "PROPERTY {name} has a state predicate inside a quantifier or an operator"
            ))),
            Level::Action => Err(refuse(format!(
                "PROPERTY {name} has an action-level conjunct; TLC takes [][A]_v or <><<A>>_v"
            ))),
            Level::Temporal => match e {
                Expr::Temporal(Temporal::Always, xs)
                    if xs.len() == 1
                        && (matches!(xs[0], Expr::SquareAct(..))
                            || self.level(&xs[0], env) == Level::State) =>
                {
                    Err(refuse(format!(
                        "PROPERTY {name} has a []P or [][A]_v inside a quantifier or an operator"
                    )))
                }
                _ => {
                    let f = self.tr(name, e, env, depth)?;
                    self.temporal.push((name.to_string(), f));
                    Ok(())
                }
            },
        }
    }

    /// The atoms `ENABLED <<A>>_v` and `<<A>>_v`
    fn fair_atoms(
        &mut self,
        sub: &'p Expr,
        act: &'p Expr,
        env: &Env<'p>,
        label: &str,
    ) -> (usize, usize) {
        let en = self.state_atom(
            AtomKind::Enabled { act, sub },
            env,
            format!("{label}: ENABLED <<A>>_v"),
        );
        let st = self.step_atom(
            AtomKind::Angle { act, sub },
            env,
            format!("{label}: <<A>>_v"),
        );
        (en, st)
    }

    /// `e` as a temporal formula; anything outside the fragment the generator takes is refused
    fn tr(&mut self, name: &str, e: &'p Expr, env: &Env<'p>, depth: u32) -> R<Tf> {
        if depth > MAX_DEPTH {
            return Err(refuse(format!(
                "PROPERTY {name}: its definitions name each other more than {MAX_DEPTH} deep"
            )));
        }
        if let Expr::Enabled(x) = e
            && let Expr::AngleAct(act, sub) = &**x
        {
            let k = self.state_atom(
                AtomKind::Enabled { act, sub },
                env,
                format!("{name}: ENABLED <<A>>_v"),
            );
            return Ok(Tf::State(k, true));
        }
        match self.level(e, env) {
            Level::State => {
                // TLC builds an IF whose guard it computes on no state as the branch it picks,
                // whose value it folds where that is constant
                if let Expr::If(c, x, y) = e
                    && let Some(b) = self.guard(name, c, env)?
                {
                    return self.tr(name, if b { x } else { y }, env, depth + 1);
                }
                self.probe(name, e, env, depth)?;
                let n = self.state.len();
                let k = self.state_atom(
                    AtomKind::Pred(e),
                    env,
                    format!("{name}: state predicate {n}"),
                );
                return Ok(Tf::State(k, true));
            }
            Level::Action => {
                return Err(refuse(format!(
                    "PROPERTY {name}: an action where a temporal formula is expected"
                )));
            }
            Level::Temporal => {}
        }
        let d = depth + 1;
        Ok(match e {
            Expr::And(xs) => {
                let mut ys = Vec::new();
                for x in xs {
                    ys.push(self.tr(name, x, env, d)?);
                }
                Tf::and(ys)
            }
            Expr::Or(xs) => {
                let mut ys = Vec::new();
                for x in xs {
                    ys.push(self.tr(name, x, env, d)?);
                }
                Tf::or(ys)
            }
            Expr::Not(x) => self.tr(name, x, env, d)?.neg(),
            Expr::Implies(p, q) => {
                let p = self.tr(name, p, env, d)?;
                Tf::or(vec![p.neg(), self.tr(name, q, env, d)?])
            }
            Expr::Temporal(Temporal::Always, xs) if xs.len() == 1 => match &xs[0] {
                Expr::SquareAct(act, sub) => {
                    let k = self.step_atom(
                        AtomKind::Square { act, sub },
                        env,
                        format!("{name}: [A]_v"),
                    );
                    Tf::always(Tf::Step(k, true))
                }
                // []<><<A>>_v, the one form TLC takes <><<A>>_v in
                Expr::Temporal(Temporal::Eventually, ys) if ys.len() == 1 => match &ys[0] {
                    Expr::AngleAct(act, sub) => {
                        let k = self.step_atom(
                            AtomKind::Angle { act, sub },
                            env,
                            format!("{name}: <<A>>_v"),
                        );
                        Tf::always(Tf::eventually(Tf::Step(k, true)))
                    }
                    y => Tf::always(Tf::eventually(self.tr(name, y, env, d)?)),
                },
                x => Tf::always(self.tr(name, x, env, d)?),
            },
            Expr::Temporal(Temporal::Eventually, xs) if xs.len() == 1 => match &xs[0] {
                Expr::AngleAct(act, sub) => {
                    let k = self.step_atom(
                        AtomKind::Angle { act, sub },
                        env,
                        format!("{name}: <<A>>_v"),
                    );
                    Tf::eventually(Tf::Step(k, true))
                }
                x => Tf::eventually(self.tr(name, x, env, d)?),
            },
            // P ~> Q is [](P => <>Q)
            Expr::Temporal(Temporal::LeadsTo, xs) if xs.len() == 2 => {
                let p = self.tr(name, &xs[0], env, d)?;
                let q = self.tr(name, &xs[1], env, d)?;
                Tf::always(Tf::or(vec![p.neg(), Tf::eventually(q)]))
            }
            Expr::Temporal(kind @ (Temporal::Wf | Temporal::Sf), xs) if xs.len() == 2 => {
                let word = if *kind == Temporal::Wf { "WF" } else { "SF" };
                let (en, st) = self.fair_atoms(&xs[0], &xs[1], env, &format!("{name}: {word}"));
                let taken = Tf::always(Tf::eventually(Tf::Step(st, true)));
                // WF: []<>~EN \/ []<><<A>>_v; SF: <>[]~EN \/ []<><<A>>_v
                let off = if *kind == Temporal::Wf {
                    Tf::always(Tf::eventually(Tf::State(en, false)))
                } else {
                    Tf::eventually(Tf::always(Tf::State(en, false)))
                };
                Tf::or(vec![off, taken])
            }
            Expr::Quant(univ, binds, body) => {
                let mut ys = Vec::new();
                for en in self.instances(binds, env)? {
                    ys.push(self.tr(name, body, &en, d)?);
                }
                if *univ { Tf::and(ys) } else { Tf::or(ys) }
            }
            // IF c THEN F ELSE G, with c a state predicate read at the first position
            Expr::If(c, x, y) if self.level(c, env) == Level::State => {
                match self.guard(name, c, env)? {
                    Some(true) => self.tr(name, x, env, d)?,
                    Some(false) => self.tr(name, y, env, d)?,
                    None => {
                        let c = self.tr(name, c, env, d)?;
                        let (x, y) = (self.tr(name, x, env, d)?, self.tr(name, y, env, d)?);
                        Tf::or(vec![Tf::and(vec![c.clone(), x]), Tf::and(vec![c.neg(), y])])
                    }
                }
            }
            _ => match self.unfold(e, env)? {
                Some((b, en)) => self.tr(name, b, &en, d)?,
                None => {
                    return Err(refuse(format!(
                        "PROPERTY {name}: a temporal formula outside the fragment TLC checks"
                    )));
                }
            },
        })
    }

    /// Checks the state-level formula `e` of PROPERTY `name` as TLC builds it into its
    /// tableau (`Liveness.astToLive`): it evaluates each constant part it reaches through
    /// `/\`, `\/`, `~`, `=>`, IF and definitions, whatever the rest would short-circuit, and
    /// stops on one that fails or is no Boolean (exit 255). Those are refused here, as is any
    /// such part TLC may not reach, which the compiled pipeline tells apart
    fn probe(&self, name: &str, e: &'p Expr, env: &Env<'p>, depth: u32) -> R<()> {
        if depth > MAX_DEPTH {
            return Err(refuse(format!(
                "PROPERTY {name}: its definitions name each other more than {MAX_DEPTH} deep"
            )));
        }
        if self.m.prog.is_constant(e, env) {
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
            Expr::If(c, x, y) => match self.guard(name, c, env)? {
                Some(b) => self.probe(name, if b { x } else { y }, env, d),
                None => {
                    self.probe(name, c, env, d)?;
                    self.probe(name, x, env, d)?;
                    self.probe(name, y, env, d)
                }
            },
            // an ENABLED and a quantifier are atoms TLC builds without evaluating their parts
            Expr::Enabled(_) | Expr::Quant(..) => Ok(()),
            // SANY levels a LET by its body alone, so TLC takes one whose body is constant as
            // that constant, which this pass, levelling it by its definitions too, does not
            Expr::Let(..) => match self.unfold(e, env)? {
                Some((b, en)) if self.m.prog.is_constant(b, &en) => Err(refuse(format!(
                    "PROPERTY {name}: a LET whose body is constant but whose definitions are not, which TLC builds as its body's constant"
                ))),
                Some((b, en)) => self.probe(name, b, &en, d),
                None => Ok(()),
            },
            _ => match self.unfold(e, env)? {
                Some((b, en)) => self.probe(name, b, &en, d),
                None => Ok(()),
            },
        }
    }

    /// The value of the IF guard `c` of PROPERTY `name` as TLC computes it on no state, which
    /// short-circuits as evaluation does, so `TRUE \/ x = 0` is TRUE: None where it reads a
    /// variable, and refused where it fails or is no Boolean without reading one, which TLC
    /// stops on as it builds the tableau
    fn guard(&self, name: &str, c: &'p Expr, env: &Env<'p>) -> R<Option<bool>> {
        let m = self.m;
        let (was, read) = (
            m.effects.replace(Effects::Deferred(Deferral::Liveness)),
            m.read_stateless.replace(false),
        );
        let r = m.eval(c, env, &Ctx::CONSTANT);
        m.effects.set(was);
        if m.read_stateless.replace(read) {
            return Ok(None);
        }
        match r {
            Ok(Value::Bool(b)) => Ok(Some(b)),
            Ok(v) => Err(refuse(format!(
                "PROPERTY {name} has an IF guard that is a {}, no Boolean, which TLC stops on as it builds the tableau",
                v.describe()
            ))),
            Err(f) => Err(refuse(format!(
                "PROPERTY {name} has an IF guard TLC computes on no state as it builds the tableau, which fails: {}",
                f.message()
            ))),
        }
    }

    /// The value of the constant part `e` of PROPERTY `name`, which TLC computes as it builds
    /// the tableau, with no effect allowed; one that fails or is no Boolean is refused
    fn constant_part(&self, name: &str, e: &'p Expr, env: &Env<'p>) -> R<bool> {
        let m = self.m;
        let was = m.effects.replace(Effects::Deferred(Deferral::Liveness));
        let r = m.eval(e, env, &Ctx::CONSTANT);
        m.effects.set(was);
        match r {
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

    /// Adds the SPECIFICATION's fairness or extra temporal conjunct `e`
    fn fairness(&mut self, e: &'p Expr, env: &Env<'p>, out: &mut Vec<Fair>, depth: u32) -> R<()> {
        if depth > MAX_DEPTH {
            return Err(refuse(format!(
                "a SPECIFICATION whose definitions name each other more than {MAX_DEPTH} deep"
            )));
        }
        match e {
            Expr::And(xs) => xs
                .iter()
                .try_for_each(|x| self.fairness(x, env, out, depth + 1)),
            Expr::Quant(true, binds, body) => {
                for en in self.instances(binds, env)? {
                    self.fairness(body, &en, out, depth + 1)?;
                }
                Ok(())
            }
            Expr::Implies(p, q) if self.m.prog.is_constant(p, env) => {
                if self.constant_part("SPECIFICATION", p, env)? {
                    self.fairness(q, env, out, depth + 1)?;
                }
                Ok(())
            }
            Expr::If(c, x, y) if self.m.prog.is_constant(c, env) => {
                let branch = if self.constant_part("SPECIFICATION", c, env)? {
                    x
                } else {
                    y
                };
                self.fairness(branch, env, out, depth + 1)
            }
            Expr::Temporal(kind @ (Temporal::Wf | Temporal::Sf), xs) if xs.len() == 2 => {
                let strong = *kind == Temporal::Sf;
                let label = format!(
                    "fairness {} ({})",
                    out.len(),
                    if strong { "SF" } else { "WF" }
                );
                let (enabled, step) = self.fair_atoms(&xs[0], &xs[1], env, &label);
                out.push(Fair {
                    strong,
                    enabled,
                    step,
                });
                Ok(())
            }
            _ => match self.unfold(e, env)? {
                Some((b, en)) => self.fairness(b, &en, out, depth + 1),
                None => {
                    // any other temporal conjunct is an assumption each check carries
                    let f = self.tr("SPECIFICATION", e, env, depth)?;
                    self.assume.push(f);
                    Ok(())
                }
            },
        }
    }
}

/// Slot `s` of an expression `inner` frames deep, as a slot of the frames outside it
fn outer(s: Slot, inner: u32) -> Slot {
    Slot {
        depth: s.depth - inner,
        idx: s.idx,
    }
}
