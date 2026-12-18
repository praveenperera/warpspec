//! Liveness: the SPECIFICATION's fairness and the cfg's temporal PROPERTIES, lowered for the
//! host's second pass over the explored state graph
//!
//! Each PROPERTY splits into conjuncts as TLC splits it: a state predicate is checked on the
//! initial states, `[]P` for a state predicate P is an invariant, `[][A]_v` is checked on every
//! step, and the rest is temporal. A temporal conjunct is negated into negation normal form, and
//! each disjunct of the negation becomes one check with its own tableau, a generalized Büchi
//! automaton built as in Gerth, Peled, Vardi and Wolper (1995). The host searches the product of
//! each tableau with the state graph for a cycle that is accepting and fair under the
//! SPECIFICATION's `WF_v(A)` and `SF_v(A)`; one is a behavior that violates the property.
//!
//! Atoms are state predicates over `s` and step predicates over a step `s -> t`. A step atom is
//! staged by enumerating its action from `s` with every primed variable already bound to `t`'s
//! value, so each assignment becomes a test of `t`. `WF_v(A)` and `SF_v(A)` each take the state
//! atom `ENABLED <<A>>_v` and the step atom `<<A>>_v`

use crate::stage::Raise;
use crate::stage::Root;
use crate::stage::{Bind, Cx, Env, Gen, Kind, V, lookup, witness_groups};
use crate::univ::{R, Value};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use warpspec_lir::ir::BinOp;
use warpspec_sema::MAX_SPLIT_DEPTH;
use warpspec_sema::level::LevelSemantics;
use warpspec_sema::liveness::{self, Property, PropertyScope, Setup, always_name};
use warpspec_syntax::lower::{Ast, Bound};
use warpspec_tableau::frontend::{
    self, Atoms, ConstValue, HostAtoms, PlanInput, PropertyHost, Shape, Translator,
};
use warpspec_tableau::tlc_schedule::Compound;
use warpspec_trace::gen_meta::UnderSymmetry;
use warpspec_value::ArithmeticFault;

pub use warpspec_tableau::frontend::TableauError;
pub use warpspec_tableau::tlc_schedule::{Fair, Solution};
pub use warpspec_tableau::{Tableau, Tf};

/// The error of a constant part that is the value `v`, no Boolean, written as `a`
fn not_boolean(g: &Gen<'_>, a: &Ast, v: &Value) -> TableauError {
    TableauError::NotBoolean(match a {
        Ast::Num(n) => n.to_string(),
        _ => g.expr_loc(a).unwrap_or_else(|| v.to_string()),
    })
}

/// An evaluation error the generator raised, as TLC reports it building the tableau
fn eval_error(m: crate::univ::Fault) -> TableauError {
    if matches!(
        m,
        crate::univ::Fault::Arithmetic(ArithmeticFault::DivisionByZero, _)
    ) {
        TableauError::DivisionByZero
    } else {
        TableauError::Eval(m.to_string())
    }
}

/// Refusal text when a constant part of a temporal formula invokes an effectful or TLC runtime
/// operator that cannot run during speculative or liveness setup evaluation
const CONST_EFFECT_REFUSAL: &str =
    "a constant part of it runs TLC's TLCGet, TLCSet, Print, PrintT, or an effectful operator";

/// Result of purely probing a constant-level liveness expression without running side effects
enum PureConst {
    /// Evaluated cleanly to a constant Boolean
    Bool(bool),
    /// Evaluated cleanly to a non-Boolean constant (TLC's `TLC_EXPECTED_VALUE`)
    NotBool(Value),
    /// Raised a TLC evaluation error (a fault or a constant-false error check)
    EvalError(TableauError),
    /// Reaches an effectful or TLC runtime operator (`reaches_rt_ops`, `pure_probe` runtime hit,
    /// or `crate::univ::Fault::EffectRequired`)
    Effect,
    /// Did not fold to a clean constant value (residual checks/stmts, runtime value, or other
    /// generator refusal)
    NonConstant(R<V>),
}

/// Evaluates constant-level expression `a` in `env` inside a pure probe so speculative or
/// liveness-setup evaluation never runs `Print`, `PrintT`, `TLCSet`, `IOExec`, or other effects
fn eval_pure_const<'a>(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> PureConst {
    if g.reaches_rt_ops(a, env) {
        return PureConst::Effect;
    }
    let mut cx = Cx::default();
    let (v, runs) = g.pure_probe(|p| p.ev(&mut cx, env, a));
    if runs || matches!(&v, Err(crate::univ::Fault::EffectRequired)) {
        return PureConst::Effect;
    }
    if let Err(m) = &v
        && m.is_tlc_error()
    {
        return PureConst::EvalError(eval_error(m.clone()));
    }
    // a constant's guards fold away, so an error check that is simply false, such as
    // `Assert(FALSE, msg)`'s, is one TLC raises evaluating it
    if let Err(m) = raised(&cx) {
        return PureConst::EvalError(eval_error(m));
    }
    let clean = cx.checks.is_empty() && cx.stmts.is_empty();
    match v {
        Ok(V::C(Value::Bool(b))) if clean => PureConst::Bool(b),
        Ok(V::C(c)) if clean => PureConst::NotBool(c),
        other => PureConst::NonConstant(other),
    }
}

/// Why [`Live::tlc_live`] stopped classifying a temporal formula
enum TlcLiveStop {
    /// TLC itself fails building the tableau (exit 255)
    Tableau(TableauError),
    /// A constant part or IF guard cannot be probed purely without running effects, so
    /// classification must not fold, infer tautology, or emit `ActionForm`
    Refused(&'static str),
}

/// What building the tableau gives, or why classification stopped
type TR<T> = Result<T, TlcLiveStop>;

/// The generator's view of a formula for the shared property front end ([`frontend`]): its
/// lowered syntax under its staging scope
pub(crate) struct GenHost<'g, 'a> {
    g: &'g Gen<'a>,
    /// The bodies of the LET definitions met so far, which a name the scope binds lazily
    /// stands for as a definition, not as an argument ([`Shape::Param`])
    lets: RefCell<HashSet<usize>>,
}

impl<'g, 'a> GenHost<'g, 'a> {
    /// A view knowing the LET definitions whose bodies are `lets`
    pub(crate) fn new(g: &'g Gen<'a>, lets: impl IntoIterator<Item = *const Ast>) -> Self {
        GenHost {
            g,
            lets: RefCell::new(lets.into_iter().map(|b| b as usize).collect()),
        }
    }
}

/// Summary of one argument passed to a recursive temporal operator in `TLCState.Empty`,
/// used to detect provably non-terminating cycles during tableau construction
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum GenArgKey {
    /// Argument evaluates cleanly on `TLCState.Empty` without reading state variables
    Const(Value),
    /// Argument reads a state variable on `TLCState.Empty`, indistinguishable across calls
    /// of the same TLC level bound
    State(warpspec_sema::level::Level),
}

/// Key identifying a recursive operator call on the active `Liveness.astToLive` stack
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct GenCallKey {
    body_ptr: usize,
    scope_id: usize,
    args: Vec<GenArgKey>,
}

/// Computes a cycle-detection key for a temporal-level recursive operator call `e` in `env`
fn gen_recursive_call_key<'a>(g: &Gen<'a>, e: &'a Ast, env: &Env<'a>) -> Option<GenCallKey> {
    let Ast::Apply(n, args) = e else {
        return None;
    };
    let Some(Bind::Op(params, op_arity, body, def_env)) = g.op_named(env, n) else {
        return None;
    };
    if !g.is_declared_recursive(env, n)
        || params.len() != args.len()
        || op_arity.is_some_and(|a| a.iter().any(|&k| k > 0))
        || crate::level::Levels(g).bound(e, env) != warpspec_sema::level::Level::Temporal
    {
        return None;
    }
    let mut keys = Vec::with_capacity(args.len());
    for arg in args {
        if g.reaches_rt_ops(arg, env) {
            return None;
        }
        let (reads, searches) = (g.state_reads.get(), g.enabled_staged.get());
        let mut cx = Cx::default();
        let (r, _) = g.pure_probe(|p| p.ev(&mut cx, env, arg));
        let read_state = g.state_reads.get() != reads;
        if g.enabled_staged.get() != searches {
            return None;
        }
        let clean = cx.checks.is_empty() && cx.stmts.is_empty();
        if !read_state && clean {
            let Ok(V::C(cv)) = r else {
                return None;
            };
            keys.push(GenArgKey::Const(cv));
        } else if read_state && raised(&cx).is_ok() {
            keys.push(GenArgKey::State(crate::level::Levels(g).bound(arg, env)));
        } else {
            return None;
        }
    }
    Some(GenCallKey {
        body_ptr: body as *const Ast as usize,
        scope_id: crate::stage::op_scope_id(body, &def_env) as usize,
        args: keys,
    })
}

impl<'a> PropertyHost<'a> for GenHost<'_, 'a> {
    type Node = Ast;
    type Binds = [Bound];
    type Env = Env<'a>;
    type Error = crate::univ::Fault;
    type CallKey = GenCallKey;

    fn shape(&self, e: &'a Ast, env: &Env<'a>) -> Shape<'a, Ast, [Bound]> {
        match e {
            Ast::Label(x) => Shape::Label(x),
            Ast::And(xs) => Shape::And(xs),
            Ast::Or(xs) => Shape::Or(xs),
            Ast::Not(x) => Shape::Not(x),
            Ast::Bin("=>", p, q) => Shape::Implies(p, q),
            Ast::If(c, x, y) => Shape::If(c, x, y),
            Ast::Quant(univ, bounds, body) => Shape::Quant(*univ, bounds, body),
            Ast::Temporal("[]", xs) if xs.len() == 1 => Shape::Always(&xs[0]),
            Ast::Temporal("<>", xs) if xs.len() == 1 => Shape::Eventually(&xs[0]),
            Ast::Temporal("~>", xs) if xs.len() == 2 => Shape::LeadsTo(&xs[0], &xs[1]),
            Ast::Temporal(kind @ ("WF" | "SF"), xs) if xs.len() == 2 => Shape::Fair {
                strong: *kind == "SF",
                sub: &xs[0],
                act: &xs[1],
            },
            Ast::Temporal("ENABLED", xs) if xs.len() == 1 => Shape::Enabled(&xs[0]),
            Ast::Temporal("<<>>_", xs) if xs.len() == 2 => Shape::Angle {
                act: &xs[0],
                sub: &xs[1],
            },
            Ast::BoxAction(act, sub) => Shape::Square { act, sub },
            Ast::Let(defs, _) => {
                let bodies = defs.iter().filter(|d| d.params.is_empty());
                self.lets
                    .borrow_mut()
                    .extend(bodies.map(|d| &d.body as *const Ast as usize));
                Shape::Let
            }
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(b, ..))
                    if !self.lets.borrow().contains(&(*b as *const Ast as usize)) =>
                {
                    Shape::Param
                }
                Some(Bind::Lazy(..) | Bind::Op(..)) => Shape::Local(&[]),
                _ => Shape::Other,
            },
            Ast::Apply(n, xs) if matches!(lookup(env, n), Some(Bind::Lazy(..) | Bind::Op(..))) => {
                Shape::Local(xs)
            }
            _ => Shape::Other,
        }
    }

    fn level(&self, e: &'a Ast, env: &Env<'a>, sem: LevelSemantics) -> warpspec_sema::level::Level {
        crate::level::Levels(self.g).of(e, env, sem)
    }

    fn unfold(&self, e: &'a Ast, env: &Env<'a>) -> R<Option<(&'a Ast, Env<'a>)>> {
        Live::unfold(self.g, e, env)
    }

    fn instances(&self, binds: &'a [Bound], env: &Env<'a>) -> R<Vec<Env<'a>>> {
        Live::instances(self.g, env, binds)
    }

    fn eval_constant(&self, e: &'a Ast, env: &Env<'a>) -> ConstValue {
        match eval_pure_const(self.g, e, env) {
            PureConst::Bool(b) => ConstValue::Bool(b),
            PureConst::NotBool(v) => ConstValue::Raised(not_boolean(self.g, e, &v)),
            PureConst::EvalError(err) => ConstValue::Raised(err),
            PureConst::Effect => ConstValue::Refused(CONST_EFFECT_REFUSAL.to_string()),
            PureConst::NonConstant(_) => ConstValue::Unknown,
        }
    }

    fn guard(&self, c: &'a Ast, env: &Env<'a>) -> R<Option<bool>> {
        match TlcGuard::of(self.g, c, env) {
            TlcGuard::Picks(b) => Ok(Some(b)),
            TlcGuard::Both => Ok(None),
            TlcGuard::Refused(why) => Err(why.to_string().into()),
        }
    }

    fn scope_id(&self, env: &Env<'a>) -> usize {
        crate::stage::frame_id(env) as usize
    }

    fn refuse(&self, why: String) -> Self::Error {
        why.into()
    }

    fn tableau_error(&self, name: &str, error: TableauError) -> Self::Error {
        crate::univ::Fault::eval(format!("PROPERTY {name}: {error}"))
    }

    fn recursive_call_key(&self, e: &'a Ast, env: &Env<'a>) -> Option<GenCallKey> {
        gen_recursive_call_key(self.g, e, env)
    }
}

/// Where a conjunct of a PROPERTY sits
#[derive(Clone)]
struct Site<'a> {
    scope: PropertyScope<'a>,
    /// The name TLC reports a check this conjunct becomes by, the one
    /// `SpecProcessor.processConfigProps` threads down: the PROPERTY's own name, then where
    /// each conjunct or `\A` body it enters is written, or the name of each definition or
    /// operator it unfolds
    by: String,
    /// How many conjunctions, quantifiers and names deep it is
    depth: u32,
}

impl<'a> Site<'a> {
    /// The conjunct or `\A` body `a` of the conjunct sitting here, named where it is written
    fn below(&self, g: &Gen<'_>, property: &str, a: &Ast) -> R<Site<'a>> {
        Ok(Site {
            scope: self.scope,
            by: conjunct_name(g, property, a)?,
            depth: self.depth + 1,
        })
    }
}

/// The name TLC gives the conjunct or `\A` body `a` of PROPERTY `property`, SANY's
/// `toString` of it: where it is written, `line a, col b to line c, col d of module M`
pub fn conjunct_name(g: &Gen<'_>, property: &str, a: &Ast) -> R<String> {
    g.expr_loc(a).ok_or_else(|| {
        format!(
            "PROPERTY {property}: one of its conjuncts has no source location, which TLC names \
             a violation of it by"
        )
        .into()
    })
}

/// How a formula reads the behavior, as the tableau sorts it: a level with a constant taken
/// as a state predicate
pub(crate) use warpspec_tableau::frontend::LiveLevel as Level;

/// What an atom tests
pub type AtomKind<'a> = warpspec_tableau::frontend::AtomKind<&'a Ast>;

/// An atom: a state predicate or an action, the scope it is evaluated in, and what it tests
pub type Atom<'a> = warpspec_tableau::frontend::Atom<&'a Ast, Env<'a>>;

/// A conjunct of a PROPERTY TLC refuses as it reads the cfg
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refused {
    /// A zero-argument name, or the Boolean, whose value is FALSE ("The spec is trivially
    /// false because D is false")
    False(String),
    /// A zero-argument name whose value is no Boolean, with that value
    Equals(String, String),
    /// A bounded `\A` over no values, which TLC refuses as a tautology
    EmptyForall,
    /// A domain raised an exception not caught by SpecProcessor
    Domain(TableauError),
}

/// The cfg's PROPERTIES split into their kinds, and the SPECIFICATION's fairness, before the
/// state layout exists
#[derive(Default)]
pub struct Live<'a> {
    pub state: Vec<Atom<'a>>,
    pub step: Vec<Atom<'a>>,
    /// `[]P` conjuncts, checked as invariants: the name TLC reports P's violation by, P and
    /// its scope
    pub invs: Vec<(String, &'a Ast, Env<'a>)>,
    /// state predicates checked on the initial states: the property's name and the atom
    pub inits: Vec<(String, usize)>,
    /// `[][A]_v` conjuncts checked on every step: the property's name and the atom
    pub actions: Vec<(String, usize)>,
    /// temporal conjuncts, in cfg order
    pub temporal: Vec<Temporal<'a>>,
    /// How many temporal conjuncts TLC builds its tableau for, and how many of them it
    /// simplifies to TRUE ([`Live::tlc_live`])
    pub tlc_temporal: usize,
    pub tlc_true: usize,
    /// A PROPERTY TLC refuses as a tautology as it reads the cfg: a `\A` over an empty domain
    pub empty_forall: bool,
    /// The first PROPERTY whose tableau TLC fails to build, as a constant part of it fails to
    /// evaluate or is no Boolean, with TLC's error (its exit 255)
    pub tlc_error: Option<(String, TableauError)>,
    /// Only finds what TLC makes of the PROPERTYs as it builds the tableau, translating none
    pub classify: bool,
    /// the SPECIFICATION's fairness conjuncts, lowered only when a temporal conjunct needs them
    pub fair_src: Vec<crate::act::Scoped<'a>>,
    /// Which conjuncts the PROPERTIES are split into
    split: Split,
    /// The bodies of the LET definitions a property's conjuncts were unfolded through, which
    /// TLC names a conjunct by as it does a module's definitions, unlike an argument bound to
    /// an operator's parameter
    pub let_defs: HashSet<*const Ast>,
}

/// A temporal PROPERTY conjunct
pub struct Temporal<'a> {
    /// The property's name
    pub name: String,
    pub f: Tf,
    /// The conjunct as TLC's liveness setup translates it, and its scope
    pub src: &'a Ast,
    pub env: Env<'a>,
}

/// Why TLC's liveness setup stops before any state, or why the generator cannot tell whether
/// it does
#[derive(Debug, PartialEq, Eq)]
pub enum SetupStop {
    /// Evaluating a constant part of the temporal formula `property` names raises TLC's
    /// `error`, or gives a value that is no Boolean: the same stop as one the tableau's
    /// translation meets (`Rejected::Temporal`)
    Raises {
        property: String,
        error: TableauError,
    },
    /// The generator cannot evaluate a constant part TLC evaluates there
    Unsupported(String),
}

/// Which conjuncts of a PROPERTY [`Live`] keeps
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Split {
    /// Every conjunct, each checked as TLC checks it
    #[default]
    All,
    /// Only `[]P` for a state predicate P, checked as an invariant, as `--skip-liveness`
    /// checks a PROPERTY: initial, action and temporal conjuncts are left unchecked rather
    /// than refused, so a refusal of one never drops the invariants of the others
    SafetyOnly,
}

/// A step atom's statements over `s` and `t`, its value, and its checks, each with the kind of
/// error its failure raises
pub type AtomChecks = Vec<(crate::stage::Root, Kind)>;
pub type StepAtom = (Vec<crate::stage::Stmt>, crate::stage::Root, AtomChecks);

/// A state atom over `LiveCode::state_stmts`: its value, and the checks that must hold for it
/// to be defined, each with the kind of failure it stands for, in the order it evaluates them
pub type StateAtom = (crate::stage::Root, AtomChecks);

/// The lowered liveness section of a model
#[derive(Default)]
pub struct LiveCode {
    /// statements shared by the state atoms, over `s`
    pub state_stmts: Vec<crate::stage::Stmt>,
    /// each state atom
    pub state: Vec<StateAtom>,
    /// each step atom
    pub step: Vec<StepAtom>,
    /// ENABLED guards for weak fairness steps in the plan's numbering
    pub step_guards: Vec<Option<usize>>,
    /// labels of the state atoms, then the step atoms
    pub names: Vec<String>,
    pub fair: Vec<Fair>,
    /// Whether TLC's liveness checker evaluates an action again for an atom, so its effects
    /// run again: a step atom, a fairness condition, or an `ENABLED` a state atom searches
    pub reevaluates_actions: bool,
    pub inits: Vec<(String, usize)>,
    pub actions: Vec<(String, usize)>,
    /// each check's property name and tableau
    pub checks: Vec<(String, Tableau)>,
    /// the state atoms TLC's tableaux read (`Tf::tableau_atoms`), in order
    pub tableau_atoms: Vec<usize>,
    /// for each state atom, whether only initial-state conjuncts read it, so it is evaluated
    /// on the initial states alone, as TLC evaluates them
    pub init_only: Vec<bool>,
    /// TLC's liveness solutions (`OrderOfSolution[]`), in evaluation order, giving each
    /// solution's `checkAction` atoms, `checkState` atoms, and ordered particle-tableau
    /// predicates so errors are raised only when TLC's walk reaches them and in TLC's order
    pub solutions: Vec<Solution>,
    /// for each step atom, whether it is a PROPERTY's `[][A]_v` conjunct, which TLC evaluates
    /// on generated transitions only, never on the stuttering steps behaviors add
    pub real_only: Vec<bool>,
    /// The first atom whose formula runs TLC's `Print`, `PrintT` or `TLCSet`: TLC runs them
    /// each time its liveness checker evaluates the atom, in an order the pass does not keep,
    /// so the model is refused rather than run without them
    pub effectful: Option<String>,
    /// The temporal checks of a cfg with a SYMMETRY, which the host checks over every state or,
    /// asked to, over the orbits as TLC does; None without a SYMMETRY or a temporal check
    pub under_symmetry: Option<UnderSymmetry>,
}

impl LiveCode {
    /// Whether the model needs the liveness pass at all
    pub fn on(&self) -> bool {
        !(self.inits.is_empty() && self.actions.is_empty() && self.checks.is_empty())
    }
}

/// The prefix of an error that TLC raises too, reading the cfg: its exit 151
pub const CONFIG_ERROR: &str = "TLC rejects the cfg: ";

fn leak(a: Ast) -> &'static Ast {
    // the generator runs once per model, so leaking a built formula is free
    Box::leak(Box::new(a))
}

/// What `action` stages A as
#[derive(Clone, Copy, PartialEq)]
enum Form {
    /// `ENABLED <<A>>_v` over a state: A searched from it, v compared last
    Enabled,
    /// `<<A>>_v` on a step: v compared first, and A evaluated only where v changes
    /// (LNAction.eval with its subscript)
    Angle,
    /// `[A]_v` on a step, inside a temporal formula or as a PROPERTY's `[][A]_v` conjunct: A
    /// evaluated first, and v compared only where A is false (Tool.eval, OPCODE_sa)
    Square,
}

/// The most branches a liveness step's action is walked into before refusing fallback
const STEP_BRANCHES: usize = 4096;
/// The most staged statements held across branches of a liveness step's action fallback walk
const STEP_BRANCH_STMTS: usize = 200_000;

/// Stages the PROPERTY's `[][A]_v` conjunct `at` on the step to the successor whose values
/// `base` assigns, as TLC checks it on each transition it generates, a pruned one included;
/// its statements go to `out` (`seen` holds those already there), and it returns the value and
/// the checks that must hold for it to be defined
pub fn implied_step<'a>(
    g: &Gen<'a>,
    at: &Atom<'a>,
    base: Cx,
    out: &mut Cx,
    seen: &mut std::collections::HashSet<crate::stage::Stmt>,
) -> R<(Root, Vec<(Root, Kind)>)> {
    match at.kind {
        AtomKind::Implied { sub: v, .. } => action(g, at, v, base, Form::Square, out, seen),
        _ => Err(format!("{}: not a [][A]_v conjunct", at.label).into()),
    }
}

/// Stages the atom's action A as `form` over the branches A takes from `base`; its statements
/// go to `out` (`seen` holds those already there), and it returns the value and the checks
/// that must hold for it to be defined, each with the kind of error its failure raises. A
/// branch's checks apply only where no earlier branch witnessed A, as TLC's search stops at
/// the first witness
fn action<'a>(
    g: &Gen<'a>,
    at: &Atom<'a>,
    v: &'a Ast,
    base: Cx,
    form: Form,
    out: &mut Cx,
    seen: &mut std::collections::HashSet<crate::stage::Stmt>,
) -> R<(Root, Vec<(Root, Kind)>)> {
    let unch = leak(Ast::Unchanged(Box::new(v.clone())));
    let merge = |out: &mut Cx,
                 seen: &mut std::collections::HashSet<crate::stage::Stmt>,
                 stmts: &[crate::stage::Stmt]| {
        for st in stmts {
            if seen.insert(st.clone()) {
                out.stmts.push(st.clone());
            }
        }
    };
    let mut oks = Vec::new();
    let step = form != Form::Enabled;
    let mut step_ev_err = None;
    if step {
        // On a step every primed variable holds the successor's value, so TLC evaluates
        // `<<A>>_v` and `[A]_v` as one Boolean left-to-right (LNAction.eval, Tool.isValid),
        // stopping at the first conjunct, disjunct, or `\E` witness that decides it. Keep
        // `no_merge = true` so checks never merge or reorder across disjuncts or repeated calls.
        let staged = (|| -> R<(V, Cx)> {
            let mut b = base.clone();
            b.no_merge = true;
            let v = if form == Form::Angle {
                // TLC compares v first, so an unchanged v makes <<A>>_v false without evaluating A
                let same = match g.ev(&mut b, &at.env, unch) {
                    Ok(sv) => Some(sv),
                    Err(m) if m.is_tlc_error() => {
                        g.check(
                            &mut b,
                            false.into(),
                            crate::stage::eval_error_check_kind(&m),
                        );
                        None
                    }
                    Err(m) => return Err(m),
                };
                match same {
                    None => V::C(Value::Bool(false)),
                    Some(sv) => {
                        let moved = g.not(&mut b, sv)?;
                        if matches!(moved, V::C(Value::Bool(false))) {
                            V::C(Value::Bool(false))
                        } else {
                            let av = match g.reached_with(&mut b, &moved, true, |b| {
                                let av = g.ev(b, &at.env, at.ast)?;
                                g.expect_bool(b, av)
                            }) {
                                Ok(Some(av)) => av,
                                Ok(None) => V::C(Value::Bool(false)),
                                Err(m) if m.is_tlc_error() => {
                                    g.check(
                                        &mut b,
                                        false.into(),
                                        crate::stage::eval_error_check_kind(&m),
                                    );
                                    V::C(Value::Bool(false))
                                }
                                Err(m) => return Err(m),
                            };
                            g.and(&mut b, moved, av)?
                        }
                    }
                }
            } else {
                // Form::Square: evaluate A first, then UNCHANGED v only where A is false
                let av = match g
                    .ev(&mut b, &at.env, at.ast)
                    .and_then(|v| g.expect_bool(&mut b, v))
                {
                    Ok(av) => Some(av),
                    Err(m) if m.is_tlc_error() => {
                        g.check(
                            &mut b,
                            false.into(),
                            crate::stage::eval_error_check_kind(&m),
                        );
                        None
                    }
                    Err(m) => return Err(m),
                };
                match av {
                    None => V::C(Value::Bool(false)),
                    Some(av) if matches!(av, V::C(Value::Bool(true))) => av,
                    Some(av) => {
                        let same =
                            match g.reached_with(&mut b, &av, false, |b| g.ev(b, &at.env, unch)) {
                                Ok(Some(sv)) => sv,
                                Ok(None) => V::C(Value::Bool(false)),
                                Err(m) if m.is_tlc_error() => {
                                    g.check(
                                        &mut b,
                                        false.into(),
                                        crate::stage::eval_error_check_kind(&m),
                                    );
                                    V::C(Value::Bool(false))
                                }
                                Err(m) => return Err(m),
                            };
                        g.or(&mut b, av, same)?
                    }
                }
            };
            Ok((v, b))
        })();
        match staged {
            Ok((v, b)) => {
                merge(out, seen, &b.stmts);
                oks.extend(
                    b.checks
                        .iter()
                        .filter(|(ok, k)| *k != Kind::Constrained && ok != "true")
                        .map(|(ok, k)| (Root::from(ok), *k)),
                );
                return Ok((code(v)?, oks));
            }
            // Fall back to branch enumeration only when Boolean staging hits a non-eval limit
            // (such as a runtime quantifier over more members than a Boolean atom unrolls) and
            // no enumerated branch can raise an error out of TLC's left-to-right order.
            Err(m) => step_ev_err = Some(m),
        }
    }
    let mut acc = V::C(Value::Bool(false));
    let mut moved = V::C(Value::Bool(true));
    if form == Form::Angle {
        let mut b = base.clone();
        let same = g.ev(&mut b, &at.env, unch)?;
        merge(out, seen, &b.stmts);
        oks.extend(
            b.checks
                .iter()
                .filter(|(ok, k)| *k != Kind::Constrained && ok != "true")
                .map(|(ok, k)| (Root::from(ok), *k)),
        );
        moved = g.not(out, same)?;
    }
    let base_after = base.clone();
    let mut base = base;
    // ENABLED compares the subscript after each of A's witnesses: where the walk folds A's
    // last step into a loop over its witnesses, inside that loop, else below
    base.changed = !step;
    base.compared = false;
    let brs = if step {
        let cap = g.branch_cap.replace(STEP_BRANCHES);
        let stmt_cap = g.branch_stmt_cap.replace(STEP_BRANCH_STMTS);
        let work = g.branch_work.replace(0);
        let brs = g.isolated(|| g.enumerate(at.ast, &at.env, base.clone()));
        g.branch_cap.set(cap);
        g.branch_stmt_cap.set(stmt_cap);
        g.branch_work.set(work);
        let over = g.over_cap.replace(false);
        match brs {
            Ok(brs) if !over => brs,
            _ => return Err(step_ev_err.unwrap_or_else(|| "cannot stage liveness step".into())),
        }
    } else {
        let work = g.branch_work.replace(0);
        let brs = g.with_enabled_sub(unch, &at.env, || {
            g.isolated(|| g.enumerate(at.ast, &at.env, base.clone()))
        });
        g.branch_work.set(work);
        brs?
    };
    // a branch over a runtime domain witnesses the action where a value's guards hold and
    // the step changes v; one that only raises errors witnesses nothing. Each other branch
    // keeps whether it only raises errors and whether its step changes v
    let mut flat = Vec::new();
    let mut prepared = Vec::new();
    for mut b in brs {
        // a successor of a composition's first action is no step, and ENABLED builds none
        if b.ghost {
            continue;
        }
        let mut error_only = b.dead || b.failed.is_some();
        let mut changed = None;
        if !error_only && !step && !b.compared {
            // ENABLED hands the subscript's change to the second action of a composition, so
            // v is compared with the state the first action built, not the current one
            // (Tool.java enabled, OPCODE_aa and OPCODE_cdot)
            match g.with_enabled_sub(unch, &at.env, || g.enabled_changed(&mut b))? {
                Some(c) => changed = Some(c),
                None => error_only = true,
            }
        }
        if b.family.is_empty() {
            flat.push((error_only, changed));
        } else if error_only {
            b.dead = true;
        } else {
            if let Some(c) = &changed {
                b.post.push(stage_bool(c)?);
            }
            if form == Form::Angle {
                b.post.push(stage_bool(&moved)?);
            }
        }
        prepared.push(b);
    }
    let mut flat = flat.into_iter();
    for group in witness_groups(prepared) {
        // a check that fails where the guards before it hold is an error TLC raises too, unless
        // an earlier branch already witnessed the action, which ends TLC's search
        let not_acc = g.not(out, acc.clone())?;
        let open = g.and(out, moved.clone(), not_acc)?;
        // the branches over a runtime domain walk it in a loop of their own, which holds
        // their statements
        if group.iter().any(|b| !b.family.is_empty()) {
            let (found, checks) = g.witness_loop(out, &group, seen, &open)?;
            oks.extend(checks);
            acc = g.or(out, acc, found)?;
            continue;
        }
        let (Some(b), Some((error_only, changed))) = (group.into_iter().next(), flat.next()) else {
            return Err("a liveness branch lost in grouping".into());
        };
        merge(out, seen, &b.stmts);
        let mut gd = V::C(Value::Bool(true));
        for c in b.pre.iter().chain(&b.post) {
            gd = g.and(out, gd, V::B(c.clone()))?;
        }
        // each check is `!(guard) || (ok)`, so it is wrapped whole before the checks are
        // joined with `&&`, or a later check's guard would bind to an earlier one's `ok`
        oks.extend(g.witness_checks(out, &b, &gd, &open)?);
        if error_only {
            continue;
        }
        if let Some(c) = changed {
            gd = g.and(out, gd, c)?;
        }
        if form == Form::Angle {
            gd = g.and(out, gd, moved.clone())?;
        }
        acc = g.or(out, acc, gd)?;
    }
    if form == Form::Square {
        let mut b = base_after;
        let same = g.ev(&mut b, &at.env, unch)?;
        merge(out, seen, &b.stmts);
        let open = code(g.not(out, acc.clone())?)?;
        oks.extend(
            b.checks
                .iter()
                .filter(|(ok, k)| *k != Kind::Constrained && ok != "true")
                .map(|(ok, k)| (open.not().binary(BinOp::Or, Root::from(ok)), *k)),
        );
        acc = g.or(out, acc, same)?;
    }
    Ok((code(acc)?, oks))
}

/// The level of what TLC's liveness setup makes of a formula (`LiveExprNode.getLevel`), a
/// constant being one it evaluated once at setup
type SetupLevel = crate::level::Level;

/// TLC's `Liveness.astToLive` over `a`, part of the PROPERTY or SPECIFICATION `name`: the level
/// of what it makes of `a`, having evaluated each part of constant level it reaches. It
/// translates the boolean and temporal connectives, a quantifier over a constant domain, the
/// branch of an IF whose guard it computes on the empty state ([`TlcGuard`]) or else the guard
/// and both branches, and the body of a call; anything else, and a connective whose
/// translation is not temporal, it takes whole at its level
fn setup_walk<'a>(
    g: &Gen<'a>,
    name: &str,
    a: &'a Ast,
    env: &Env<'a>,
    depth: u32,
) -> Result<SetupLevel, SetupStop> {
    use crate::level::Level::{Action, Constant, State, Temporal};
    if depth > warpspec_sema::level::MAX_UNFOLD_DEPTH {
        return Err(SetupStop::Unsupported(format!(
            "PROPERTY {name}: its calls nest too deeply to evaluate its constant parts as TLC does"
        )));
    }
    let walk = |x: &'a Ast, e: &Env<'a>| setup_walk(g, name, x, e, depth + 1);
    let whole = |l: SetupLevel| match l {
        Temporal => Ok(Temporal),
        l => setup_leaf(g, name, a, env, l),
    };
    match a {
        Ast::Label(body) => walk(body, env),
        Ast::Let(defs, body) => walk(body, &g.bind_let(env, defs)),
        Ast::And(xs) | Ast::Or(xs) => {
            let mut l = Constant;
            for x in xs {
                l = l.max(walk(x, env)?);
            }
            whole(l)
        }
        Ast::Not(x) => whole(walk(x, env)?),
        Ast::Bin("=>", p, q) => {
            let l = walk(p, env)?;
            whole(l.max(walk(q, env)?))
        }
        Ast::If(c, x, y) => match TlcGuard::of(g, c, env) {
            TlcGuard::Picks(b) => walk(if b { x } else { y }, env),
            TlcGuard::Refused(why) => {
                Err(SetupStop::Unsupported(format!("PROPERTY {name}: {why}")))
            }
            TlcGuard::Both => {
                let l = walk(c, env)?;
                let l = l.max(walk(x, env)?);
                whole(l.max(walk(y, env)?))
            }
        },
        Ast::Quant(_, bounds, body) => {
            // a domain TLC cannot enumerate as a constant takes the quantifier whole
            let Ok(all) = Live::instances(g, env, bounds) else {
                return setup_leaf(g, name, a, env, sany_level(g, a, env));
            };
            let mut l = Constant;
            for e in &all {
                match walk(body, e) {
                    Ok(k) => l = l.max(k),
                    Err(SetupStop::Raises { error, .. }) => {
                        return setup_dropped(g, name, a, env, error);
                    }
                    Err(u) => return Err(u),
                }
            }
            // over an empty domain TLC takes the quantifier as its constant value
            if all.is_empty() {
                Ok(Constant)
            } else {
                whole(l)
            }
        }
        Ast::Temporal("[]" | "<>" | "~>", xs) => {
            for x in xs {
                walk(x, env)?;
            }
            Ok(Temporal)
        }
        // WF and SF translate to ENABLED and the step, evaluated on states
        Ast::Temporal("<<>>_", _) => Ok(Action),
        Ast::Temporal("ENABLED", _) => Ok(State),
        Ast::Temporal(..) => Ok(Temporal),
        Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) => Ok(Action),
        Ast::Bin(op, ..) if *op == crate::act::CDOT => Ok(Action),
        // a parameter stands for its argument, which TLC takes whole
        Ast::Ident(n) | Ast::Apply(n, _)
            if !matches!(lookup(env, n), Some(Bind::Lazy(..) | Bind::Val(_))) =>
        {
            match Live::unfold(g, a, env) {
                Ok(Some((b, e))) => match walk(b, &e) {
                    Ok(Temporal) => Ok(Temporal),
                    Ok(l) => setup_leaf(g, name, a, env, l),
                    // TLC drops an error translating a call's body and takes the call whole
                    Err(SetupStop::Raises { error, .. }) => setup_dropped(g, name, a, env, error),
                    Err(u) => Err(u),
                },
                _ => setup_leaf(g, name, a, env, sany_level(g, a, env)),
            }
        }
        _ => setup_leaf(g, name, a, env, sany_level(g, a, env)),
    }
}

/// `a` taken whole after its translation raised `error`, which TLC drops: a temporal formula
/// it then cannot handle stops it, and any other is taken at its level
fn setup_dropped<'a>(
    g: &Gen<'a>,
    name: &str,
    a: &'a Ast,
    env: &Env<'a>,
    error: TableauError,
) -> Result<SetupLevel, SetupStop> {
    match sany_level(g, a, env) {
        SetupLevel::Temporal => Err(SetupStop::Raises {
            property: name.to_string(),
            error,
        }),
        l => setup_leaf(g, name, a, env, l),
    }
}

/// SANY's level of `a` with the arguments `env` binds in place of their parameters
/// (`Specs.getLevel`)
fn sany_level<'a>(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> SetupLevel {
    crate::level::Levels(g).sany(a, env)
}

/// `a` taken whole at SANY's level `l` (`Liveness.astToLive`): where that is constant, TLC
/// takes its bound on the level (`getLevelBound`) instead, and evaluates `a` once where that
/// is constant too; it keeps any other as a state predicate at bound 1 and as an action above
fn setup_leaf<'a>(
    g: &Gen<'a>,
    name: &str,
    a: &'a Ast,
    env: &Env<'a>,
    l: SetupLevel,
) -> Result<SetupLevel, SetupStop> {
    if l != SetupLevel::Constant {
        return Ok(l);
    }
    match crate::level::Levels(g).bound(a, env) {
        SetupLevel::Constant => {}
        SetupLevel::State => return Ok(SetupLevel::State),
        _ => return Ok(SetupLevel::Action),
    }
    let raises = |error: TableauError| SetupStop::Raises {
        property: name.to_string(),
        error,
    };
    match eval_pure_const(g, a, env) {
        PureConst::Bool(_) => Ok(SetupLevel::Constant),
        // TLC's TLC_EXPECTED_VALUE
        PureConst::NotBool(c) => Err(raises(not_boolean(g, a, &c))),
        PureConst::EvalError(error) => Err(raises(error)),
        PureConst::Effect => Err(SetupStop::Unsupported(format!(
            "PROPERTY {name}: {CONST_EFFECT_REFUSAL}"
        ))),
        PureConst::NonConstant(Ok(v)) => Err(SetupStop::Unsupported(format!(
            "PROPERTY {name}: a constant part of it is not a constant boolean to the generator: {v:?}"
        ))),
        PureConst::NonConstant(Err(m)) => {
            Err(SetupStop::Unsupported(format!("PROPERTY {name}: {m}")))
        }
    }
}

/// What TLC makes of the guard of an IF in a temporal formula as it builds the tableau
/// (`Liveness.astToLiveAppl` on `IF`): it evaluates the guard on the empty state, whatever its
/// level, catches any exception, and translates only the branch a Boolean picks, else the
/// guard and both branches. Every walk of the generator that models that translation reads a
/// guard through this one rule
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TlcGuard {
    /// The guard computes to this Boolean without reading a variable, as `TRUE \/ x = 0` and
    /// `\A i \in {} : x = i` do
    Picks(bool),
    /// The guard reads a variable, even in a quantifier's domain past an empty one, which TLC
    /// computes before it enumerates any, or it fails or is no Boolean: TLC's evaluation
    /// throws, so it translates the guard, which raises any error of a constant guard there
    Both,
    /// TLC's reading of the guard is one the generator cannot have, for this reason
    Refused(&'static str),
}

impl TlcGuard {
    /// TLC's reading of the guard `c` in `env`, staged with no effect kept
    fn of<'a>(g: &Gen<'a>, c: &'a Ast, env: &Env<'a>) -> Self {
        // TLC runs these as it evaluates the guard, so even one in a domain past an empty one
        // or in a branch the guard never reaches may print, set or fail there
        if g.reaches_rt_ops(c, env) {
            return Self::Refused(
                "an IF guard in a temporal formula calls TLCGet, TLCSet, Print or PrintT, \
                 which TLC runs as it builds the tableau",
            );
        }
        // a temporal guard is evaluated too, as its short-circuit may never reach the
        // temporal part, as in `TRUE \/ <>P`
        let (reads, searches) = (g.state_reads.get(), g.enabled_staged.get());
        let mut cx = Cx::default();
        let (r, _) = g.pure_probe(|p| p.ev(&mut cx, env, c));
        let read_state = g.state_reads.get() != reads;
        let clean = cx.checks.is_empty() && cx.stmts.is_empty();
        let picked = match r {
            Ok(V::C(Value::Bool(b))) if clean => Some(b),
            _ => None,
        };
        // ENABLED's primed reads leave TLC's evaluation standing and its unprimed ones
        // throw, which the generator's count of reads does not tell apart
        if g.enabled_staged.get() != searches && (read_state || picked.is_none()) {
            return Self::Refused(
                "an IF guard in a temporal formula searches with ENABLED, which TLC computes \
                 on no state as it builds the tableau",
            );
        }
        match picked {
            Some(b) if !read_state => Self::Picks(b),
            _ => Self::Both,
        }
    }
}

/// The code of a staged boolean, a constant or a runtime one
fn stage_bool(v: &V) -> R<Root> {
    code(v.clone())
}
fn code(v: V) -> R<Root> {
    match v {
        V::C(Value::Bool(b)) => Ok(b.into()),
        V::B(c) => Ok(c),
        v => Err(format!("not a boolean: {v:?}").into()),
    }
}

impl<'a> Live<'a> {
    fn state_atom(&mut self, kind: AtomKind<'a>, env: &Env<'a>, label: String) -> usize {
        self.state.push(Atom {
            ast: kind.body(),
            kind,
            env: env.clone(),
            label,
        });
        self.state.len() - 1
    }

    fn step_atom(&mut self, kind: AtomKind<'a>, env: &Env<'a>, label: String) -> usize {
        self.step.push(Atom {
            ast: kind.body(),
            kind,
            env: env.clone(),
            label,
        });
        self.step.len() - 1
    }

    /// SANY's level of `a` with the arguments `env` binds in place of their parameters
    /// (`Specs.getLevel`), which TLC sorts a formula by as it translates it into its tableau
    /// (`Liveness.astToLive`) and splits the SPECIFICATION
    pub(crate) fn level(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> Level {
        crate::level::Levels(g).sany(a, env).into()
    }

    /// TLC's bound on the level of `a` (`getLevelBound`), which it sorts a PROPERTY's
    /// conjuncts by (`SpecProcessor.processConfigProps`)
    fn bound(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> Level {
        crate::level::Levels(g).bound(a, env).into()
    }

    /// The body a name or call in a temporal formula stands for
    fn unfold(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> R<Option<(&'a Ast, Env<'a>)>> {
        Ok(match a {
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(b, e, _)) => Some((*b, e.clone())),
                Some(_) => None,
                None => {
                    let n2 = g.subst.get(n).map(|s| s.as_str()).unwrap_or(n);
                    match g.defs.get(n2) {
                        Some(d) if d.params.is_empty() && !g.vars.contains(n) => {
                            Some((&d.body, None))
                        }
                        _ => None,
                    }
                }
            },
            Ast::Apply(n, args) => {
                if g.is_declared_recursive(env, n) && Self::bound(g, a, env) < Level::Temporal {
                    None
                } else {
                    g.user_call(env, n, args)?
                }
            }
            Ast::Let(defs, body) => Some((&**body, g.bind_let(env, defs))),
            _ => None,
        })
    }

    /// Unfolds `a` as `SpecProcessor.processConfigProps` does: leaves declared `RECURSIVE`
    /// operator applications whole at every level (including temporal level), whereas
    /// [`Self::unfold`] follows `Liveness.astToLiveAppl` and expands them at temporal level
    fn unfold_config(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        scope: PropertyScope<'a>,
    ) -> R<Option<(&'a Ast, Env<'a>, PropertyScope<'a>)>> {
        if matches!(a, Ast::Apply(n, args) if !scope.unfolds(args.len()) || g.is_declared_recursive(env, n))
        {
            return Ok(None);
        }
        let next = match a {
            Ast::Ident(n) | Ast::Apply(n, _) => {
                let wrapped = crate::stage::instance_role(env, n).map_or_else(
                    || {
                        lookup(env, n).is_none()
                            && g.substituted_copies.contains(g.subst.get(n).unwrap_or(n))
                    },
                    |role| role == warpspec_syntax::lower::InstanceRole::SubstitutedCopy,
                );
                scope.enter(n, wrapped)
            }
            _ => scope,
        };
        Ok(Self::unfold(g, a, env)?.map(|(b, e)| (b, e, next)))
    }

    /// Adds `[]p`, for a state predicate p reached under the name `by`, as an invariant
    fn always(&mut self, at: &Site<'_>, p: &'a Ast, env: &Env<'a>) {
        self.invs.push((
            at.scope.symbol(always_name(&at.by, p)).to_string(),
            p,
            env.clone(),
        ));
    }

    /// The scopes of a bounded quantifier over constant domains
    fn instances(
        g: &Gen<'a>,
        env: &Env<'a>,
        bounds: &'a [warpspec_syntax::lower::Bound],
    ) -> R<Vec<Env<'a>>> {
        // TLC computes every domain on no state before it enumerates any, so one that reads
        // a variable fails even past an empty one
        let mut cx = Cx::default();
        let (combos, effects) = g.pure_probe(|p| p.bindings(&mut cx, env, bounds));
        if effects {
            return Err(crate::univ::Fault::EffectRequired);
        }
        let combos = combos?;
        if !cx.stmts.is_empty() || !cx.checks.is_empty() {
            return Err("a quantifier over a domain that is not constant".into());
        }
        let mut out = Vec::new();
        for (e, guard, _) in combos {
            if !matches!(guard, V::C(Value::Bool(true))) {
                return Err("a quantifier over a domain that is not constant".into());
            }
            out.push(e);
        }
        Ok(out)
    }

    /// No PROPERTY yet, only finding what TLC makes of the PROPERTYs ([`Self::classify`])
    pub fn classifying() -> Self {
        Self {
            classify: true,
            ..Self::default()
        }
    }

    /// No PROPERTY yet, under a SPECIFICATION with the fairness conjuncts `fair_src`
    pub fn with_fairness(fair_src: Vec<crate::act::Scoped<'a>>) -> Self {
        Self {
            fair_src,
            ..Self::default()
        }
    }

    /// Adds only the `[]P` conjuncts of PROPERTY `name`'s formula `a`, with P a state
    /// predicate, to [`Self::invs`]; an error is one in the formula's structure, never a
    /// conjunct left unchecked
    pub fn safety_property(&mut self, g: &Gen<'a>, name: &str, a: &'a Ast, env: &Env<'a>) -> R<()> {
        let was = std::mem::replace(&mut self.split, Split::SafetyOnly);
        let r = self.property(g, name, a, env);
        self.split = was;
        r
    }

    /// Adds PROPERTY `name`'s formula `a`, split into its conjuncts' kinds
    pub fn property(&mut self, g: &Gen<'a>, name: &str, a: &'a Ast, env: &Env<'a>) -> R<()> {
        // the tableau is built only for PROPERTYs whose `\A`s TLC found nonempty as it read
        // the cfg (`check_empty_forall`), and computing their domains again would print twice
        if !self.classify && Self::empty_forall(g, a, env) {
            self.empty_forall = true;
            return Ok(());
        }
        let at = Site {
            scope: PropertyScope::default(),
            by: name.to_string(),
            depth: 0,
        };
        self.conjunct(g, name, at, a, env)
    }

    /// Whether TLC finds a `\A` over no values as it splits a PROPERTY into what it checks,
    /// through its conjuncts, the bounded `\A`s it unrolls and the definitions it calls, at
    /// any level, which it refuses as a tautology (`SpecProcessor.processConfigProps`)
    pub fn empty_forall(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> bool {
        Self::empty_forall_in(g, a, env, PropertyScope::default(), 0)
    }

    fn empty_forall_in(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        scope: PropertyScope<'a>,
        depth: usize,
    ) -> bool {
        // TLC does not unroll a recursive operator here
        if depth > 256 {
            return false;
        }
        match a {
            Ast::And(xs) => xs
                .iter()
                .any(|x| Self::empty_forall_in(g, x, env, scope, depth + 1)),
            Ast::Quant(true, bounds, body) => match Self::instances(g, env, bounds) {
                Ok(all) => {
                    all.is_empty()
                        || all
                            .iter()
                            .any(|e| Self::empty_forall_in(g, body, e, scope, depth + 1))
                }
                Err(_) => false,
            },
            Ast::Ident(_) | Ast::Apply(..) | Ast::Let(..) => {
                match Self::unfold_config(g, a, env, scope) {
                    Ok(Some((b, e, scope))) => Self::empty_forall_in(g, b, &e, scope, depth + 1),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Whether PROPERTY formula `a` has a conjunct TLC checks on its liveness tableau, which
    /// it builds only for those (`Spec.livenessIsTrue`): one of temporal level that is not
    /// `[][A]_v`, an action it checks on each step, or `[]P` of a state predicate, an
    /// invariant. Its `\A`s are taken to range over some value, as one over none is refused
    /// before this, and nothing is evaluated
    pub fn has_temporal_conjunct(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> bool {
        Self::temporal_conjunct_in(g, a, env, PropertyScope::default(), 0)
    }

    fn temporal_conjunct_in(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        scope: PropertyScope<'a>,
        depth: usize,
    ) -> bool {
        // a recursive operator is not unrolled, as TLC keeps it whole
        if depth > 256 {
            return Self::bound(g, a, env) == Level::Temporal;
        }
        if Self::bound(g, a, env) != Level::Temporal {
            return false;
        }
        match a {
            Ast::And(xs) => xs
                .iter()
                .any(|x| Self::temporal_conjunct_in(g, x, env, scope, depth + 1)),
            Ast::Quant(true, _, body) => Self::temporal_conjunct_in(g, body, env, scope, depth + 1),
            Ast::Temporal("[]", _) => matches!(
                liveness::property(a, |x| crate::level::Levels(g).bound(x, env)),
                Property::Temporal(_)
            ),
            _ => match Self::unfold_config(g, a, env, scope) {
                Ok(Some((b, e, scope))) => Self::temporal_conjunct_in(g, b, &e, scope, depth + 1),
                _ => true,
            },
        }
    }

    /// The first conjunct TLC refuses as it splits a PROPERTY into what it checks: a
    /// zero-argument name or Boolean whose value is not TRUE, found through its conjuncts,
    /// the bounded `\A`s it unrolls and the definitions it calls, at any level, so
    /// `FALSE /\ x = 0` is refused before any state (`SpecProcessor.processConfigProps`).
    /// `held` gives the value TLC computed at startup for a global name, None where it keeps
    /// the definition
    pub fn refused_conjunct(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        held: &dyn Fn(&str) -> Option<Value>,
    ) -> Option<Refused> {
        Self::refused_in(g, a, env, held, PropertyScope::default(), 0).err()
    }

    fn refused_in(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        held: &dyn Fn(&str) -> Option<Value>,
        scope: PropertyScope<'a>,
        depth: usize,
    ) -> Result<(), Refused> {
        // TLC does not unroll a recursive operator here
        if depth > 256 {
            return Ok(());
        }
        let value = |n: &str, v: Value| match v {
            Value::Bool(true) => Ok(()),
            Value::Bool(false) => Err(Refused::False(n.to_string())),
            v => Err(Refused::Equals(n.to_string(), v.to_string())),
        };
        match a {
            Ast::And(xs) => xs
                .iter()
                .try_for_each(|x| Self::refused_in(g, x, env, held, scope, depth + 1)),
            Ast::Bool(b) => value(if *b { "TRUE" } else { "FALSE" }, Value::Bool(*b)),
            Ast::Quant(true, bounds, body) => match Self::instances(g, env, bounds) {
                Err(f) if liveness::domain_raises(&f) => Err(Refused::Domain(eval_error(f))),
                Ok(all) if all.is_empty() => Err(Refused::EmptyForall),
                Ok(all) => all
                    .iter()
                    .try_for_each(|e| Self::refused_in(g, body, e, held, scope, depth + 1)),
                Err(_) => Ok(()),
            },
            Ast::Ident(n) if lookup(env, n).is_none() && !g.vars.contains(n) => match held(n) {
                Some(v) => value(n, v),
                None => match Self::unfold_config(g, a, env, scope) {
                    Ok(Some((b, e, scope))) => Self::refused_in(g, b, &e, held, scope, depth + 1),
                    _ => Ok(()),
                },
            },
            Ast::Ident(_) | Ast::Apply(..) | Ast::Let(..) => {
                match Self::unfold_config(g, a, env, scope) {
                    Ok(Some((b, e, scope))) => Self::refused_in(g, b, &e, held, scope, depth + 1),
                    _ => Ok(()),
                }
            }
            _ => Ok(()),
        }
    }

    /// One conjunct of PROPERTY `name`, sitting at `at`
    fn conjunct(
        &mut self,
        g: &Gen<'a>,
        name: &str,
        at: Site<'a>,
        a: &'a Ast,
        env: &Env<'a>,
    ) -> R<()> {
        // TLC overflows its stack on a recursive definition here
        if at.depth > MAX_SPLIT_DEPTH {
            return Err(format!(
                "PROPERTY {name}: its definitions name each other more than {MAX_SPLIT_DEPTH} deep"
            )
            .into());
        }
        match a {
            // TLC names each conjunct by where it is written (SpecProcessor.processConfigProps)
            Ast::And(xs) => {
                for x in xs {
                    let below = at.below(g, name, x)?;
                    self.conjunct(g, name, below, x, env)?;
                }
                return Ok(());
            }
            // TLC unrolls a bounded `\A` at any level over the domain it computes as it reads
            // the cfg, naming each instance by where the body is written, and keeps one whose
            // domain it cannot compute there whole
            Ast::Quant(true, bounds, body) => match Self::instances(g, env, bounds) {
                Ok(instances) => {
                    let below = at.below(g, name, body)?;
                    for e in instances {
                        self.conjunct(g, name, below.clone(), body, &e)?;
                    }
                    return Ok(());
                }
                Err(m) if Self::bound(g, a, env) == Level::Temporal => {
                    // TLC computes the domain as it builds the tableau, and stops on its error
                    if m.is_tlc_error() {
                        self.tlc_error
                            .get_or_insert_with(|| (name.to_string(), eval_error(m.clone())));
                    }
                    return Err(m);
                }
                Err(_) => {}
            },
            // TLC unfolds a definition or a call at any level before it sorts the conjunct
            // by level (SpecProcessor.processConfigProps), so an initial predicate or an
            // action-level conjunct is named by the innermost definition or operator, and an
            // argument reached through a parameter keeps the name of the call it was passed to
            _ => {
                if let Ast::Let(defs, _) = a {
                    self.let_defs
                        .extend(defs.iter().map(|d| &d.body as *const Ast));
                }
                // TLC's lookup hands back the Java of an operator it computes in Java, which it
                // checks whole, and `SpecProcessor.processConfigProps` leaves RECURSIVE operators
                // whole so `Liveness.astToLive` expands them during tableau construction
                let java = matches!(a, Ast::Ident(n) | Ast::Apply(n, _)
                    if lookup(env, n).is_none()
                        && g.java_defs.contains(g.subst.get(n).unwrap_or(n)));
                if !java && let Some((b, e, scope)) = Self::unfold_config(g, a, env, at.scope)? {
                    let by = match self.def_name(g, a, env) {
                        Some(def) => at.scope.symbol(def).to_string(),
                        None => at.by,
                    };
                    let at = Site {
                        scope,
                        by,
                        depth: at.depth + 1,
                    };
                    return self.conjunct(g, name, at, b, &e);
                }
            }
        }
        let by = at.by.as_str();
        match liveness::property(a, |x| crate::level::Levels(g).bound(x, env)) {
            Property::Invariant(p) => self.always(&at, p, env),
            _ if self.split == Split::SafetyOnly => return Ok(()),
            Property::Initial(a) => {
                let k =
                    self.state_atom(AtomKind::Pred(a), env, format!("{name}: initial predicate"));
                self.inits.push((by.to_string(), k));
            }
            // TLC refuses an action-level PROPERTY conjunct as it reads the cfg
            // (SpecProcessor.processConfigProps, TLC_CONFIG_PROPERTY_ACTION_LEVEL*)
            Property::BareAction => {
                let loc = conjunct_name(g, name, a)?;
                let advice = match a {
                    Ast::BoxAction(..) => format!(
                        "To check that action {by} holds in *every* step of the behavior, \
                         define a temporal property by applying the \"always\" temporal \
                         operator ([]) to the formula at {loc} (compare page 90 of Specifying \
                         Systems at https://lamport.azurewebsites.net/tla/book.html)."
                    ),
                    Ast::Temporal("<<>>_", _) => format!(
                        "To check that infinitely many {by} steps occur, define a temporal \
                         property by applying the \"always eventually\" temporal operator \
                         combination ([]<>) to the formula at {loc} (compare page 91 of \
                         Specifying Systems at https://lamport.azurewebsites.net/tla/book.html)."
                    ),
                    _ => format!(
                        "To check that action {by} holds in *every* step of the behavior, \
                         define a temporal property: Let A be the formula at {loc}; rewrite A as \
                         [][A]_v, where v is a state function (typically the tuple of \
                         variables) (compare page 90 of Specifying Systems at \
                         https://lamport.azurewebsites.net/tla/book.html)."
                    ),
                };
                return Err(format!(
                    "{CONFIG_ERROR}The formula {by} at {loc} is an action-level formula (i.e., \
                     it contains no temporal operators). Only temporal-level (or state-level) \
                     formulas are allowed under PROPERTY or PROPERTIES. {advice}"
                )
                .into());
            }
            Property::Step(step) => {
                let k = self.step_atom(
                    AtomKind::Implied {
                        act: step.action,
                        sub: step.subscript,
                    },
                    env,
                    format!("{name}: [A]_v"),
                );
                self.actions.push((by.to_string(), k));
            }
            Property::Temporal(a) => self.temporal_conjunct(g, name, a, env)?,
        }
        Ok(())
    }

    /// The definition the name or call `a` applies, a module's, a LET's, or an operator
    /// parameter bound to an operator definition (`SpecProcessor.processConfigProps`), which
    /// TLC names a conjunct it unfolds by; none for a value parameter (`LazyValue`), whose
    /// argument keeps the name of the call it was passed to
    fn def_name(&self, g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> Option<&'a str> {
        let (Ast::Ident(n) | Ast::Apply(n, _)) = a else {
            return None;
        };
        match lookup(env, n) {
            None => {
                let d = g.subst.get(n).map_or(n.as_str(), String::as_str);
                (!g.vars.contains(n) && g.defs.contains_key(d)).then_some(n.as_str())
            }
            Some(Bind::Op(..)) => Some(n),
            Some(Bind::Lazy(b, _, _)) if self.let_defs.contains(&(*b as *const Ast)) => Some(n),
            Some(_) => None,
        }
    }

    /// Evaluates what TLC evaluates as it sets up the liveness checks, before it computes any
    /// state (`Liveness.processLiveness`, which runs only with a temporal PROPERTY conjunct to
    /// check): it translates the SPECIFICATION's fairness conjuncts, then each temporal
    /// conjunct, and evaluates every part of constant level it reaches once. An error there
    /// stops TLC at startup, whatever the search would meet; one in the fairness is named by
    /// the SPECIFICATION `spec`, as the tableau's translation names it
    pub fn setup(&self, g: &Gen<'a>, spec: &str) -> Result<(), SetupStop> {
        for item in liveness::setup(&self.fair_src, &self.temporal) {
            match item {
                Setup::Assumption((a, env)) => setup_walk(g, spec, a, env, 0)?,
                Setup::Property(t) => setup_walk(g, &t.name, t.src, &t.env, 0)?,
            };
        }
        Ok(())
    }

    /// Adds the temporal conjunct `a` of PROPERTY `name`
    fn temporal_conjunct(&mut self, g: &Gen<'a>, name: &str, a: &'a Ast, env: &Env<'a>) -> R<()> {
        self.tlc_temporal += 1;
        // TLC classifies a conjunct `<><<A>>_v` as an action under no `[]`, which it refuses
        if let Ast::Temporal("<>", xs) = a
            && matches!(xs.as_slice(), [Ast::Temporal("<<>>_", _)])
        {
            self.tlc_error
                .get_or_insert_with(|| (name.to_string(), TableauError::ActionForm));
        }
        let mut live_tf = None;
        match Self::tlc_live(g, a, env, 0, &LetBodies::default(), &mut Vec::new()) {
            Ok((Some(true), _, _)) => self.tlc_true += 1,
            Ok((_, _, tf)) => live_tf = Some(tf),
            Err(TlcLiveStop::Tableau(m)) => {
                self.tlc_error.get_or_insert_with(|| (name.to_string(), m));
            }
            Err(TlcLiveStop::Refused(why)) => {
                return Err(format!("PROPERTY {name}: {why}").into());
            }
        }
        if self.classify {
            if self.tlc_error.is_none()
                && live_tf.as_ref().is_some_and(|f| f.neg().has_illegal_step())
            {
                self.tlc_error
                    .get_or_insert_with(|| (name.to_string(), TableauError::ActionForm));
            }
            return Ok(());
        }
        let f = self.translate(g, name, a, env)?;
        if f.neg().has_illegal_step() {
            self.tlc_error
                .get_or_insert_with(|| (name.to_string(), TableauError::ActionForm));
            return Err(format!(
                "PROPERTY {name}: temporal formulas containing actions must be of forms <>[]A or []<>A"
            ).into());
        }
        self.temporal.push(Temporal {
            name: name.to_string(),
            f,
            src: a,
            env: env.clone(),
        });
        Ok(())
    }

    /// TLC's error turning the temporal formula `a` into its tableau, as it does for the
    /// SPECIFICATION's temporal conjuncts and the PROPERTYs (`Liveness.astToLive`)
    pub fn tlc_error_in(g: &Gen<'a>, a: &'a Ast) -> Option<TableauError> {
        match Self::tlc_live(g, a, &None, 0, &LetBodies::default(), &mut Vec::new()) {
            Err(TlcLiveStop::Tableau(err)) => Some(err),
            Ok(_) | Err(TlcLiveStop::Refused(_)) => None,
        }
    }

    /// Whether TLC refuses the PROPERTYs as a tautology: it checks liveness for their temporal
    /// conjuncts, and simplifies each to TRUE, so their negation is FALSE and leaves no
    /// behavior to search for (`Liveness.processLiveness`)
    pub fn tautology(&self) -> bool {
        self.tlc_temporal > 0 && self.tlc_true == self.tlc_temporal
    }

    /// The Boolean TLC folds `a` to as it builds the liveness tableau, or None where it keeps
    /// a formula, with the level of what it builds, State for a folded Boolean
    /// (`Liveness.astToLive`), plus its simplified temporal shape (`Tf` with dummy atom IDs)
    /// so action-form validation runs in the same single pass without re-evaluating constant
    /// parts or repeating effects. It folds `/\`, `\/`, `~`, `=>`, IF and the bounded
    /// quantifiers over what they hold, an IF whose guard is constant to its chosen branch,
    /// and never `[]`, `<>` or `~>`, though it builds what they hold. What a node leaves
    /// below temporal level is one atom, a Boolean only when it is constant level, so
    /// `TRUE \/ x = 1` stays a state predicate. An error evaluating a constant part, or one
    /// that is no Boolean, is TLC's error as it builds the tableau
    fn tlc_live(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        depth: usize,
        lets: &LetBodies,
        active: &mut Vec<GenCallKey>,
    ) -> TR<(Option<bool>, Level, Tf)> {
        // a recursive operator TLC keeps unfolding overflows its stack, which is not this
        if depth > 256 {
            return Ok((None, Level::Temporal, Tf::State(0, true)));
        }
        let atom = |x: &'a Ast, e: &Env<'a>| -> TR<(Option<bool>, Level, Tf)> {
            let (b, l) = Self::tlc_atom(g, x, e)?;
            let tf = match (b, l) {
                (Some(b), _) => Tf::Bool(b),
                (None, Level::Action) => Tf::Step(0, true),
                (None, _) => Tf::State(0, true),
            };
            Ok((b, l, tf))
        };
        let live = |x: &'a Ast, e: &Env<'a>, act: &mut Vec<GenCallKey>| {
            Self::tlc_live(g, x, e, depth + 1, lets, act)
        };
        // a node whose parts all stay below temporal level is one atom, as TLC rebuilds it,
        // at its parts' highest level (`Liveness.astToLive` with `getLevel() <= 2`): a part
        // that is an action makes the node one, and a part kept as a state formula, not
        // folded to a Boolean, a state predicate, whatever SANY's level or TLC's bound on the
        // node; only a node of folded parts is levelled as a whole
        let leaf = |level: Level, kept: bool| match level {
            Level::Action => Ok((None, Level::Action, Tf::Step(0, true))),
            Level::State if kept => Ok((None, Level::State, Tf::State(0, true))),
            _ => atom(a, env),
        };
        let kept = |part: &(Option<bool>, Level, Tf)| part.0.is_none() && part.1 == Level::State;
        let node = |kids: Vec<(Option<bool>, Level, Tf)>, and: bool| {
            let level = kids.iter().map(|k| k.1).max().unwrap_or(Level::State);
            if level < Level::Temporal {
                return leaf(level, kids.iter().any(kept));
            }
            let mut known = true;
            let mut tfs = Vec::with_capacity(kids.len());
            for (b, _, tf) in kids {
                tfs.push(tf);
                match b {
                    Some(b) if b != and => {
                        let tf = if and { Tf::and(tfs) } else { Tf::or(tfs) };
                        return Ok((Some(b), Level::Temporal, tf));
                    }
                    Some(_) => {}
                    None => known = false,
                }
            }
            let tf = if and { Tf::and(tfs) } else { Tf::or(tfs) };
            Ok((known.then_some(and), Level::Temporal, tf))
        };
        let not = |(b, l, tf): (Option<bool>, Level, Tf)| (b.map(|b| !b), l, tf.neg());
        match a {
            Ast::Label(x) => live(x, env, active),
            Ast::And(xs) => node(
                xs.iter().map(|x| live(x, env, active)).collect::<TR<_>>()?,
                true,
            ),
            Ast::Or(xs) => node(
                xs.iter().map(|x| live(x, env, active)).collect::<TR<_>>()?,
                false,
            ),
            Ast::Not(x) => match live(x, env, active)? {
                (b, Level::Temporal, tf) => Ok((b.map(|b| !b), Level::Temporal, tf.neg())),
                part => leaf(part.1, kept(&part)),
            },
            Ast::Bin("=>", p, q) => {
                let p = not(live(p, env, active)?);
                let q = live(q, env, active)?;
                node(vec![p, q], false)
            }
            // `ENABLED A` is a state predicate, one atom with whatever it sits in below temporal
            // level, so `TRUE \/ ENABLED A` is no constant TLC folds
            Ast::Temporal("ENABLED", _) => atom(a, env),
            Ast::Temporal("[]", xs) if xs.len() == 1 => match &xs[0] {
                Ast::BoxAction(..) => Ok((None, Level::Temporal, Tf::always(Tf::Step(0, true)))),
                Ast::Temporal("<>", ys) if matches!(ys.as_slice(), [Ast::Temporal("<<>>_", zs)] if zs.len() == 2) => {
                    Ok((
                        None,
                        Level::Temporal,
                        Tf::always(Tf::eventually(Tf::Step(0, true))),
                    ))
                }
                x => {
                    let (_, _, tf) = live(x, env, active)?;
                    Ok((None, Level::Temporal, Tf::always(tf)))
                }
            },
            Ast::Temporal("<>", xs) if xs.len() == 1 => match &xs[0] {
                Ast::Temporal("<<>>_", zs) if zs.len() == 2 => {
                    Ok((None, Level::Temporal, Tf::eventually(Tf::Step(0, true))))
                }
                x => {
                    let (_, _, tf) = live(x, env, active)?;
                    Ok((None, Level::Temporal, Tf::eventually(tf)))
                }
            },
            Ast::Temporal("~>", xs) if xs.len() == 2 => {
                let (_, _, p) = live(&xs[0], env, active)?;
                let (_, _, q) = live(&xs[1], env, active)?;
                Ok((
                    None,
                    Level::Temporal,
                    Tf::always(Tf::or(vec![p.neg(), Tf::eventually(q)])),
                ))
            }
            Ast::Temporal(kind @ ("WF" | "SF"), xs) if xs.len() == 2 => {
                Ok((None, Level::Temporal, Tf::fairness(*kind == "SF", 0, 0)))
            }
            Ast::Temporal("<<>>_", _) => Ok((None, Level::Action, Tf::Step(0, true))),
            // TLC builds what `[]`, `<>` and `~>` hold, evaluating its constant parts, and keeps
            // them; a fairness form or `<<A>>_v` is an action and an ENABLED atom, whose
            // subscript is no formula
            Ast::Temporal(op, xs) => {
                if matches!(*op, "[]" | "<>" | "~>") {
                    for x in xs {
                        live(x, env, active)?;
                    }
                }
                Ok((None, Level::Temporal, Tf::State(0, true)))
            }
            Ast::If(c, t, e) => match TlcGuard::of(g, c, env) {
                TlcGuard::Picks(b) => live(if b { t } else { e }, env, active),
                // the translation refuses such a guard, so stop classification without folding or
                // inferring `ActionForm` from an unevaluated sibling
                TlcGuard::Refused(why) => Err(TlcLiveStop::Refused(why)),
                // TLC builds the guard and both branches where it cannot compute the guard, and
                // stops on a constant part of any that fails, as `IF x = 0 THEN TRUE ELSE 1 \div
                // 0 = 0`, or on a constant guard that fails or is no Boolean
                TlcGuard::Both => {
                    let c = live(c, env, active)?;
                    let t = live(t, env, active)?;
                    let e = live(e, env, active)?;
                    let level = c.1.max(t.1).max(e.1);
                    if level < Level::Temporal {
                        return leaf(level, [&c, &t, &e].into_iter().any(kept));
                    }
                    let both = |x: Option<bool>, y: Option<bool>| match (x, y) {
                        (Some(false), _) | (_, Some(false)) => Some(false),
                        (Some(true), Some(true)) => Some(true),
                        _ => None,
                    };
                    let either = |x: Option<bool>, y: Option<bool>| match (x, y) {
                        (Some(true), _) | (_, Some(true)) => Some(true),
                        (Some(false), Some(false)) => Some(false),
                        _ => None,
                    };
                    let b = either(both(c.0, t.0), both(c.0.map(|c| !c), e.0));
                    let tf = Tf::or(vec![
                        Tf::and(vec![c.2.clone(), t.2]),
                        Tf::and(vec![c.2.neg(), e.2]),
                    ]);
                    Ok((b, Level::Temporal, tf))
                }
            },
            Ast::Quant(univ, bounds, body) => match Self::instances(g, env, bounds) {
                // TLC takes `\A` over no values as TRUE and `\E` as FALSE
                Ok(all) if all.is_empty() => Ok((Some(*univ), Level::State, Tf::Bool(*univ))),
                // TLC catches a failure building the body and keeps one below temporal level
                // as an atom, so a disjunct the state guards is never evaluated alone
                Ok(all) => match all.iter().map(|e| live(body, e, active)).collect::<TR<_>>() {
                    Ok(kids) => node(kids, *univ),
                    Err(
                        e @ (TlcLiveStop::Tableau(TableauError::StackOverflow)
                        | TlcLiveStop::Refused(_)),
                    ) => Err(e),
                    Err(_) if Self::level(g, a, env) < Level::Temporal => atom(a, env),
                    Err(m) => Err(m),
                },
                Err(m) if m.is_tlc_error() => Err(TlcLiveStop::Tableau(eval_error(m))),
                Err(_) => atom(a, env),
            },
            Ast::Ident(_) | Ast::Apply(..) | Ast::Let(..) => {
                let rec_key = gen_recursive_call_key(g, a, env);
                if let Some(ref k) = rec_key
                    && active.contains(k)
                {
                    return Err(TlcLiveStop::Tableau(TableauError::StackOverflow));
                }
                match Self::unfold(g, a, env) {
                    Ok(Some((b, e))) => {
                        let pushed = if let Some(k) = rec_key {
                            active.push(k);
                            true
                        } else {
                            false
                        };
                        let res = lets.entering(a, || live(b, &e, active));
                        if pushed {
                            active.pop();
                        }
                        match res {
                            Ok(r @ (_, Level::Temporal, _)) => Ok(r),
                            // TLC takes a name bound to an argument at SANY's level of what it stands
                            // for (`Specs.getLevel`), and keeps a call, a LET or a LET definition at
                            // the level its body translates to (`Liveness.astToLiveAppl`), so a body
                            // with an action part is an action whatever SANY's level of the call
                            Ok(_) if lets.is_argument(a, env) => atom(a, env),
                            Ok(part) => leaf(part.1, kept(&part)),
                            // TLC never catches StackOverflowError, and rethrows exceptions from recursive calls
                            Err(
                                e @ (TlcLiveStop::Tableau(TableauError::StackOverflow)
                                | TlcLiveStop::Refused(_)),
                            ) => Err(e),
                            Err(m) if pushed => Err(m),
                            // TLC catches a failure expanding a definition and keeps it as one atom
                            Err(_) if Self::level(g, a, env) < Level::Temporal => atom(a, env),
                            Err(m) => Err(m),
                        }
                    }
                    _ => atom(a, env),
                }
            }
            _ => atom(a, env),
        }
    }

    /// The level TLC keeps `a` at as a leaf of its tableau (`Liveness.astToLive`): SANY's,
    /// or where that is constant, its bound on the level, a state predicate at 1 and an
    /// action above
    fn leaf_level(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> Level {
        let levels = crate::level::Levels(g);
        match levels.sany(a, env) {
            crate::level::Level::Constant => match levels.bound(a, env) {
                crate::level::Level::Constant | crate::level::Level::State => Level::State,
                _ => Level::Action,
            },
            l => l.into(),
        }
    }

    /// `a` as one atom of TLC's tableau: its value when it is constant level, which TLC
    /// computes as it builds the tableau, and otherwise a predicate or action it keeps
    fn tlc_atom(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> TR<(Option<bool>, Level)> {
        let level = Self::leaf_level(g, a, env);
        if level == Level::Temporal {
            return Ok((None, Level::Temporal));
        }
        if Self::reads_state(g, a, env, &mut Vec::new()) {
            return Ok((None, level));
        }
        match eval_pure_const(g, a, env) {
            PureConst::Bool(b) => Ok((Some(b), Level::State)),
            PureConst::NotBool(v) => Err(TlcLiveStop::Tableau(not_boolean(g, a, &v))),
            PureConst::EvalError(err) => Err(TlcLiveStop::Tableau(err)),
            PureConst::Effect => Err(TlcLiveStop::Refused(CONST_EFFECT_REFUSAL)),
            PureConst::NonConstant(_) => Ok((None, level)),
        }
    }

    /// Whether TLC keeps `a` as a predicate or action in its tableau rather than evaluating
    /// it as it builds the tableau ([`frontend::reads_state`])
    pub(crate) fn reads_state(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        seen: &mut Vec<usize>,
    ) -> bool {
        frontend::reads_state(&GenHost::new(g, []), a, env, seen)
    }

    /// Whether TLC's 32-bit `LNN.toDNF` overflows on the SPECIFICATION's strong fairness
    /// constraints (`>= 31` `SF` conjuncts give `2^31 > i32::MAX` DNF clauses), computed via
    /// [`Translator::fairness`] so it agrees with lowering and tier 0 on `IF`, `LET`, labels,
    /// quantifiers, and implications.
    pub fn exceeds_tlc_dnf_limit(
        g: &Gen<'a>,
        spec_temporal: &[crate::act::SpecTemporal<'a>],
    ) -> bool {
        let host = GenHost::new(g, []);
        let mut atoms = HostAtoms::<GenHost<'_, 'a>>::default();
        let mut fair = Vec::new();
        let mut assume = Vec::new();
        let mut tr = Translator::new(&host, &mut atoms);
        for t in spec_temporal {
            let (a, env) = match t {
                crate::act::SpecTemporal::Fair((a, e)) => (*a, e.clone()),
                crate::act::SpecTemporal::Unsupported(a, _) => (*a, None),
            };
            if tr.fairness(a, &env, &mut fair, &mut assume).is_err() {
                break;
            }
            if liveness::dnf_overflow(fair.iter().filter(|f| f.strong).count()) {
                return true;
            }
        }
        liveness::dnf_overflow(fair.iter().filter(|f| f.strong).count())
    }

    /// The liveness section, staged over the layout `g` now has
    pub fn lower(mut self, g: &Gen<'a>, symmetry: bool) -> R<(LiveCode, Vec<String>)> {
        let mut notes = Vec::new();
        let mut fair = Vec::new();
        let mut assume = Vec::new();
        if !self.temporal.is_empty() {
            let host = GenHost::new(g, self.let_defs.iter().copied());
            let mut atoms = self.take_atoms();
            let mut tr = Translator::new(&host, &mut atoms);
            let r = std::mem::take(&mut self.fair_src)
                .into_iter()
                .try_for_each(|(a, env)| tr.fairness(a, &env, &mut fair, &mut assume));
            self.put_atoms(atoms);
            r.map_err(|m| {
                if m.is_tlc_error() {
                    m
                } else {
                    crate::univ::Fault::unsupported(format!(
                        "unsupported fairness conjunct in SPECIFICATION: {}",
                        m.message()
                    ))
                }
            })?;
        }

        let effectful = self.state.iter().chain(&self.step).find_map(|at| {
            let v = at.kind.sub();
            let ast = at.kind.body();
            // a constant-level predicate's effects run once, as TLC builds the tableau
            // (`check_tableau`), and never again as its liveness checker evaluates the atom
            let again = v.is_some() || Self::reads_state(g, ast, &at.env, &mut Vec::new());
            let runs =
                g.runs_effects(ast, &at.env) || v.is_some_and(|v| g.runs_effects(v, &at.env));
            (runs && again).then(|| at.label.clone())
        });

        // state predicates share one staging, as the invariants do
        let mut cx = Cx::on("s");
        let mut seen: std::collections::HashSet<crate::stage::Stmt> = Default::default();
        // each ENABLED atom searches its action from a staging of its own, which starts from
        // the state's variables read once here rather than reading them again per atom
        if self
            .state
            .iter()
            .any(|a| matches!(a.kind, AtomKind::Enabled { .. }))
        {
            let lay = g
                .layout
                .as_ref()
                .ok_or("liveness lowered before the layout")?;
            for (n, _) in &lay.vars {
                g.read_var(&mut cx, n)?;
            }
        }
        let mut state = Vec::new();
        let enabled_before = g.enabled_staged.get();
        for (k, at) in self.state.iter().enumerate() {
            let first = cx.checks.len();
            cx.check_floor = first;
            // the emitter evaluates an atom only where its tableau node reaches it, so it
            // carries the checks of every value it reads, even one an earlier atom staged
            cx.check_owner = crate::stage::CheckOwner::Atom(k);
            let lowered = match at.kind {
                // a value that is no Boolean is TLC's error evaluating the predicate, raised
                // after earlier checks (such as encoding overflows) and only where it is none
                AtomKind::Pred(ast) => match g
                    .ev(&mut cx, &at.env, ast)
                    .and_then(|v| g.expect_cond(&mut cx, v))
                {
                    Ok(holds) => {
                        let oks: Vec<(Root, Kind)> = cx.checks[first..]
                            .iter()
                            .filter(|(_, k)| *k != Kind::Constrained)
                            .map(|(c, k)| (Root::from(c), *k))
                            .collect();
                        Ok((Root::from(&holds), oks))
                    }
                    // an error TLC raises evaluating the predicate, which stops the run on the
                    // state where the predicate is evaluated; keep earlier checks ahead of it
                    Err(m) if m.is_tlc_error() => {
                        let mut oks: Vec<(Root, Kind)> = cx.checks[first..]
                            .iter()
                            .filter(|(_, k)| *k != Kind::Constrained)
                            .map(|(c, k)| (Root::from(c), *k))
                            .collect();
                        let raise = if crate::stage::is_unassigned_prime(&m) {
                            Raise::Undefined
                        } else {
                            Raise::Core
                        };
                        oks.push((Root::from(false), Kind::Error(raise)));
                        Ok((Root::from(true), oks))
                    }
                    Err(m) => Err(m),
                },
                AtomKind::Enabled { act, sub: v } => {
                    let mut base = Cx::on("s");
                    base.cache = cx.cache.clone();
                    base.cursor = Some(g.loop_cursor());
                    base.witness = true;
                    // TLC searches A with its ENABLED walk, which takes every conjunct as an
                    // action even once A assigns every variable, so a witness whose step
                    // leaves v unchanged moves the search on to A's next branch; only the
                    // first action of a composition switches to the successor walk
                    base.walk = crate::stage::Walk::Enabled;
                    base.live = true;
                    // an instance substitutes into the action before the ENABLED its code
                    // states sees it, primes excepted, as for `ENABLED` itself
                    base.fresh = g.inst_scope.get(&(act as *const Ast as usize)).cloned();
                    base.enabled_at = g.round.frames.frames_made();
                    for st in &cx.stmts {
                        seen.insert(st.clone());
                    }
                    action(g, at, v, base, Form::Enabled, &mut cx, &mut seen)
                }
                _ => unreachable!("a step atom among the state atoms"),
            };
            let (h, oks) = lowered.map_err(|m| format!("{}: {m}", at.label))?;
            state.push((h, oks));
        }
        let state_stmts = cx.stmts.into_vec();

        let lay = g
            .layout
            .as_ref()
            .ok_or("liveness lowered before the layout")?;
        let mut step = Vec::new();
        for at in &self.step {
            let mut base = Cx::on("s");
            base.cursor = Some(g.loop_cursor());
            base.live = true;
            base.step = true;
            for (n, l) in &lay.vars {
                let v = g.read_lay(&mut base, crate::stage::ReadSource::Next, l)?;
                base.assigns.insert(n.clone(), v);
            }
            let (v, form) = match at.kind {
                AtomKind::Angle { sub, .. } => (sub, Form::Angle),
                AtomKind::Square { sub, .. } | AtomKind::Implied { sub, .. } => (sub, Form::Square),
                _ => unreachable!("a state atom among the step atoms"),
            };
            let mut acc_cx = Cx::on("s");
            let mut seen = Default::default();
            let (h, oks) = action(g, at, v, base, form, &mut acc_cx, &mut seen)
                .map_err(|m| format!("{}: {m}", at.label))?;
            step.push((acc_cx.stmts.into_vec(), h, oks));
        }

        let temporal: Vec<(String, Tf)> = self
            .temporal
            .iter()
            .map(|t| (t.name.clone(), t.f.clone()))
            .collect();
        let inits: Vec<usize> = self.inits.iter().map(|(_, k)| *k).collect();
        let actions: Vec<usize> = self.actions.iter().map(|(_, k)| *k).collect();
        let plan = frontend::assemble(
            &PlanInput {
                state_atoms: self.state.len(),
                step_atoms: &self.step,
                temporal: &temporal,
                assume: &assume,
                fair: &fair,
                leading_state: &inits,
                extra_step: &actions,
            },
            &mut || Ok(()),
        )?;
        // TLC stops on these as it builds the tableau, as tier 0 refuses them: an assumption
        // holding an action outside []<> or <>[], and assumptions that leave every check FALSE,
        // its tautology, which a count of the PROPERTYs folding to TRUE does not see
        if assume.iter().any(Tf::has_illegal_step) {
            return Err(
                "SPECIFICATION: temporal formulas containing actions must be of forms <>[]A or []<>A"
                    .into(),
            );
        }
        if plan.tautology && !self.tautology() {
            return Err(
                "PROPERTYs whose liveness formula folds to FALSE with the SPECIFICATION's \
                 assumptions, which TLC refuses as a tautology"
                    .into(),
            );
        }
        let st_map: HashMap<usize, usize> = plan
            .state_order
            .iter()
            .enumerate()
            .map(|(i, &k)| (k, i))
            .collect();
        let sp_map: HashMap<usize, usize> = plan
            .step_order
            .iter()
            .enumerate()
            .map(|(i, &k)| (k, i))
            .collect();
        // a cycle through the orbits need not be a cycle of any behavior, and fairness can hold
        // on an orbit's cycle that no behavior's meets, so the host checks these over every
        // state unless asked to check them over the orbits, as TLC does
        // (`host/src/liveness.rs`); the CLI says which and why
        let under_symmetry = (symmetry && !plan.checks.is_empty()).then(|| UnderSymmetry {
            tableau: plan.tableau_props.clone(),
        });
        let mut lowered_state: Vec<StateAtom> =
            plan.state_order.iter().map(|&k| state[k].clone()).collect();
        let mut names: Vec<String> = plan
            .state_order
            .iter()
            .map(|&k| self.state[k].label.clone())
            .collect();
        // each state predicate of a tableau node that is a junction, evaluated whole as TLC
        // evaluates it, with its own short-circuit
        for (i, c) in plan.schedule.compounds.iter().enumerate() {
            lowered_state.push(compound(&lowered_state, c));
            names.push(format!("tableau node predicate {i}"));
        }
        names.extend(plan.step_order.iter().map(|&k| self.step[k].label.clone()));
        let fair = plan.fair;
        let checks: Vec<(String, Tableau)> = plan
            .checks
            .into_iter()
            .map(|c| (c.property, c.tableau))
            .collect();
        let mut by_prop: HashMap<&str, usize> = HashMap::new();
        for (n, _) in &checks {
            *by_prop.entry(n.as_str()).or_default() += 1;
        }
        let mut props: Vec<&str> = by_prop.keys().copied().collect();
        props.sort();
        for p in props {
            notes.push(format!(
                "PROPERTY {p}: {} liveness checks over the state graph",
                by_prop[p]
            ));
        }
        for (n, _) in &self.actions {
            notes.push(format!("PROPERTY {n}: [][A]_v checked on every step"));
        }
        for (n, _) in &self.inits {
            notes.push(format!(
                "PROPERTY {n}: state predicate checked on the initial states"
            ));
        }
        if !fair.is_empty() {
            notes.push(format!(
                "fairness: {} WF and {} SF constraints",
                fair.iter().filter(|f| !f.strong).count(),
                fair.iter().filter(|f| f.strong).count()
            ));
        }
        let searches = g.enabled_staged.get() != enabled_before
            || self
                .state
                .iter()
                .any(|at| matches!(at.kind, AtomKind::Enabled { .. }));
        let graph_st: BTreeSet<usize> = plan.graph_state.iter().copied().collect();
        let init_only = (0..lowered_state.len())
            .map(|k| k < plan.state_order.len() && !graph_st.contains(&k))
            .collect();
        let lc = LiveCode {
            reevaluates_actions: searches || !plan.step_order.is_empty() || !fair.is_empty(),
            state_stmts,
            state: lowered_state,
            step: plan.step_order.iter().map(|&k| step[k].clone()).collect(),
            names,
            fair,
            inits: self
                .inits
                .iter()
                .map(|(n, k)| (n.clone(), st_map[k]))
                .collect(),
            actions: self
                .actions
                .iter()
                .map(|(n, k)| (n.clone(), sp_map[k]))
                .collect(),
            checks,
            tableau_atoms: plan.tableau_atoms,
            init_only,
            solutions: plan.schedule.solutions,
            step_guards: plan.step_guards,
            real_only: plan
                .step_order
                .iter()
                .map(|&k| matches!(self.step[k].kind, AtomKind::Implied { .. }))
                .collect(),
            under_symmetry,
            effectful,
        };
        Ok((lc, notes))
    }

    /// The temporal formula `a` of PROPERTY `name`, its atoms numbered after this one's
    fn translate(&mut self, g: &Gen<'a>, name: &str, a: &'a Ast, env: &Env<'a>) -> R<Tf> {
        let host = GenHost::new(g, self.let_defs.iter().copied());
        let mut atoms = self.take_atoms();
        let f = Translator::new(&host, &mut atoms).formula(name, a, env);
        self.put_atoms(atoms);
        f
    }

    /// The translation's atoms, which [`Self::put_atoms`] gives back
    fn take_atoms(&mut self) -> HostAtoms<'a, GenHost<'_, 'a>> {
        Atoms {
            state: std::mem::take(&mut self.state),
            step: std::mem::take(&mut self.step),
        }
    }

    fn put_atoms(&mut self, atoms: HostAtoms<'a, GenHost<'_, 'a>>) {
        self.state = atoms.state;
        self.step = atoms.step;
    }
}

/// The staged state atom of the tableau node predicate `c`, over the atoms `atoms` staged
/// before it: the left literal's value and checks, then the right's, whose checks hold only
/// where the left does not decide the junction, as TLC skips its evaluation there
fn compound(atoms: &[StateAtom], c: &Compound) -> StateAtom {
    let lit = |l: u32| -> (Root, &[(crate::stage::Root, Kind)]) {
        let (h, oks) = &atoms[(l >> 1) as usize];
        let v = if l & 1 == 1 { h.clone() } else { h.not() };
        (v, oks)
    };
    let (lv, loks) = lit(c.parts[0]);
    let (rv, roks) = lit(c.parts[1]);
    // the right literal is read only where the left is true in a conjunction, false in a
    // disjunction
    let reached = if c.and { lv.clone() } else { lv.not() };
    let mut oks: AtomChecks = loks.to_vec();
    oks.extend(
        roks.iter()
            .map(|(ok, k)| (reached.not().binary(BinOp::Or, ok), *k)),
    );
    let op = if c.and { BinOp::And } else { BinOp::Or };
    (lv.binary(op, rv), oks)
}

/// TLC's error where evaluating a constant part of the tableau surely raises one, a check
/// that folds to FALSE such as `Assert(FALSE, msg)`'s; a check whose reach depends on what is
/// still unknown is left to the formula
fn raised(cx: &Cx) -> R<()> {
    if cx.checks.iter().any(|(c, k)| c == "false" && k.raises()) {
        return Err(crate::univ::Fault::eval(
            "evaluating a constant part of the formula raises TLC's error",
        ));
    }
    Ok(())
}

/// The bodies of the LET definitions without parameters a tableau translation has entered:
/// TLC binds those as definitions (`OpDefNode`) and a call's arguments as `LazyValue`s, and
/// translates them differently, though the generator binds both lazily
#[derive(Default)]
struct LetBodies(RefCell<HashSet<usize>>);

impl LetBodies {
    /// `translate`'s result, the definitions of `a` noted first where it is a LET
    fn entering<T>(&self, a: &Ast, translate: impl FnOnce() -> T) -> T {
        if let Ast::Let(defs, _) = a {
            let bodies = defs.iter().filter(|d| d.params.is_empty());
            self.0
                .borrow_mut()
                .extend(bodies.map(|d| &d.body as *const Ast as usize));
        }
        translate()
    }

    /// Whether `a` is a name `env` binds to a call's argument rather than to a LET definition
    fn is_argument(&self, a: &Ast, env: &Env<'_>) -> bool {
        let Ast::Ident(n) = a else {
            return false;
        };
        match lookup(env, n) {
            Some(Bind::Lazy(b, ..)) => !self.0.borrow().contains(&(*b as *const Ast as usize)),
            _ => false,
        }
    }
}
