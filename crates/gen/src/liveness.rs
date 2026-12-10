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

use crate::cv::{CV, EVAL_ERROR, R};
use crate::stage::Raise;
use crate::stage::{Bind, Cx, Env, Gen, Kind, V, lookup, witness_groups};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use warpspec_syntax::lower::Ast;
use warpspec_trace::gen_meta::UnderSymmetry;

/// Why TLC fails to build the liveness tableau of a temporal formula, each with TLC's own
/// message (`Liveness.astToLive`), which the CLI reads back to give TLC's message code
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TableauError {
    /// A constant part that is no Boolean (`EC.TLC_EXPECTED_VALUE`), with the expression as
    /// SANY prints it: a numeral's image, else its source location (`line a, col b to line c,
    /// col d of module M`), falling back to TLC's value where no source span is known
    NotBoolean(String),
    /// `<><<A>>_v` under no `[]` (`EC.TLC_LIVE_WRONG_FORMULA_FORMAT`)
    ActionForm,
    /// `x \div 0` in a constant part (`EC.TLC_MODULE_DIVISION_BY_ZERO`), which TLC frames
    /// inside the EvalException it reports as its general error
    DivisionByZero,
    /// Any other error evaluating a constant part, as the generator words it, which TLC
    /// reports as an EvalException
    Eval(String),
}

impl TableauError {
    /// TLC's words for `NotBoolean`, before the expression
    pub const NOT_BOOLEAN: &str = "TLC expected a boolean value, but did not find one. ";
    /// TLC's words for `ActionForm`
    pub const ACTION_FORM: &str =
        "Temporal formulas containing actions must be of forms <>[]A or []<>A.";
    /// TLC's words for `DivisionByZero`
    pub const DIVISION_BY_ZERO: &str = "The second argument of \\div is 0.";

    /// The error of a constant part that is the value `v`, no Boolean, written as `a`
    fn not_boolean(g: &Gen<'_>, a: &Ast, v: &CV) -> Self {
        Self::NotBoolean(match a {
            Ast::Num(n) => n.to_string(),
            _ => g.expr_loc(a).unwrap_or_else(|| v.to_string()),
        })
    }
}

/// An evaluation error the generator raised, as TLC reports it building the tableau
impl From<String> for TableauError {
    fn from(m: String) -> Self {
        let div = crate::cv::eval_message(&m)
            .and_then(|r| r.strip_prefix(crate::stage::INT_UNDEFINED))
            .is_some_and(|r| r.ends_with(" \\div 0"));
        if div {
            Self::DivisionByZero
        } else {
            Self::Eval(m)
        }
    }
}

impl std::fmt::Display for TableauError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotBoolean(e) => write!(f, "{}{e}", Self::NOT_BOOLEAN),
            Self::ActionForm => f.write_str(Self::ACTION_FORM),
            Self::DivisionByZero => f.write_str(Self::DIVISION_BY_ZERO),
            Self::Eval(m) => f.write_str(m),
        }
    }
}

/// What building the tableau gives, or TLC's error doing so
type TR<T> = Result<T, TableauError>;

/// A temporal formula in negation normal form over the model's atoms
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Tf {
    Bool(bool),
    /// A state atom, or its negation
    State(usize, bool),
    /// A step atom, or its negation
    Step(usize, bool),
    And(Vec<Tf>),
    Or(Vec<Tf>),
    Always(Box<Tf>),
    Eventually(Box<Tf>),
}

impl Tf {
    /// The conjunction of `xs`, flattened in operand order and with constants folded
    pub fn and(xs: Vec<Tf>) -> Tf {
        let mut out: Vec<Tf> = Vec::new();
        let mut push = |x: Tf| {
            if !out.contains(&x) {
                out.push(x);
            }
        };
        for x in xs {
            match x {
                Tf::Bool(true) => {}
                Tf::Bool(false) => return Tf::Bool(false),
                Tf::And(ys) => ys.into_iter().for_each(&mut push),
                x => push(x),
            }
        }
        match out.len() {
            0 => Tf::Bool(true),
            1 => out.pop().unwrap(),
            _ => Tf::And(out),
        }
    }

    /// The disjunction of `xs`, flattened in operand order and with constants folded
    pub fn or(xs: Vec<Tf>) -> Tf {
        let mut out: Vec<Tf> = Vec::new();
        let mut push = |x: Tf| {
            if !out.contains(&x) {
                out.push(x);
            }
        };
        for x in xs {
            match x {
                Tf::Bool(false) => {}
                Tf::Bool(true) => return Tf::Bool(true),
                Tf::Or(ys) => ys.into_iter().for_each(&mut push),
                x => push(x),
            }
        }
        match out.len() {
            0 => Tf::Bool(false),
            1 => out.pop().unwrap(),
            _ => Tf::Or(out),
        }
    }

    pub fn always(x: Tf) -> Tf {
        match x {
            // [][]P is []P; TLC (`LNAll.simplify`) never folds []TRUE or []FALSE to a Boolean
            x @ Tf::Always(_) => x,
            x => Tf::Always(Box::new(x)),
        }
    }

    pub fn eventually(x: Tf) -> Tf {
        match x {
            // <><>P is <>P; TLC (`LNEven.simplify`) never folds <>TRUE or <>FALSE to a Boolean
            x @ Tf::Eventually(_) => x,
            x => Tf::Eventually(Box::new(x)),
        }
    }

    /// The negation, in negation normal form
    pub fn neg(&self) -> Tf {
        match self {
            Tf::Bool(b) => Tf::Bool(!b),
            Tf::State(a, p) => Tf::State(*a, !p),
            Tf::Step(a, p) => Tf::Step(*a, !p),
            Tf::And(xs) => Tf::or(xs.iter().map(Tf::neg).collect()),
            Tf::Or(xs) => Tf::and(xs.iter().map(Tf::neg).collect()),
            Tf::Always(x) => Tf::eventually(x.neg()),
            Tf::Eventually(x) => Tf::always(x.neg()),
        }
    }

    /// The formula with the atoms whose value is a constant replaced by it, and renumbered
    /// through `st` and `sp`
    fn fold(&self, st: &[Result<usize, bool>], sp: &[Result<usize, bool>]) -> Tf {
        match self {
            Tf::Bool(b) => Tf::Bool(*b),
            Tf::State(a, p) => match st[*a] {
                Ok(i) => Tf::State(i, *p),
                Err(b) => Tf::Bool(b == *p),
            },
            Tf::Step(a, p) => match sp[*a] {
                Ok(i) => Tf::Step(i, *p),
                Err(b) => Tf::Bool(b == *p),
            },
            Tf::And(xs) => Tf::and(xs.iter().map(|x| x.fold(st, sp)).collect()),
            Tf::Or(xs) => Tf::or(xs.iter().map(|x| x.fold(st, sp)).collect()),
            Tf::Always(x) => Tf::always(x.fold(st, sp)),
            Tf::Eventually(x) => Tf::eventually(x.fold(st, sp)),
        }
    }

    fn atoms(&self, st: &mut BTreeSet<usize>, sp: &mut BTreeSet<usize>) {
        match self {
            Tf::Bool(_) => {}
            Tf::State(a, _) => {
                st.insert(*a);
            }
            Tf::Step(a, _) => {
                sp.insert(*a);
            }
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.atoms(st, sp)),
            Tf::Always(x) | Tf::Eventually(x) => x.atoms(st, sp),
        }
    }

    /// Whether TLC checks this formula without a tableau: each term of its disjunctive normal
    /// form is a conjunction of `[]<>A` and `<>[]A` for non-temporal A, which TLC turns into
    /// conditions on the cycles of the state graph itself
    fn tableau_free(&self) -> bool {
        let flat = |x: &Tf| !matches!(x, Tf::Always(_) | Tf::Eventually(_)) && x.non_temporal();
        match self {
            Tf::Bool(_) => true,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().all(Tf::tableau_free),
            Tf::Always(x) => matches!(&**x, Tf::Eventually(y) if flat(y)),
            Tf::Eventually(x) => matches!(&**x, Tf::Always(y) if flat(y)),
            Tf::State(..) | Tf::Step(..) => false,
        }
    }

    fn non_temporal(&self) -> bool {
        match self {
            Tf::Bool(_) | Tf::State(..) | Tf::Step(..) => true,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().all(Tf::non_temporal),
            Tf::Always(_) | Tf::Eventually(_) => false,
        }
    }

    fn has_step(&self) -> bool {
        match self {
            Tf::Step(..) => true,
            Tf::Bool(_) | Tf::State(..) => false,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(Tf::has_step),
            Tf::Always(x) | Tf::Eventually(x) => x.has_step(),
        }
    }

    /// Whether `self` (a negated formula in NNF) contains an action (`Tf::Step`) inside a
    /// tableau conjunct, i.e. outside a top-level DNF conjunct `<>[]A` or `[]<>A` with
    /// non-temporal `A`. TLC rejects such formulas during setup
    /// (`EC.TLC_LIVE_WRONG_FORMULA_FORMAT`, exit 255).
    fn has_illegal_step(&self) -> bool {
        match self {
            Tf::Bool(_) | Tf::State(..) => false,
            Tf::And(xs) | Tf::Or(xs) => xs.iter().any(Tf::has_illegal_step),
            Tf::Eventually(x) if matches!(&**x, Tf::Always(y) if y.non_temporal()) => false,
            Tf::Always(x) if matches!(&**x, Tf::Eventually(y) if y.non_temporal()) => false,
            other => other.has_step(),
        }
    }

    /// Atoms in `self` in left-to-right order, encoded as `atom << 1 | step`
    fn ordered_atoms(&self, out: &mut Vec<u32>) {
        match self {
            Tf::Bool(_) => {}
            Tf::State(a, _) => push_uniq(out, (*a as u32) << 1),
            Tf::Step(a, _) => push_uniq(out, ((*a as u32) << 1) | 1),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.ordered_atoms(out)),
            Tf::Always(x) | Tf::Eventually(x) => x.ordered_atoms(out),
        }
    }

    /// State atoms in `self` in left-to-right order
    fn ordered_state_atoms(&self, out: &mut Vec<u32>) {
        match self {
            Tf::State(a, _) => push_uniq(out, *a as u32),
            Tf::Bool(_) | Tf::Step(..) => {}
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.ordered_state_atoms(out)),
            Tf::Always(x) | Tf::Eventually(x) => x.ordered_state_atoms(out),
        }
    }

    /// The state atoms TLC's tableau reads: those outside the `<>[]x` and `[]<>x` disjuncts'
    /// conjuncts, with x free of temporal operators, which TLC checks without a tableau on the
    /// states it explores (`Liveness.classifyExpr`). TLC tests a tableau node against each
    /// successor as Next generates it, which under VIEW need not be the state its view stands for
    fn tableau_atoms(&self, out: &mut BTreeSet<usize>) {
        match self {
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.tableau_atoms(out)),
            Tf::Eventually(x) if matches!(&**x, Tf::Always(y) if y.non_temporal()) => {}
            Tf::Always(x) if matches!(&**x, Tf::Eventually(y) if y.non_temporal()) => {}
            x => x.atoms(out, &mut BTreeSet::new()),
        }
    }
    fn disjuncts(self) -> Vec<Tf> {
        match self {
            Tf::Or(xs) => xs,
            Tf::Bool(false) => Vec::new(),
            x => vec![x],
        }
    }

    fn eventualities(&self, out: &mut BTreeSet<Tf>) {
        match self {
            Tf::Eventually(x) => {
                out.insert(self.clone());
                x.eventualities(out);
            }
            Tf::Always(x) => x.eventualities(out),
            Tf::And(xs) | Tf::Or(xs) => xs.iter().for_each(|x| x.eventualities(out)),
            _ => {}
        }
    }
}

/// Where a conjunct of a PROPERTY sits
#[derive(Clone)]
struct Site {
    /// The name TLC reports a check this conjunct becomes by, the one
    /// `SpecProcessor.processConfigProps` threads down: the PROPERTY's own name, then where
    /// each conjunct or `\A` body it enters is written, or the name of each definition or
    /// operator it unfolds
    by: String,
    /// How many conjunctions, quantifiers and names deep it is
    depth: u32,
}

impl Site {
    /// The conjunct or `\A` body `a` of the conjunct sitting here, named where it is written
    fn below(&self, g: &Gen<'_>, property: &str, a: &Ast) -> R<Site> {
        Ok(Site {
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
    })
}

/// The name TLC reports a violated `[]p` by: p itself when p is a bare name, one step only,
/// be it a definition, variable, constant, operator parameter, LET or bound name, or TRUE and
/// FALSE, else `by`, the name the `[]` was reached under
pub fn always_name<'s>(by: &'s str, p: &'s Ast) -> &'s str {
    match p {
        Ast::Ident(n) => n,
        Ast::Bool(true) => "TRUE",
        Ast::Bool(false) => "FALSE",
        _ => by,
    }
}

/// A literal as the host reads it: `atom << 2 | step << 1 | positive`
fn lit(step: bool, atom: usize, pos: bool) -> u32 {
    ((atom as u32) << 2) | (u32::from(step) << 1) | u32::from(pos)
}

/// One tableau node: whether a behavior may start in it, the literals that must hold at its
/// position (state literals on the state, step literals on the step out of it), and the nodes
/// that may follow it
pub struct TNode {
    pub init: bool,
    pub lits: Vec<u32>,
    pub succ: Vec<usize>,
}

/// A generalized Büchi automaton for one check: an accepting run visits every set in `accept`
/// infinitely often
pub struct Tableau {
    pub nodes: Vec<TNode>,
    pub accept: Vec<Vec<usize>>,
    /// Index of the empty accepting sink node (`old = {}, next = {}`), matching TLC's
    /// `TBGraphNode.isAccepting()` for safety-temporal properties when the spec has no fairness
    pub safety_sink: Option<usize>,
}

/// The most tableau nodes one check may have
const MAX_NODES: usize = 4096;

/// The tableau of `f`, by the expansion of Gerth, Peled, Vardi and Wolper with `<>x` read as
/// `TRUE U x` and `[]x` as `FALSE R x`
pub fn tableau(f: &Tf) -> R<Tableau> {
    #[derive(Clone)]
    struct P {
        incoming: BTreeSet<usize>,
        new: BTreeSet<Tf>,
        old: BTreeSet<Tf>,
        next: BTreeSet<Tf>,
    }
    // node i of `done` has id i + 1; id 0 stands for the start
    let mut done: Vec<P> = Vec::new();
    let mut stack = vec![P {
        incoming: BTreeSet::from([0]),
        new: BTreeSet::from([f.clone()]),
        old: BTreeSet::new(),
        next: BTreeSet::new(),
    }];
    while let Some(mut q) = stack.pop() {
        let Some(eta) = q.new.pop_first() else {
            if let Some(r) = done.iter_mut().find(|r| r.old == q.old && r.next == q.next) {
                r.incoming.extend(q.incoming);
            } else {
                if done.len() >= MAX_NODES {
                    return Err(format!(
                        "the tableau of a liveness check has more than {MAX_NODES} nodes"
                    ));
                }
                let next = q.next.clone();
                done.push(q);
                stack.push(P {
                    incoming: BTreeSet::from([done.len()]),
                    new: next,
                    old: BTreeSet::new(),
                    next: BTreeSet::new(),
                });
            }
            continue;
        };
        if q.old.contains(&eta) {
            stack.push(q);
            continue;
        }
        match &eta {
            Tf::Bool(false) => {}
            Tf::Bool(true) => {
                q.old.insert(eta);
                stack.push(q);
            }
            Tf::State(a, p) | Tf::Step(a, p) => {
                let negated = match &eta {
                    Tf::State(..) => Tf::State(*a, !p),
                    _ => Tf::Step(*a, !p),
                };
                if !q.old.contains(&negated) {
                    q.old.insert(eta);
                    stack.push(q);
                }
            }
            Tf::And(xs) => {
                for x in xs {
                    if !q.old.contains(x) {
                        q.new.insert(x.clone());
                    }
                }
                q.old.insert(eta);
                stack.push(q);
            }
            Tf::Or(xs) => {
                for x in xs {
                    let mut q1 = q.clone();
                    if !q1.old.contains(x) {
                        q1.new.insert(x.clone());
                    }
                    q1.old.insert(eta.clone());
                    stack.push(q1);
                }
            }
            Tf::Eventually(x) => {
                // x now, or <>x from the next position on
                let mut q1 = q.clone();
                if !q1.old.contains(&**x) {
                    q1.new.insert((**x).clone());
                }
                q1.old.insert(eta.clone());
                stack.push(q1);
                q.next.insert(eta.clone());
                q.old.insert(eta);
                stack.push(q);
            }
            Tf::Always(x) => {
                if !q.old.contains(&**x) {
                    q.new.insert((**x).clone());
                }
                q.next.insert(eta.clone());
                q.old.insert(eta);
                stack.push(q);
            }
        }
    }
    let mut nodes: Vec<TNode> = done
        .iter()
        .map(|p| TNode {
            init: p.incoming.contains(&0),
            lits: p
                .old
                .iter()
                .filter_map(|x| match x {
                    Tf::State(a, b) => Some(lit(false, *a, *b)),
                    Tf::Step(a, b) => Some(lit(true, *a, *b)),
                    _ => None,
                })
                .collect(),
            succ: Vec::new(),
        })
        .collect();
    for (j, p) in done.iter().enumerate() {
        for &i in &p.incoming {
            if i > 0 {
                nodes[i - 1].succ.push(j);
            }
        }
    }
    let mut evs = BTreeSet::new();
    f.eventualities(&mut evs);
    let mut accept = Vec::new();
    for ev in &evs {
        let Tf::Eventually(x) = ev else {
            unreachable!()
        };
        let set: Vec<usize> = (0..done.len())
            .filter(|&j| !done[j].old.contains(ev) || done[j].old.contains(&**x))
            .collect();
        // a set holding every node constrains nothing
        if set.len() < done.len() && !accept.contains(&set) {
            accept.push(set);
        }
    }
    let state_only = nodes.iter().all(|n| n.lits.iter().all(|&l| l & 2 == 0));
    let safety_sink = if state_only {
        done.iter()
            .position(|p| p.old.is_empty() && p.next.is_empty())
    } else {
        None
    };
    Ok(Tableau {
        nodes,
        accept,
        safety_sink,
    })
}

/// How a formula reads the behavior, SANY's level
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Level {
    /// a constant or state predicate
    State,
    /// reads primed variables
    Action,
    /// has a temporal operator
    Temporal,
}

/// What an atom tests
#[derive(Clone, Copy)]
pub enum AtomKind<'a> {
    /// a state predicate, the atom's formula
    Pred,
    /// `ENABLED <<A>>_v` for the atom's action A and this v
    Enabled(&'a Ast),
    /// the step `<<A>>_v`
    Angle(&'a Ast),
    /// the step `[A]_v`
    Box(&'a Ast),
    /// a PROPERTY's `[][A]_v` conjunct, `A \/ UNCHANGED v` checked on each transition
    Implied(&'a Ast),
}

/// An atom: a state predicate or an action, the scope it is evaluated in, and what it tests
pub struct Atom<'a> {
    pub ast: &'a Ast,
    pub kind: AtomKind<'a>,
    pub env: Env<'a>,
    pub label: String,
}

/// One fairness constraint of the SPECIFICATION: strong or weak, its `ENABLED <<A>>_v` state
/// atom and its `<<A>>_v` step atom
#[derive(Clone)]
pub struct Fair {
    pub strong: bool,
    pub enabled: usize,
    pub step: usize,
}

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
    /// SPECIFICATION conjuncts that constrain behaviors as fairness does but are not WF or SF,
    /// such as `<>[][A]_v`, conjoined into every check
    pub assume: Vec<Tf>,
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
pub type StepAtom = (Vec<crate::stage::Stmt>, String, Vec<(String, Kind)>);

/// A state atom over `LiveCode::state_stmts`: its value, and the checks that must hold for it
/// to be defined, each with the kind of failure it stands for, in the order it evaluates them
pub type StateAtom = (String, Vec<(String, Kind)>);

/// One TLC `OrderOfSolution`, matching `Liveness.processLiveness` and `LiveCheck`:
/// its `checkAction` atoms (`atom << 1 | step`, 0 for a state atom and 1 for a step atom),
/// its `checkState` state atoms, and its particle tableau nodes (the first `init_nodes`
/// initial), each an ordered list of state literals `atom << 1 | positive`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Solution {
    pub action: Vec<u32>,
    pub state: Vec<u32>,
    pub init_nodes: usize,
    pub nodes: Vec<Vec<u32>>,
}

fn push_uniq(out: &mut Vec<u32>, v: u32) {
    if !out.contains(&v) {
        out.push(v);
    }
}

/// DNF expansion of `f` (matching TLC `LNConj.toDNF` / `LNDisj.toDNF`), preserving operand
/// order, with a cap so pathological formulas fail cleanly instead of exhausting memory
fn to_dnf(f: &Tf) -> R<Vec<Vec<Tf>>> {
    match f {
        Tf::Bool(false) => Ok(Vec::new()),
        Tf::Bool(true) => Ok(vec![Vec::new()]),
        Tf::Or(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.extend(to_dnf(x)?);
                if out.len() > MAX_NODES {
                    return Err(format!("liveness DNF has more than {MAX_NODES} disjuncts"));
                }
            }
            Ok(out)
        }
        Tf::And(xs) => {
            let mut acc: Vec<Vec<Tf>> = vec![Vec::new()];
            for x in xs {
                let rhs = to_dnf(x)?;
                if rhs.is_empty() {
                    return Ok(Vec::new());
                }
                let mut next =
                    Vec::with_capacity(acc.len().saturating_mul(rhs.len()).min(MAX_NODES + 1));
                for a in &acc {
                    for b in &rhs {
                        let mut c = a.clone();
                        for t in b {
                            if !c.contains(t) {
                                c.push(t.clone());
                            }
                        }
                        next.push(c);
                        if next.len() > MAX_NODES {
                            return Err(format!(
                                "liveness DNF has more than {MAX_NODES} disjuncts"
                            ));
                        }
                    }
                }
                acc = next;
            }
            Ok(acc)
        }
        x => Ok(vec![vec![x.clone()]]),
    }
}

/// A binary particle-tableau formula, matching TLC's `TBPar` / `TBGraph` (`LiveExprNode` in
/// positive form with `LNNext`)
#[derive(Clone, Debug, PartialEq, Eq)]
enum PForm {
    Bool(bool),
    State(usize, bool),
    Step(usize, bool),
    And(Box<PForm>, Box<PForm>),
    Or(Box<PForm>, Box<PForm>),
    Always(Box<PForm>),
    Eventually(Box<PForm>),
    Next(Box<PForm>),
}

impl PForm {
    /// Converts `f` into TLC's binary form (`LNConj.makeBinary` / `LNDisj.makeBinary`),
    /// splitting multi-way junctions at `len / 2` to match TLC's expansion order
    fn make_binary(f: &Tf) -> Self {
        fn split(xs: &[Tf], conj: bool) -> PForm {
            debug_assert!(!xs.is_empty());
            if xs.len() == 1 {
                return PForm::make_binary(&xs[0]);
            }
            let mid = xs.len() / 2;
            let l = Box::new(split(&xs[..mid], conj));
            let r = Box::new(split(&xs[mid..], conj));
            if conj {
                PForm::And(l, r)
            } else {
                PForm::Or(l, r)
            }
        }
        match f {
            Tf::Bool(b) => PForm::Bool(*b),
            Tf::State(a, p) => PForm::State(*a, *p),
            Tf::Step(a, p) => PForm::Step(*a, *p),
            Tf::And(xs) => split(xs, true),
            Tf::Or(xs) => split(xs, false),
            Tf::Always(x) => PForm::Always(Box::new(Self::make_binary(x))),
            Tf::Eventually(x) => PForm::Eventually(Box::new(Self::make_binary(x))),
        }
    }
}

/// Builds TLC's particle tableau (`TBGraph.java`, `TBPar.java`, `TBGraphNode.java`) for `tf`,
/// returning `(init_nodes, nodes)` where each node is its ordered `statePreds` as
/// `(atom << 1) | positive`
fn tb_graph(tf: &Tf) -> R<(usize, Vec<Vec<u32>>)> {
    fn par_eq(a: &[PForm], b: &[PForm]) -> bool {
        a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
    }
    fn locally_consistent(par: &[PForm]) -> bool {
        for (i, x) in par.iter().enumerate() {
            match x {
                PForm::Bool(false) => return false,
                PForm::State(a, p) if par[i + 1..].contains(&PForm::State(*a, !*p)) => {
                    return false;
                }
                _ => {}
            }
        }
        true
    }
    fn positive_closure(init: &[PForm]) -> Vec<PForm> {
        let mut stack: Vec<PForm> = init.to_vec();
        let mut res: Vec<PForm> = Vec::new();
        while let Some(ln) = stack.pop() {
            match &ln {
                PForm::State(a, false) => stack.push(PForm::State(*a, true)),
                PForm::Step(a, false) => stack.push(PForm::Step(*a, true)),
                PForm::Next(body) => {
                    let b = (**body).clone();
                    res.push(ln);
                    stack.push(b);
                }
                PForm::Eventually(body) | PForm::Always(body) => {
                    let b = (**body).clone();
                    let nxt = PForm::Next(Box::new(ln.clone()));
                    res.push(ln);
                    res.push(nxt);
                    stack.push(b);
                }
                PForm::And(l, r) | PForm::Or(l, r) => {
                    let (l, r) = ((**l).clone(), (**r).clone());
                    res.push(ln);
                    stack.push(l);
                    stack.push(r);
                }
                PForm::State(_, true) | PForm::Step(_, true) | PForm::Bool(_) => res.push(ln),
            }
        }
        res
    }
    fn closure(
        terms: Vec<PForm>,
        alphas: &[(PForm, PForm, PForm)],
        betas: &[(PForm, PForm, PForm)],
        out: &mut Vec<Vec<PForm>>,
    ) -> R<()> {
        if !locally_consistent(&terms) {
            return Ok(());
        }
        let mut t = terms;
        let orig_len = t.len();
        // alpha expansion (TBPar.java:134)
        let mut i = 0;
        while i < t.len() {
            let pair = match &t[i] {
                PForm::Always(body) => {
                    Some(((**body).clone(), PForm::Next(Box::new(t[i].clone()))))
                }
                PForm::And(l, r) => Some(((**l).clone(), (**r).clone())),
                _ => None,
            };
            if let Some((k1, k2)) = pair {
                if !t.contains(&k1) {
                    t.push(k1);
                }
                if !t.contains(&k2) {
                    t.push(k2);
                }
            }
            i += 1;
        }
        // alpha^-1 closure (TBPar.java:159)
        loop {
            let mut changed = false;
            for (a, b, c) in alphas {
                if t.contains(b) && t.contains(c) && !t.contains(a) {
                    t.push(a.clone());
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if t.len() > orig_len && !locally_consistent(&t) {
            return Ok(());
        }
        // beta expansion (TBPar.java:180)
        for i in 0..t.len() {
            let pair = match &t[i] {
                PForm::Eventually(body) => {
                    Some(((**body).clone(), PForm::Next(Box::new(t[i].clone()))))
                }
                PForm::Or(l, r) => Some(((**l).clone(), (**r).clone())),
                _ => None,
            };
            if let Some((k1, k2)) = pair
                && !t.contains(&k1)
                && !t.contains(&k2)
            {
                let mut t1 = t.clone();
                t1.push(k1);
                closure(t1, alphas, betas, out)?;
                let mut t2 = t;
                t2.push(k2);
                closure(t2, alphas, betas, out)?;
                return Ok(());
            }
        }
        // beta^-1 closure (TBPar.java:199)
        for (a, b, c) in betas {
            if (t.contains(b) || t.contains(c)) && !t.contains(a) {
                t.push(a.clone());
                return closure(t, alphas, betas, out);
            }
        }
        if !out.iter().any(|p| par_eq(p, &t)) {
            if out.len() >= MAX_NODES {
                return Err(format!(
                    "the tableau of a liveness check has more than {MAX_NODES} nodes"
                ));
            }
            out.push(t);
        }
        Ok(())
    }
    fn particle_closure(init: Vec<PForm>) -> R<Vec<Vec<PForm>>> {
        let pos = positive_closure(&init);
        let mut alphas = Vec::new();
        let mut betas = Vec::new();
        for ln in &pos {
            match ln {
                PForm::Always(body) => {
                    alphas.push((
                        ln.clone(),
                        (**body).clone(),
                        PForm::Next(Box::new(ln.clone())),
                    ));
                }
                PForm::And(l, r) => alphas.push((ln.clone(), (**l).clone(), (**r).clone())),
                PForm::Eventually(body) => {
                    betas.push((
                        ln.clone(),
                        (**body).clone(),
                        PForm::Next(Box::new(ln.clone())),
                    ));
                }
                PForm::Or(l, r) => betas.push((ln.clone(), (**l).clone(), (**r).clone())),
                _ => {}
            }
        }
        let mut out = Vec::new();
        closure(init, &alphas, &betas, &mut out)?;
        Ok(out)
    }

    let root = PForm::make_binary(tf);
    let mut pars = particle_closure(vec![root])?;
    let init_cnt = pars.len();
    let mut i = 0;
    while i < pars.len() {
        let imps: Vec<PForm> = pars[i]
            .iter()
            .filter_map(|ln| match ln {
                PForm::Next(body) => Some((**body).clone()),
                _ => None,
            })
            .collect();
        let succs = particle_closure(imps)?;
        for s in succs {
            if !pars.iter().any(|p| par_eq(p, &s)) {
                if pars.len() >= MAX_NODES {
                    return Err(format!(
                        "the tableau of a liveness check has more than {MAX_NODES} nodes"
                    ));
                }
                pars.push(s);
            }
        }
        i += 1;
    }
    let mut nodes: Vec<Vec<u32>> = Vec::new();
    let mut init_nodes = 0usize;
    for (idx, par) in pars.into_iter().enumerate() {
        let preds: Vec<u32> = par
            .into_iter()
            .filter_map(|ln| match ln {
                PForm::State(a, pos) => Some(((a as u32) << 1) | u32::from(pos)),
                _ => None,
            })
            .collect();
        if preds.is_empty() || nodes.contains(&preds) {
            continue;
        }
        nodes.push(preds);
        if idx < init_cnt {
            init_nodes += 1;
        }
    }
    Ok((init_nodes, nodes))
}

/// Builds TLC's `OrderOfSolution[]` schedule (`Liveness.processLiveness`) over the compacted
/// atom indices, grouping DNF disjuncts by their tableau formula `tf`
fn build_solutions(fair: &[Fair], checks_tf: &[Tf]) -> R<Vec<Solution>> {
    #[derive(Default)]
    struct Pem {
        ae_action: Vec<u32>,
        ae_state: Vec<u32>,
        ea_action: Vec<u32>,
        tfs: Vec<Tf>,
    }
    let mut tfbin: Vec<Option<Tf>> = Vec::new();
    let mut pembin: Vec<Vec<Pem>> = Vec::new();
    for f in checks_tf {
        for conj in to_dnf(f)? {
            let mut pem = Pem::default();
            for c in conj {
                if let Tf::Eventually(inner) = &c
                    && let Tf::Always(body) = &**inner
                    && body.non_temporal()
                {
                    body.ordered_atoms(&mut pem.ea_action);
                } else if let Tf::Always(inner) = &c
                    && let Tf::Eventually(body) = &**inner
                    && body.non_temporal()
                {
                    if body.has_step() {
                        body.ordered_atoms(&mut pem.ae_action);
                    } else {
                        body.ordered_state_atoms(&mut pem.ae_state);
                    }
                } else {
                    pem.tfs.push(c);
                }
            }
            let tf = match pem.tfs.len() {
                0 => None,
                1 => Some(pem.tfs.pop().unwrap()),
                _ => Some(Tf::And(std::mem::take(&mut pem.tfs))),
            };
            let idx = match tfbin.iter().position(|t| *t == tf) {
                Some(j) => j,
                None => {
                    tfbin.push(tf);
                    pembin.push(Vec::new());
                    tfbin.len() - 1
                }
            };
            pembin[idx].push(pem);
        }
    }
    let mut solutions = Vec::with_capacity(tfbin.len());
    for (tf, pems) in tfbin.into_iter().zip(pembin) {
        let mut action = Vec::new();
        let mut state = Vec::new();
        // SPECIFICATION's WF/SF fairness precedes the property conjuncts in TLC's livespec /\ ~prop
        for f in fair {
            push_uniq(&mut action, (f.enabled as u32) << 1);
            push_uniq(&mut action, ((f.step as u32) << 1) | 1);
        }
        for pem in pems {
            for a in pem.ae_action {
                push_uniq(&mut action, a);
            }
            for s in pem.ae_state {
                push_uniq(&mut state, s);
            }
            for a in pem.ea_action {
                push_uniq(&mut action, a);
            }
        }
        let (init_nodes, nodes) = match tf {
            Some(tf) => tb_graph(&tf)?,
            None => (0, Vec::new()),
        };
        solutions.push(Solution {
            action,
            state,
            init_nodes,
            nodes,
        });
    }
    Ok(solutions)
}

/// The lowered liveness section of a model
#[derive(Default)]
pub struct LiveCode {
    /// statements shared by the state atoms, over `s`
    pub state_stmts: Vec<crate::stage::Stmt>,
    /// each state atom
    pub state: Vec<StateAtom>,
    /// each step atom
    pub step: Vec<StepAtom>,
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
) -> R<(String, Vec<(String, Kind)>)> {
    match at.kind {
        AtomKind::Implied(v) => action(g, at, v, base, Form::Square, out, seen),
        _ => Err(format!("{}: not a [][A]_v conjunct", at.label)),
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
) -> R<(String, Vec<(String, Kind)>)> {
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
                    Err(m) if m.starts_with(EVAL_ERROR) => {
                        g.check(
                            &mut b,
                            "false".into(),
                            crate::stage::eval_error_check_kind(&m),
                        );
                        None
                    }
                    Err(m) => return Err(m),
                };
                match same {
                    None => V::C(CV::Bool(false)),
                    Some(sv) => {
                        let moved = g.not(&mut b, sv)?;
                        if matches!(moved, V::C(CV::Bool(false))) {
                            V::C(CV::Bool(false))
                        } else {
                            let av = match g.reached_with(&mut b, &moved, true, |b| {
                                let av = g.ev(b, &at.env, at.ast)?;
                                g.expect_bool(b, av)
                            }) {
                                Ok(Some(av)) => av,
                                Ok(None) => V::C(CV::Bool(false)),
                                Err(m) if m.starts_with(EVAL_ERROR) => {
                                    g.check(
                                        &mut b,
                                        "false".into(),
                                        crate::stage::eval_error_check_kind(&m),
                                    );
                                    V::C(CV::Bool(false))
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
                    Err(m) if m.starts_with(EVAL_ERROR) => {
                        g.check(
                            &mut b,
                            "false".into(),
                            crate::stage::eval_error_check_kind(&m),
                        );
                        None
                    }
                    Err(m) => return Err(m),
                };
                match av {
                    None => V::C(CV::Bool(false)),
                    Some(av) if matches!(av, V::C(CV::Bool(true))) => av,
                    Some(av) => {
                        let same =
                            match g.reached_with(&mut b, &av, false, |b| g.ev(b, &at.env, unch)) {
                                Ok(Some(sv)) => sv,
                                Ok(None) => V::C(CV::Bool(false)),
                                Err(m) if m.starts_with(EVAL_ERROR) => {
                                    g.check(
                                        &mut b,
                                        "false".into(),
                                        crate::stage::eval_error_check_kind(&m),
                                    );
                                    V::C(CV::Bool(false))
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
                        .map(|(ok, k)| (format!("({ok})"), *k)),
                );
                return Ok((code(v)?, oks));
            }
            // Fall back to branch enumeration only when Boolean staging hits a non-eval limit
            // (such as a runtime quantifier over more members than a Boolean atom unrolls) and
            // no enumerated branch can raise an error out of TLC's left-to-right order.
            Err(m) => step_ev_err = Some(m),
        }
    }
    let mut acc = V::C(CV::Bool(false));
    let mut moved = V::C(CV::Bool(true));
    if form == Form::Angle {
        let mut b = base.clone();
        let same = g.ev(&mut b, &at.env, unch)?;
        merge(out, seen, &b.stmts);
        oks.extend(
            b.checks
                .iter()
                .filter(|(ok, k)| *k != Kind::Constrained && ok != "true")
                .map(|(ok, k)| (format!("({ok})"), *k)),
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
            oks.extend(checks.into_iter().map(|(c, k)| (format!("({c})"), k)));
            acc = g.or(out, acc, found)?;
            continue;
        }
        let (Some(b), Some((error_only, changed))) = (group.into_iter().next(), flat.next()) else {
            return Err("a liveness branch lost in grouping".into());
        };
        merge(out, seen, &b.stmts);
        let mut gd = V::C(CV::Bool(true));
        for c in b.pre.iter().chain(&b.post) {
            gd = g.and(out, gd, V::B(c.clone()))?;
        }
        // each check is `!(guard) || (ok)`, so it is wrapped whole before the checks are
        // joined with `&&`, or a later check's guard would bind to an earlier one's `ok`
        oks.extend(
            g.witness_checks(out, &b, &gd, &open)?
                .into_iter()
                .map(|(c, k)| (format!("({c})"), k)),
        );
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
                .map(|(ok, k)| (format!("(!({open}) || ({ok}))"), *k)),
        );
        acc = g.or(out, acc, same)?;
    }
    Ok((code(acc)?, oks))
}

/// The level of what TLC's liveness setup makes of a formula (`LiveExprNode.getLevel`)
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum SetupLevel {
    /// Evaluated once at setup; as what `sany_level` gives, at most a state predicate, which
    /// `setup_leaf` evaluates only where its bound is constant too
    Constant,
    State,
    Action,
    Temporal,
}

/// Calls the setup walk expands within one another, past which it gives up
const SETUP_DEPTH: u32 = 256;

/// TLC's `Liveness.astToLive` over `a`, part of the PROPERTY or SPECIFICATION `name`: the level of what it makes of `a`,
/// having evaluated each part of constant level it reaches. It translates the boolean and
/// temporal connectives, a quantifier over a constant domain, the branch of an IF a constant
/// guard picks, and the body of a call; anything else, and a connective whose translation is
/// not temporal, it takes whole at its level
fn setup_walk<'a>(
    g: &Gen<'a>,
    name: &str,
    a: &'a Ast,
    env: &Env<'a>,
    depth: u32,
) -> Result<SetupLevel, SetupStop> {
    use SetupLevel::{Action, Constant, State, Temporal};
    if depth > SETUP_DEPTH {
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
        Ast::If(c, x, y) => {
            if let Some(b) = setup_guard(g, c, env) {
                return walk(if b { x } else { y }, env);
            }
            let l = walk(c, env)?;
            let l = l.max(walk(x, env)?);
            whole(l.max(walk(y, env)?))
        }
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

/// SANY's level of `a`, with a state predicate taken as possibly constant
fn sany_level<'a>(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> SetupLevel {
    match Live::level(g, a, env) {
        Level::State => SetupLevel::Constant,
        Level::Action => SetupLevel::Action,
        Level::Temporal => SetupLevel::Temporal,
    }
}

/// `a` taken whole at level `l`: TLC evaluates it once where its level is constant and so is
/// its bound (`getLevelBound`), and leaves it to the states otherwise
fn setup_leaf<'a>(
    g: &Gen<'a>,
    name: &str,
    a: &'a Ast,
    env: &Env<'a>,
    l: SetupLevel,
) -> Result<SetupLevel, SetupStop> {
    if l != SetupLevel::Constant || !bound_constant(g, a, env) {
        return Ok(l.max(SetupLevel::State));
    }
    let mut cx = Cx::default();
    let (v, runs) = g.rt.probe(|| g.ev(&mut cx, env, a));
    let clean = cx.checks.is_empty() && cx.stmts.is_empty();
    let raises = |error: TableauError| SetupStop::Raises {
        property: name.to_string(),
        error,
    };
    if runs {
        return Err(SetupStop::Unsupported(format!(
            "PROPERTY {name}: a constant part of it runs TLC's TLCGet, TLCSet, Print or PrintT"
        )));
    }
    if let Err(m) = &v
        && m.starts_with(EVAL_ERROR)
    {
        return Err(raises(m.clone().into()));
    }
    // a constant's guards fold away, so an error check that is simply false, such as
    // `Assert(FALSE, msg)`'s, is one TLC raises evaluating it
    raised(&cx).map_err(|m| raises(m.into()))?;
    match v {
        Ok(V::C(CV::Bool(_))) if clean => Ok(SetupLevel::Constant),
        // TLC's TLC_EXPECTED_VALUE
        Ok(V::C(c)) if clean => Err(raises(TableauError::not_boolean(g, a, &c))),
        Ok(v) => Err(SetupStop::Unsupported(format!(
            "PROPERTY {name}: a constant part of it is not a constant boolean to the generator: {v:?}"
        ))),
        Err(m) => Err(SetupStop::Unsupported(format!("PROPERTY {name}: {m}"))),
    }
}

/// The branch of an IF whose guard `c` TLC's liveness setup evaluates to a constant boolean
fn setup_guard<'a>(g: &Gen<'a>, c: &'a Ast, env: &Env<'a>) -> Option<bool> {
    if !bound_constant(g, c, env) {
        return None;
    }
    let mut cx = Cx::default();
    let (v, runs) = g.rt.probe(|| g.ev(&mut cx, env, c));
    match v {
        Ok(V::C(CV::Bool(b))) if !runs && cx.checks.is_empty() && cx.stmts.is_empty() => Some(b),
        _ => None,
    }
}

/// Whether TLC's bound on the level of `a` (`getLevelBound`) is constant: it reaches no
/// variable, prime, UNCHANGED, ENABLED, composition, temporal operator, TLCGet or TLCSet,
/// through the definitions it uses and every argument of its calls, whether or not the callee
/// reads it
fn bound_constant<'a>(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> bool {
    fn go<'a>(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        seen: &mut HashMap<String, (bool, bool)>,
        ops: &mut std::collections::HashSet<usize>,
    ) -> bool {
        match a {
            Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) | Ast::Temporal(..) => {
                return false;
            }
            Ast::Bin(op, ..) if *op == crate::act::CDOT => return false,
            Ast::Ident(n) | Ast::Apply(n, _) => {
                let constant = match lookup(env, n) {
                    Some(Bind::Val(_) | Bind::At(_)) => true,
                    // an operator reached again within itself adds nothing
                    Some(Bind::Lazy(b, e, _) | Bind::Op(_, _, b, e)) => {
                        let (b, e) = (*b, e.clone());
                        !ops.insert(b as *const Ast as usize) || go(g, b, &e, seen, ops)
                    }
                    None if g.vars.contains(n) => false,
                    None => !crate::reach(g.subst.get(n).map_or(n, String::as_str), g, seen).1,
                };
                if !constant {
                    return false;
                }
            }
            _ => {}
        }
        warpspec_syntax::lower::children(a)
            .into_iter()
            .all(|c| go(g, c, env, seen, ops))
    }
    go(g, a, env, &mut HashMap::new(), &mut Default::default())
}

/// The code of a staged boolean, a constant or a runtime one
fn stage_bool(v: &V) -> R<String> {
    code(v.clone())
}
fn code(v: V) -> R<String> {
    match v {
        V::C(CV::Bool(b)) => Ok(b.to_string()),
        V::B(c) => Ok(c),
        v => Err(format!("not a boolean: {v:?}")),
    }
}

impl<'a> Live<'a> {
    fn state_atom(
        &mut self,
        ast: &'a Ast,
        kind: AtomKind<'a>,
        env: &Env<'a>,
        label: String,
    ) -> usize {
        self.state.push(Atom {
            ast,
            kind,
            env: env.clone(),
            label,
        });
        self.state.len() - 1
    }

    fn step_atom(
        &mut self,
        ast: &'a Ast,
        kind: AtomKind<'a>,
        env: &Env<'a>,
        label: String,
    ) -> usize {
        self.step.push(Atom {
            ast,
            kind,
            env: env.clone(),
            label,
        });
        self.step.len() - 1
    }

    /// The level of `a`: an action reads primes, a temporal formula has a temporal operator,
    /// and `ENABLED` of an action is a state predicate
    pub(crate) fn level(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> Level {
        /// What a walk enters, by address: a call site, or the body a name is bound to or
        /// defined as, which can be one AST with a call site, as an argument that is a call
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Entered {
            Call(usize),
            Body(usize),
        }
        /// What is being walked, innermost last, which a recursion meets again, and the level
        /// of each definition without parameters walked so far, which reads nothing from
        /// where it is used
        #[derive(Default)]
        struct Walked {
            active: Vec<Entered>,
            defs: HashMap<usize, Level>,
        }
        fn walk<'a>(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>, w: &mut Walked) -> Level {
            let kids = |w: &mut Walked| {
                warpspec_syntax::lower::children(a)
                    .into_iter()
                    .map(|c| walk(g, c, env, w))
                    .max()
                    .unwrap_or(Level::State)
            };
            // `b` in `e` at `key`, unless a recursion is walking it already
            let nested = |w: &mut Walked, key: Entered, b: &'a Ast, e: &Env<'a>| {
                if w.active.contains(&key) {
                    return None;
                }
                w.active.push(key);
                let l = walk(g, b, e, w);
                w.active.pop();
                Some(l)
            };
            match a {
                // ENABLED <<A>>_v: <<A>>_v is an action under its subscript
                Ast::Temporal("ENABLED", xs) => match xs.as_slice() {
                    [Ast::Temporal("<<>>_", ys)] if ys.len() == 2 => {
                        match walk(g, &ys[0], env, w).max(walk(g, &ys[1], env, w)) {
                            Level::Temporal => Level::Temporal,
                            _ => Level::State,
                        }
                    }
                    _ => match kids(w) {
                        Level::Temporal => Level::Temporal,
                        _ => Level::State,
                    },
                },
                // `[A]_v` and `<<A>>_v` are actions, unless A or v is temporal
                Ast::BoxAction(..) | Ast::Temporal("<<>>_", _) => kids(w).max(Level::Action),
                Ast::Temporal(..) => Level::Temporal,
                Ast::Prime(_) | Ast::Unchanged(_) => kids(w).max(Level::Action),
                // SANY's level of a call is its body's with the arguments in place of the
                // parameters, so an argument the body never reads adds nothing. A call site
                // already being walked is a recursive call, which its arguments' level stands
                // for; the same operator called again elsewhere, as in an argument, is not
                Ast::Apply(n, args) if let Ok(Some((b, e))) = g.user_call(env, n, args) => {
                    nested(w, Entered::Call(a as *const Ast as usize), b, &e)
                        .unwrap_or_else(|| kids(w))
                }
                // SANY levels a LET as its body, reaching only the definitions it calls
                Ast::Let(defs, body) => walk(g, body, &g.bind_let(env, defs), w),
                Ast::Ident(n) | Ast::Apply(n, _) => {
                    let mut l = kids(w);
                    match lookup(env, n) {
                        Some(Bind::Lazy(b, e, _)) | Some(Bind::Op(_, _, b, e)) => {
                            let (b, e) = (*b, e.clone());
                            let key = Entered::Body(b as *const Ast as usize);
                            l = l.max(nested(w, key, b, &e).unwrap_or(l));
                        }
                        Some(Bind::Val(_) | Bind::At(_)) => {}
                        None if g.vars.contains(n) => {}
                        None => {
                            let name = g.subst.get(n.as_str()).map(|s| s.as_str()).unwrap_or(n);
                            if let Some(d) = g.defs.get(name) {
                                let k = &d.body as *const Ast as usize;
                                let body = match w.defs.get(&k) {
                                    Some(&l) => Some(l),
                                    None => nested(w, Entered::Body(k), &d.body, &None),
                                };
                                if let Some(b) = body {
                                    w.defs.insert(k, b);
                                    l = l.max(b);
                                }
                            }
                        }
                    }
                    l
                }
                _ => kids(w),
            }
        }
        walk(g, a, env, &mut Walked::default())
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
            Ast::Apply(n, args) => g.user_call(env, n, args)?,
            Ast::Let(defs, body) => Some((&**body, g.bind_let(env, defs))),
            _ => None,
        })
    }

    /// Adds `[]p`, for a state predicate p reached under the name `by`, as an invariant
    fn always(&mut self, by: &str, p: &'a Ast, env: &Env<'a>) {
        self.invs
            .push((always_name(by, p).to_string(), p, env.clone()));
    }

    /// The scopes of a bounded quantifier over constant domains
    fn instances(
        g: &Gen<'a>,
        env: &Env<'a>,
        bounds: &'a [warpspec_syntax::lower::Bound],
    ) -> R<Vec<Env<'a>>> {
        let mut cx = Cx::default();
        let combos = g.bindings(&mut cx, env, bounds)?;
        let mut out = Vec::new();
        for (e, guard, _) in combos {
            if !matches!(guard, V::C(CV::Bool(true)))
                || !cx.stmts.is_empty()
                || !cx.checks.is_empty()
            {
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
            by: name.to_string(),
            depth: 0,
        };
        self.conjunct(g, name, at, a, env)
    }

    /// Whether TLC finds a `\A` over no values as it splits a PROPERTY into what it checks,
    /// through its conjuncts, the bounded `\A`s it unrolls and the definitions it calls, at
    /// any level, which it refuses as a tautology (`SpecProcessor.processConfigProps`)
    pub fn empty_forall(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> bool {
        Self::empty_forall_in(g, a, env, 0)
    }

    fn empty_forall_in(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>, depth: usize) -> bool {
        // TLC does not unroll a recursive operator here
        if depth > 256 {
            return false;
        }
        match a {
            Ast::And(xs) => xs
                .iter()
                .any(|x| Self::empty_forall_in(g, x, env, depth + 1)),
            Ast::Quant(true, bounds, body) => match Self::instances(g, env, bounds) {
                Ok(all) => {
                    all.is_empty()
                        || all
                            .iter()
                            .any(|e| Self::empty_forall_in(g, body, e, depth + 1))
                }
                Err(_) => false,
            },
            Ast::Ident(_) | Ast::Apply(..) | Ast::Let(..) => match Self::unfold(g, a, env) {
                Ok(Some((b, e))) => Self::empty_forall_in(g, b, &e, depth + 1),
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether PROPERTY formula `a` has a conjunct TLC checks on its liveness tableau, which
    /// it builds only for those (`Spec.livenessIsTrue`): one of temporal level that is not
    /// `[][A]_v`, an action it checks on each step, or `[]P` of a state predicate, an
    /// invariant. Its `\A`s are taken to range over some value, as one over none is refused
    /// before this, and nothing is evaluated
    pub fn has_temporal_conjunct(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> bool {
        Self::temporal_conjunct_in(g, a, env, 0)
    }

    fn temporal_conjunct_in(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>, depth: usize) -> bool {
        // a recursive operator is not unrolled, as TLC keeps it whole
        if depth > 256 {
            return Self::level(g, a, env) == Level::Temporal;
        }
        if Self::level(g, a, env) != Level::Temporal {
            return false;
        }
        match a {
            Ast::And(xs) => xs
                .iter()
                .any(|x| Self::temporal_conjunct_in(g, x, env, depth + 1)),
            Ast::Quant(true, _, body) => Self::temporal_conjunct_in(g, body, env, depth + 1),
            Ast::Temporal("[]", xs) if xs.len() == 1 => match &xs[0] {
                Ast::BoxAction(..) => false,
                p => Self::level(g, p, env) != Level::State,
            },
            _ => match Self::unfold(g, a, env) {
                Ok(Some((b, e))) => Self::temporal_conjunct_in(g, b, &e, depth + 1),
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
        held: &dyn Fn(&str) -> Option<CV>,
    ) -> Option<Refused> {
        Self::refused_in(g, a, env, held, 0).err()
    }

    fn refused_in(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        held: &dyn Fn(&str) -> Option<CV>,
        depth: usize,
    ) -> Result<(), Refused> {
        // TLC does not unroll a recursive operator here
        if depth > 256 {
            return Ok(());
        }
        let value = |n: &str, v: CV| match v {
            CV::Bool(true) => Ok(()),
            CV::Bool(false) => Err(Refused::False(n.to_string())),
            v => Err(Refused::Equals(n.to_string(), v.to_string())),
        };
        match a {
            Ast::And(xs) => xs
                .iter()
                .try_for_each(|x| Self::refused_in(g, x, env, held, depth + 1)),
            Ast::Bool(b) => value(if *b { "TRUE" } else { "FALSE" }, CV::Bool(*b)),
            Ast::Quant(true, bounds, body) => match Self::instances(g, env, bounds) {
                Ok(all) if all.is_empty() => Err(Refused::EmptyForall),
                Ok(all) => all
                    .iter()
                    .try_for_each(|e| Self::refused_in(g, body, e, held, depth + 1)),
                Err(_) => Ok(()),
            },
            Ast::Ident(n) if lookup(env, n).is_none() && !g.vars.contains(n) => match held(n) {
                Some(v) => value(n, v),
                None => match Self::unfold(g, a, env) {
                    Ok(Some((b, e))) => Self::refused_in(g, b, &e, held, depth + 1),
                    _ => Ok(()),
                },
            },
            Ast::Ident(_) | Ast::Apply(..) | Ast::Let(..) => match Self::unfold(g, a, env) {
                Ok(Some((b, e))) => Self::refused_in(g, b, &e, held, depth + 1),
                _ => Ok(()),
            },
            _ => Ok(()),
        }
    }

    /// One conjunct of PROPERTY `name`, sitting at `at`
    fn conjunct(&mut self, g: &Gen<'a>, name: &str, at: Site, a: &'a Ast, env: &Env<'a>) -> R<()> {
        // TLC overflows its stack on a recursive definition here
        if at.depth > 64 {
            return Err(format!(
                "PROPERTY {name}: its definitions name each other more than 64 deep"
            ));
        }
        let level = Self::level(g, a, env);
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
                Err(m) if level == Level::Temporal => {
                    // TLC computes the domain as it builds the tableau, and stops on its error
                    if m.starts_with(crate::cv::EVAL_ERROR) {
                        self.tlc_error
                            .get_or_insert_with(|| (name.to_string(), m.clone().into()));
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
                // checks whole
                let java = matches!(a, Ast::Ident(n) | Ast::Apply(n, _)
                    if lookup(env, n).is_none()
                        && g.java_defs.contains(g.subst.get(n).unwrap_or(n)));
                if !java && let Some((b, e)) = Self::unfold(g, a, env)? {
                    let by = match self.def_name(g, a, env) {
                        Some(def) => def.to_string(),
                        None => at.by,
                    };
                    let at = Site {
                        by,
                        depth: at.depth + 1,
                    };
                    return self.conjunct(g, name, at, b, &e);
                }
            }
        }
        let by = at.by.as_str();
        if self.split == Split::SafetyOnly {
            if let Ast::Temporal("[]", xs) = a
                && let [p] = xs.as_slice()
                && Self::level(g, p, env) == Level::State
            {
                self.always(by, p, env);
            }
            return Ok(());
        }
        match level {
            Level::State => {
                let k =
                    self.state_atom(a, AtomKind::Pred, env, format!("{name}: initial predicate"));
                self.inits.push((by.to_string(), k));
            }
            // TLC refuses an action-level PROPERTY conjunct as it reads the cfg
            // (SpecProcessor.processConfigProps, TLC_CONFIG_PROPERTY_ACTION_LEVEL*)
            Level::Action => {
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
                ));
            }
            Level::Temporal => match a {
                Ast::Temporal("[]", xs) if xs.len() == 1 => match &xs[0] {
                    Ast::BoxAction(act, v) => {
                        let k = self.step_atom(
                            act,
                            AtomKind::Implied(v),
                            env,
                            format!("{name}: [A]_v"),
                        );
                        self.actions.push((by.to_string(), k));
                    }
                    p if Self::level(g, p, env) == Level::State => self.always(by, p, env),
                    _ => self.temporal_conjunct(g, name, a, env)?,
                },
                _ => self.temporal_conjunct(g, name, a, env)?,
            },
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
        if self.temporal.is_empty() {
            return Ok(());
        }
        for (a, env) in &self.fair_src {
            setup_walk(g, spec, a, env, 0)?;
        }
        for t in &self.temporal {
            setup_walk(g, &t.name, t.src, &t.env, 0)?;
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
        match Self::tlc_live(g, a, env, 0) {
            Ok((Some(true), _, _)) => self.tlc_true += 1,
            Ok((_, _, tf)) => live_tf = Some(tf),
            Err(m) => {
                self.tlc_error.get_or_insert_with(|| (name.to_string(), m));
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
        let f = self.tr(g, name, a, env)?;
        if f.neg().has_illegal_step() {
            self.tlc_error
                .get_or_insert_with(|| (name.to_string(), TableauError::ActionForm));
            return Err(format!(
                "PROPERTY {name}: temporal formulas containing actions must be of forms <>[]A or []<>A"
            ));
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
        Self::tlc_live(g, a, &None, 0).err()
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
        let live = |x: &'a Ast, e: &Env<'a>| Self::tlc_live(g, x, e, depth + 1);
        // a node whose parts all stay below temporal level is one atom, as TLC rebuilds it
        let node = |kids: Vec<(Option<bool>, Level, Tf)>, and: bool| {
            let level = kids.iter().map(|k| k.1).max().unwrap_or(Level::State);
            if level < Level::Temporal {
                return atom(a, env);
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
            Ast::Label(x) => live(x, env),
            Ast::And(xs) => node(xs.iter().map(|x| live(x, env)).collect::<TR<_>>()?, true),
            Ast::Or(xs) => node(xs.iter().map(|x| live(x, env)).collect::<TR<_>>()?, false),
            Ast::Not(x) => match live(x, env)? {
                (b, Level::Temporal, tf) => Ok((b.map(|b| !b), Level::Temporal, tf.neg())),
                _ => atom(a, env),
            },
            Ast::Bin("=>", p, q) => node(vec![not(live(p, env)?), live(q, env)?], false),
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
                    let (_, _, tf) = live(x, env)?;
                    Ok((None, Level::Temporal, Tf::always(tf)))
                }
            },
            Ast::Temporal("<>", xs) if xs.len() == 1 => match &xs[0] {
                Ast::Temporal("<<>>_", zs) if zs.len() == 2 => {
                    Ok((None, Level::Temporal, Tf::eventually(Tf::Step(0, true))))
                }
                x => {
                    let (_, _, tf) = live(x, env)?;
                    Ok((None, Level::Temporal, Tf::eventually(tf)))
                }
            },
            Ast::Temporal("~>", xs) if xs.len() == 2 => {
                let (_, _, p) = live(&xs[0], env)?;
                let (_, _, q) = live(&xs[1], env)?;
                Ok((
                    None,
                    Level::Temporal,
                    Tf::always(Tf::or(vec![p.neg(), Tf::eventually(q)])),
                ))
            }
            Ast::Temporal(kind @ ("WF" | "SF"), xs) if xs.len() == 2 => {
                let taken = Tf::always(Tf::eventually(Tf::Step(0, true)));
                let off = if *kind == "WF" {
                    Tf::always(Tf::eventually(Tf::State(0, false)))
                } else {
                    Tf::eventually(Tf::always(Tf::State(0, false)))
                };
                Ok((None, Level::Temporal, Tf::or(vec![off, taken])))
            }
            Ast::Temporal("<<>>_", _) => Ok((None, Level::Action, Tf::Step(0, true))),
            // TLC builds what `[]`, `<>` and `~>` hold, evaluating its constant parts, and keeps
            // them; a fairness form or `<<A>>_v` is an action and an ENABLED atom, whose
            // subscript is no formula
            Ast::Temporal(op, xs) => {
                if matches!(*op, "[]" | "<>" | "~>") {
                    for x in xs {
                        live(x, env)?;
                    }
                }
                Ok((None, Level::Temporal, Tf::State(0, true)))
            }
            Ast::If(c, t, e) => match Self::tlc_guard(g, c, env)? {
                Some(b) => live(if b { t } else { e }, env),
                // TLC builds both branches of one whose guard reads the state, and stops on a
                // constant part of either that fails, as `IF x = 0 THEN TRUE ELSE 1 \div 0 = 0`
                None => {
                    let (c, t, e) = (live(c, env)?, live(t, env)?, live(e, env)?);
                    let level = c.1.max(t.1).max(e.1);
                    if level < Level::Temporal {
                        return atom(a, env);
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
                Ok(all) => match all.iter().map(|e| live(body, e)).collect::<TR<_>>() {
                    Ok(kids) => node(kids, *univ),
                    Err(_) if Self::level(g, a, env) < Level::Temporal => atom(a, env),
                    Err(m) => Err(m),
                },
                Err(m) if m.starts_with(EVAL_ERROR) => Err(m.into()),
                Err(_) => atom(a, env),
            },
            Ast::Ident(_) | Ast::Apply(..) | Ast::Let(..) => match Self::unfold(g, a, env) {
                Ok(Some((b, e))) => match live(b, &e) {
                    Ok(r @ (_, Level::Temporal, _)) => Ok(r),
                    Ok(_) => atom(a, env),
                    // TLC catches a failure expanding a definition and keeps it as one atom
                    Err(_) if Self::level(g, a, env) < Level::Temporal => atom(a, env),
                    Err(m) => Err(m),
                },
                _ => atom(a, env),
            },
            _ => atom(a, env),
        }
    }

    /// The value of an IF's guard as TLC computes it on no state, which short-circuits as
    /// evaluation does, so `TRUE \/ x = 0` is TRUE; None where it reads a variable, and
    /// TLC's error where it fails or is no Boolean without reading one
    fn tlc_guard(g: &Gen<'a>, c: &'a Ast, env: &Env<'a>) -> TR<Option<bool>> {
        if Self::level(g, c, env) == Level::Temporal {
            return Ok(None);
        }
        let before = g.state_reads.get();
        let mut cx = Cx::default();
        let r = g.ev(&mut cx, env, c);
        if g.state_reads.get() == before {
            raised(&cx)?;
        }
        if g.state_reads.get() != before || !cx.checks.is_empty() || !cx.stmts.is_empty() {
            return Ok(None);
        }
        match r {
            Ok(V::C(CV::Bool(b))) => Ok(Some(b)),
            // TLC builds a guard that is no Boolean as an atom, and stops on it there
            Ok(V::C(v)) => Err(TableauError::not_boolean(g, c, &v)),
            Err(m) if m.starts_with(EVAL_ERROR) => Err(m.into()),
            _ => Ok(None),
        }
    }

    /// `a` as one atom of TLC's tableau: its value when it is constant level, which TLC
    /// computes as it builds the tableau, and otherwise a predicate or action it keeps
    fn tlc_atom(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> TR<(Option<bool>, Level)> {
        let level = Self::level(g, a, env);
        if level == Level::Temporal {
            return Ok((None, Level::Temporal));
        }
        if Self::reads_state(g, a, env, &mut Vec::new()) {
            return Ok((None, level));
        }
        let mut cx = Cx::default();
        let r = g.ev(&mut cx, env, a);
        raised(&cx)?;
        if !cx.checks.is_empty() || !cx.stmts.is_empty() {
            return Ok((None, level));
        }
        match r {
            Ok(V::C(CV::Bool(b))) => Ok((Some(b), Level::State)),
            Ok(V::C(v)) => Err(TableauError::not_boolean(g, a, &v)),
            Err(m) if m.starts_with(EVAL_ERROR) => Err(m.into()),
            _ => Ok((None, level)),
        }
    }

    /// Whether `a` is above constant level as SANY levels it, through the definitions and
    /// operator arguments it reaches: TLC evaluates only a constant-level formula as it builds
    /// the tableau, whatever its value would short-circuit
    pub(crate) fn reads_state(
        g: &Gen<'a>,
        a: &'a Ast,
        env: &Env<'a>,
        seen: &mut Vec<usize>,
    ) -> bool {
        // SANY levels a LET as its body, so a definition the body never calls is never read,
        // and `(LET A == x = 0 IN TRUE) \/ <>P` folds to TRUE (`LetInNode.levelCheck`)
        if let Ast::Let(defs, body) = a {
            return Self::reads_state(g, body, &g.bind_let(env, defs), seen);
        }
        let Some(n) = (match a {
            Ast::Ident(n) | Ast::Apply(n, _) => Some(n),
            _ => None,
        }) else {
            return crate::above_constant_shallow(a)
                || warpspec_syntax::lower::children(a)
                    .into_iter()
                    .any(|c| Self::reads_state(g, c, env, seen));
        };
        let args = match a {
            Ast::Apply(_, xs) => xs.as_slice(),
            _ => &[],
        };
        if args.iter().any(|x| Self::reads_state(g, x, env, seen)) {
            return true;
        }
        match lookup(env, n) {
            Some(Bind::Lazy(b, e, _)) | Some(Bind::Op(_, _, b, e)) => {
                let k = *b as *const Ast as usize;
                if seen.contains(&k) {
                    return false;
                }
                seen.push(k);
                Self::reads_state(g, b, e, seen)
            }
            Some(_) => false,
            None => crate::above_constant(g, a, &mut std::collections::HashSet::new()),
        }
    }

    /// The atoms `ENABLED <<A>>_v` and `<<A>>_v`
    fn fair_atoms(
        &mut self,
        v: &'a Ast,
        act: &'a Ast,
        env: &Env<'a>,
        label: &str,
    ) -> (usize, usize) {
        let en = self.state_atom(
            act,
            AtomKind::Enabled(v),
            env,
            format!("{label}: ENABLED <<A>>_v"),
        );
        let st = self.step_atom(act, AtomKind::Angle(v), env, format!("{label}: <<A>>_v"));
        (en, st)
    }

    /// `a` as a temporal formula; anything outside the supported fragment is an error
    fn tr(&mut self, g: &Gen<'a>, name: &str, a: &'a Ast, env: &Env<'a>) -> R<Tf> {
        if let Ast::Temporal("ENABLED", xs) = a
            && let [Ast::Temporal("<<>>_", ys)] = xs.as_slice()
            && ys.len() == 2
        {
            let k = self.state_atom(
                &ys[0],
                AtomKind::Enabled(&ys[1]),
                env,
                format!("{name}: ENABLED <<A>>_v"),
            );
            return Ok(Tf::State(k, true));
        }
        match Self::level(g, a, env) {
            Level::State => {
                if let Ok((Some(b), _)) = Self::tlc_atom(g, a, env) {
                    return Ok(Tf::Bool(b));
                }
                let n = self.state.len();
                let k = self.state_atom(
                    a,
                    AtomKind::Pred,
                    env,
                    format!("{name}: state predicate {n}"),
                );
                return Ok(Tf::State(k, true));
            }
            Level::Action => {
                return Err(format!(
                    "PROPERTY {name}: an action where a temporal formula is expected; write [][A]_v or <><<A>>_v"
                ));
            }
            Level::Temporal => {}
        }
        let tr1 = |s: &mut Self, x: &'a Ast| s.tr(g, name, x, env);
        Ok(match a {
            Ast::Label(x) => tr1(self, x)?,
            Ast::And(xs) => {
                let mut ys = Vec::new();
                for x in xs {
                    ys.push(tr1(self, x)?);
                }
                Tf::and(ys)
            }
            Ast::Or(xs) => {
                let mut ys = Vec::new();
                for x in xs {
                    ys.push(tr1(self, x)?);
                }
                Tf::or(ys)
            }
            Ast::Not(x) => tr1(self, x)?.neg(),
            Ast::Bin("=>", p, q) => Tf::or(vec![tr1(self, p)?.neg(), tr1(self, q)?]),
            Ast::Temporal("[]", xs) if xs.len() == 1 => match &xs[0] {
                Ast::BoxAction(act, v) => {
                    let k = self.step_atom(act, AtomKind::Box(v), env, format!("{name}: [A]_v"));
                    Tf::always(Tf::Step(k, true))
                }
                // []<><<A>>_v, the one form TLC takes <><<A>>_v in
                Ast::Temporal("<>", ys) if ys.len() == 1 => match &ys[0] {
                    Ast::Temporal("<<>>_", zs) if zs.len() == 2 => {
                        let k = self.step_atom(
                            &zs[0],
                            AtomKind::Angle(&zs[1]),
                            env,
                            format!("{name}: <<A>>_v"),
                        );
                        Tf::always(Tf::eventually(Tf::Step(k, true)))
                    }
                    x => Tf::always(Tf::eventually(tr1(self, x)?)),
                },
                x => Tf::always(tr1(self, x)?),
            },
            Ast::Temporal("<>", xs) if xs.len() == 1 => match &xs[0] {
                Ast::Temporal("<<>>_", zs) if zs.len() == 2 => {
                    let k = self.step_atom(
                        &zs[0],
                        AtomKind::Angle(&zs[1]),
                        env,
                        format!("{name}: <<A>>_v"),
                    );
                    Tf::eventually(Tf::Step(k, true))
                }
                x => Tf::eventually(tr1(self, x)?),
            },
            // P ~> Q is [](P => <>Q)
            Ast::Temporal("~>", xs) if xs.len() == 2 => {
                let p = tr1(self, &xs[0])?;
                let q = tr1(self, &xs[1])?;
                Tf::always(Tf::or(vec![p.neg(), Tf::eventually(q)]))
            }
            Ast::Temporal(kind @ ("WF" | "SF"), xs) if xs.len() == 2 => {
                let (en, st) = self.fair_atoms(&xs[0], &xs[1], env, &format!("{name}: {kind}"));
                let taken = Tf::always(Tf::eventually(Tf::Step(st, true)));
                // WF: []<>~EN \/ []<><<A>>_v; SF: <>[]~EN \/ []<><<A>>_v
                let off = if *kind == "WF" {
                    Tf::always(Tf::eventually(Tf::State(en, false)))
                } else {
                    Tf::eventually(Tf::always(Tf::State(en, false)))
                };
                Tf::or(vec![off, taken])
            }
            Ast::Quant(univ, bounds, body) => {
                let mut ys = Vec::new();
                for e in Self::instances(g, env, bounds)? {
                    ys.push(self.tr(g, name, body, &e)?);
                }
                if *univ { Tf::and(ys) } else { Tf::or(ys) }
            }
            // IF c THEN F ELSE G, with c a state predicate read at the first position
            Ast::If(c, x, y) if Self::level(g, c, env) == Level::State => {
                let mut cx = Cx::default();
                match g.ev(&mut cx, env, c) {
                    Ok(V::C(CV::Bool(true))) if cx.checks.is_empty() => tr1(self, x)?,
                    Ok(V::C(CV::Bool(false))) if cx.checks.is_empty() => tr1(self, y)?,
                    _ => {
                        let c = tr1(self, c)?;
                        let (x, y) = (tr1(self, x)?, tr1(self, y)?);
                        Tf::or(vec![Tf::and(vec![c.clone(), x]), Tf::and(vec![c.neg(), y])])
                    }
                }
            }
            _ => match Self::unfold(g, a, env)? {
                Some((b, e)) => self.tr(g, name, b, &e)?,
                None => {
                    return Err(format!(
                        "PROPERTY {name}: temporal formula outside the supported fragment: {:.200}",
                        format!("{a:?}")
                    ));
                }
            },
        })
    }

    /// Whether TLC's 32-bit `LNN.toDNF` overflows on the SPECIFICATION's strong fairness
    /// constraints (`>= 31` `SF` conjuncts give `2^31 > i32::MAX` DNF clauses).
    pub fn exceeds_tlc_dnf_limit(
        g: &Gen<'a>,
        spec_temporal: &[crate::act::SpecTemporal<'a>],
    ) -> bool {
        fn count<'a>(g: &Gen<'a>, a: &'a Ast, env: &Env<'a>, acc: &mut usize) -> bool {
            if *acc >= 31 {
                return true;
            }
            match a {
                Ast::And(xs) => xs.iter().any(|x| count(g, x, env, acc)),
                Ast::Quant(true, bounds, body) => {
                    let Ok(instances) = Live::instances(g, env, bounds) else {
                        return false;
                    };
                    instances.iter().any(|e| count(g, body, e, acc))
                }
                Ast::Bin("=>", p, q) if Live::level(g, p, env) == Level::State => {
                    let mut cx = Cx::default();
                    if let Ok(V::C(CV::Bool(c))) = g.ev(&mut cx, env, p)
                        && cx.checks.is_empty()
                        && cx.stmts.is_empty()
                    {
                        return c && count(g, q, env, acc);
                    }
                    false
                }
                Ast::Temporal("SF", xs) if xs.len() == 2 => {
                    *acc += 1;
                    *acc >= 31
                }
                Ast::Temporal("WF", xs) if xs.len() == 2 => false,
                _ => match Live::unfold(g, a, env) {
                    Ok(Some((b, e))) => count(g, b, &e, acc),
                    _ => false,
                },
            }
        }
        let mut total = 0usize;
        for t in spec_temporal {
            let (a, env) = match t {
                crate::act::SpecTemporal::Fair((a, e)) => (*a, e.clone()),
                crate::act::SpecTemporal::Unsupported(a, _) => (*a, None),
            };
            if count(g, a, &env, &mut total) {
                return true;
            }
        }
        false
    }

    /// Adds the SPECIFICATION fairness conjunct `a`
    fn fairness(&mut self, g: &Gen<'a>, a: &'a Ast, env: &Env<'a>, out: &mut Vec<Fair>) -> R<()> {
        match a {
            Ast::Label(x) => self.fairness(g, x, env, out),
            Ast::And(xs) => xs.iter().try_for_each(|x| self.fairness(g, x, env, out)),
            Ast::Quant(true, bounds, body) => {
                for e in Self::instances(g, env, bounds)? {
                    self.fairness(g, body, &e, out)?;
                }
                Ok(())
            }
            // `c => F` with `c` constant once the quantifiers are bound: F where c holds
            Ast::Bin("=>", p, q) if Self::level(g, p, env) == Level::State => {
                let mut cx = Cx::default();
                match g.ev(&mut cx, env, p) {
                    Ok(V::C(CV::Bool(c))) if cx.checks.is_empty() && cx.stmts.is_empty() => {
                        if c {
                            self.fairness(g, q, env, out)?;
                        }
                        Ok(())
                    }
                    _ => self.assumption(g, a, env),
                }
            }
            Ast::Temporal(kind @ ("WF" | "SF"), xs) if xs.len() == 2 => {
                let label = format!("fairness {} ({kind})", out.len());
                let (enabled, step) = self.fair_atoms(&xs[0], &xs[1], env, &label);
                out.push(Fair {
                    strong: *kind == "SF",
                    enabled,
                    step,
                });
                Ok(())
            }
            _ => match Self::unfold(g, a, env)? {
                Some((b, e)) => self.fairness(g, b, &e, out),
                None => self.assumption(g, a, env),
            },
        }
    }

    /// Adds the SPECIFICATION conjunct `a`, which is no WF or SF, as an assumption each check
    /// carries
    fn assumption(&mut self, g: &Gen<'a>, a: &'a Ast, env: &Env<'a>) -> R<()> {
        let f = self
            .tr(g, "SPECIFICATION", a, env)
            .map_err(|m| format!("unsupported fairness conjunct in SPECIFICATION: {m}"))?;
        self.assume.push(f);
        Ok(())
    }

    /// The liveness section, staged over the layout `g` now has
    pub fn lower(mut self, g: &Gen<'a>, symmetry: bool) -> R<(LiveCode, Vec<String>)> {
        let mut notes = Vec::new();
        let mut fair = Vec::new();
        if !self.temporal.is_empty() {
            for (a, env) in std::mem::take(&mut self.fair_src) {
                self.fairness(g, a, &env, &mut fair)?;
            }
        }

        let effectful = self.state.iter().chain(&self.step).find_map(|at| {
            let v = match at.kind {
                AtomKind::Pred => None,
                AtomKind::Enabled(v)
                | AtomKind::Angle(v)
                | AtomKind::Box(v)
                | AtomKind::Implied(v) => Some(v),
            };
            // a constant-level predicate's effects run once, as TLC builds the tableau
            // (`check_tableau`), and never again as its liveness checker evaluates the atom
            let again = v.is_some() || Self::reads_state(g, at.ast, &at.env, &mut Vec::new());
            let runs =
                g.runs_effects(at.ast, &at.env) || v.is_some_and(|v| g.runs_effects(v, &at.env));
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
            .any(|a| matches!(a.kind, AtomKind::Enabled(_)))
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
                AtomKind::Pred => match g.ev(&mut cx, &at.env, at.ast) {
                    Ok(v) => {
                        let mut oks: Vec<(String, Kind)> = cx.checks[first..]
                            .iter()
                            .filter(|(_, k)| *k != Kind::Constrained)
                            .map(|(c, k)| (format!("({c})"), *k))
                            .collect();
                        // a value that is no Boolean is TLC's error evaluating the predicate;
                        // keep earlier checks (such as encoding overflows) ahead of it
                        if !crate::stage::may_be_bool(&v) {
                            oks.push(("(false)".to_string(), Kind::Error(Raise::Core)));
                            Ok(("true".to_string(), oks))
                        } else {
                            Ok((code(v)?, oks))
                        }
                    }
                    // an error TLC raises evaluating the predicate, which stops the run on the
                    // state where the predicate is evaluated; keep earlier checks ahead of it
                    Err(m) if m.starts_with(EVAL_ERROR) => {
                        let mut oks: Vec<(String, Kind)> = cx.checks[first..]
                            .iter()
                            .filter(|(_, k)| *k != Kind::Constrained)
                            .map(|(c, k)| (format!("({c})"), *k))
                            .collect();
                        let raise = if crate::stage::is_unassigned_prime(&m) {
                            Raise::Undefined
                        } else {
                            Raise::Core
                        };
                        oks.push(("(false)".to_string(), Kind::Error(raise)));
                        Ok(("true".to_string(), oks))
                    }
                    Err(m) => Err(m),
                },
                AtomKind::Enabled(v) => {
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
                    base.fresh = g.inst_scope.get(&(at.ast as *const Ast as usize)).cloned();
                    base.enabled_at = crate::stage::frames_made();
                    for st in &cx.stmts {
                        seen.insert(st.clone());
                    }
                    action(g, at, v, base, Form::Enabled, &mut cx, &mut seen)
                }
                _ => unreachable!("a step atom among the state atoms"),
            };
            state.push(lowered.map_err(|m| format!("{}: {m}", at.label))?);
        }
        let state_stmts = cx.stmts;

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
                let v = g.read_lay(&mut base, "t", l)?;
                base.assigns.insert(n.clone(), v);
            }
            let (v, form) = match at.kind {
                AtomKind::Angle(v) => (v, Form::Angle),
                AtomKind::Box(v) | AtomKind::Implied(v) => (v, Form::Square),
                _ => unreachable!("a state atom among the step atoms"),
            };
            let mut acc_cx = Cx::on("s");
            let mut seen = Default::default();
            let (h, oks) = action(g, at, v, base, form, &mut acc_cx, &mut seen)
                .map_err(|m| format!("{}: {m}", at.label))?;
            step.push((acc_cx.stmts, h, oks));
        }

        // atoms whose value is constant fold away, and the rest are renumbered
        let fold = |vals: &[StateAtom]| -> Vec<Result<usize, bool>> {
            vals.iter()
                .map(|(h, oks)| match (h.as_str(), oks.is_empty()) {
                    ("true", true) => Err(true),
                    ("false", true) => Err(false),
                    _ => Ok(0),
                })
                .collect()
        };
        let st_fold = fold(&state);
        let sp_vals: Vec<StateAtom> = step
            .iter()
            .map(|(_, h, o)| (h.clone(), o.clone()))
            .collect();
        let sp_fold = fold(&sp_vals);
        // identity numbering for now; the used atoms are compacted below
        let ident = |f: &[Result<usize, bool>]| -> Vec<Result<usize, bool>> {
            f.iter().enumerate().map(|(i, x)| x.map(|_| i)).collect()
        };
        let (st_id, sp_id) = (ident(&st_fold), ident(&sp_fold));

        let assume: Vec<Tf> = self.assume.iter().map(|f| f.fold(&st_id, &sp_id)).collect();
        let mut checks_tf = Vec::new();
        for Temporal { name, f, .. } in &self.temporal {
            let f = f.fold(&st_id, &sp_id);
            for d in f.neg().disjuncts() {
                let mut all = assume.clone();
                all.push(d);
                let conj = Tf::and(all);
                // An atom-free negated temporal branch whose tableau is empty (such as `~<>TRUE =
                // []FALSE`) can never accept a behavior and evaluates no atoms; drop it when there
                // are no fairness constraints whose atoms TLC would still evaluate.
                if fair.is_empty() {
                    let (mut ds, mut dp) = (BTreeSet::new(), BTreeSet::new());
                    conj.atoms(&mut ds, &mut dp);
                    if ds.is_empty() && dp.is_empty() && tableau(&conj)?.nodes.is_empty() {
                        continue;
                    }
                }
                checks_tf.push((name.clone(), conj));
            }
        }
        // the used atoms: those in checks, then fairness (only when a check exists), inits and
        // action properties, which keep even a constant atom so its value is checked
        let mut used_st = BTreeSet::new();
        let mut used_sp = BTreeSet::new();
        for (_, f) in &checks_tf {
            f.atoms(&mut used_st, &mut used_sp);
        }
        if !checks_tf.is_empty() {
            for f in &fair {
                used_st.insert(f.enabled);
                used_sp.insert(f.step);
            }
        }
        let graph_st = used_st.clone();
        for (_, k) in &self.inits {
            used_st.insert(*k);
        }
        for (_, k) in &self.actions {
            used_sp.insert(*k);
        }
        // order initial-predicate atoms first in cfg order so live_state never stops on an
        // ordinary temporal atom before every initial predicate has been evaluated
        let mut ordered_st = Vec::with_capacity(used_st.len());
        let mut seen_st = BTreeSet::new();
        for (_, k) in &self.inits {
            if seen_st.insert(*k) {
                ordered_st.push(*k);
            }
        }
        for &k in &used_st {
            if seen_st.insert(k) {
                ordered_st.push(k);
            }
        }
        let st_map: BTreeMap<usize, usize> = ordered_st
            .iter()
            .enumerate()
            .map(|(i, &k)| (k, i))
            .collect();
        let sp_map: BTreeMap<usize, usize> =
            used_sp.iter().enumerate().map(|(i, &k)| (k, i)).collect();
        let st_re: Vec<Result<usize, bool>> = (0..self.state.len())
            .map(|k| st_map.get(&k).copied().ok_or(false))
            .collect();
        let sp_re: Vec<Result<usize, bool>> = (0..self.step.len())
            .map(|k| sp_map.get(&k).copied().ok_or(false))
            .collect();

        // a cycle through the orbits need not be a cycle of any behavior, and fairness can hold
        // on an orbit's cycle that no behavior's meets, so the host checks these over every
        // state unless asked to check them over the orbits, as TLC does
        // (`host/src/liveness.rs`); the CLI says which and why
        let under_symmetry = (symmetry && !checks_tf.is_empty()).then(|| {
            let mut tableau: Vec<String> = Vec::new();
            for (name, f) in &checks_tf {
                if !f.tableau_free() && !tableau.contains(name) {
                    tableau.push(name.clone());
                }
            }
            UnderSymmetry { tableau }
        });
        let mut checks = Vec::new();
        let mut folded_tf = Vec::with_capacity(checks_tf.len());
        let mut tableau_atoms = BTreeSet::new();
        for (name, f) in &checks_tf {
            let f = f.fold(&st_re, &sp_re);
            f.tableau_atoms(&mut tableau_atoms);
            checks.push((name.clone(), tableau(&f)?));
            folded_tf.push(f);
        }
        let mut names: Vec<String> = ordered_st
            .iter()
            .map(|&k| self.state[k].label.clone())
            .collect();
        names.extend(used_sp.iter().map(|&k| self.step[k].label.clone()));
        let fair: Vec<Fair> = if checks.is_empty() {
            Vec::new()
        } else {
            fair.iter()
                .map(|f| Fair {
                    strong: f.strong,
                    enabled: st_map[&f.enabled],
                    step: sp_map[&f.step],
                })
                .collect()
        };
        let solutions = build_solutions(&fair, &folded_tf)?;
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
                .any(|at| matches!(at.kind, AtomKind::Enabled(_)));
        let lc = LiveCode {
            reevaluates_actions: searches || !used_sp.is_empty() || !fair.is_empty(),
            state_stmts,
            state: ordered_st.iter().map(|&k| state[k].clone()).collect(),
            step: used_sp.iter().map(|&k| step[k].clone()).collect(),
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
            tableau_atoms: tableau_atoms.into_iter().collect(),
            init_only: ordered_st.iter().map(|k| !graph_st.contains(k)).collect(),
            solutions,
            real_only: used_sp
                .iter()
                .map(|&k| matches!(self.step[k].kind, AtomKind::Implied(_)))
                .collect(),
            under_symmetry,
            effectful,
        };
        Ok((lc, notes))
    }
}

/// TLC's error where evaluating a constant part of the tableau surely raises one, a check
/// that folds to FALSE such as `Assert(FALSE, msg)`'s; a check whose reach depends on what is
/// still unknown is left to the formula
fn raised(cx: &Cx) -> R<()> {
    if cx.checks.iter().any(|(c, k)| c == "false" && k.raises()) {
        return Err(format!(
            "{EVAL_ERROR}evaluating a constant part of the formula raises TLC's error"
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether some run of `t` accepts the lasso `stem` then `cycle` repeated, each position a
    /// pair of (state atom 0, step atom 0) values
    fn accepts(t: &Tableau, stem: &[Pos], cycle: &[Pos]) -> bool {
        let pos: Vec<Pos> = stem.iter().chain(cycle).copied().collect();
        let n = pos.len();
        let loop_to = stem.len();
        let holds = |q: usize, i: usize| {
            t.nodes[q].lits.iter().all(|&l| {
                let atom_val = if l & 2 != 0 { pos[i].1 } else { pos[i].0 };
                atom_val == (l & 1 != 0)
            })
        };
        // product of positions and nodes; search a reachable accepting cycle
        let id = |i: usize, q: usize| i * t.nodes.len() + q;
        let succ = |i: usize, q: usize| -> Vec<(usize, usize)> {
            let j = if i + 1 == n { loop_to } else { i + 1 };
            t.nodes[q]
                .succ
                .iter()
                .filter(|&&r| holds(r, j))
                .map(|&r| (j, r))
                .collect()
        };
        let total = n * t.nodes.len();
        let mut reach = vec![false; total];
        let mut stack: Vec<(usize, usize)> = (0..t.nodes.len())
            .filter(|&q| t.nodes[q].init && holds(q, 0))
            .map(|q| (0, q))
            .collect();
        while let Some((i, q)) = stack.pop() {
            if std::mem::replace(&mut reach[id(i, q)], true) {
                continue;
            }
            stack.extend(succ(i, q));
        }
        // a node on the cycle part that reaches itself through nodes covering every set
        for i in loop_to..n {
            for q in 0..t.nodes.len() {
                if !reach[id(i, q)] {
                    continue;
                }
                // nodes reachable from (i, q) that reach back to it form its SCC
                let mut fwd = vec![false; total];
                let mut st = succ(i, q);
                while let Some((j, r)) = st.pop() {
                    if std::mem::replace(&mut fwd[id(j, r)], true) {
                        continue;
                    }
                    st.extend(succ(j, r));
                }
                if !fwd[id(i, q)] {
                    continue;
                }
                let scc: Vec<(usize, usize)> = (loop_to..n)
                    .flat_map(|j| (0..t.nodes.len()).map(move |r| (j, r)))
                    .filter(|&(j, r)| {
                        fwd[id(j, r)] && {
                            let mut back = vec![false; total];
                            let mut st = succ(j, r);
                            let mut ok = false;
                            while let Some((a, b)) = st.pop() {
                                if (a, b) == (i, q) {
                                    ok = true;
                                    break;
                                }
                                if std::mem::replace(&mut back[id(a, b)], true) {
                                    continue;
                                }
                                st.extend(succ(a, b));
                            }
                            ok
                        }
                    })
                    .collect();
                if t.accept
                    .iter()
                    .all(|set| scc.iter().any(|&(_, r)| set.contains(&r)))
                {
                    return true;
                }
            }
        }
        false
    }

    /// A position of a lasso: whether P holds there, and whether the step after it is A
    type Pos = (bool, bool);

    #[test]
    fn tableaux_accept_exactly_their_lassos() {
        let p = Tf::State(0, true);
        let a = Tf::Step(0, true);
        let cases: Vec<(Tf, &[Pos], &[Pos], bool)> = vec![
            // <>P
            (
                Tf::eventually(p.clone()),
                &[(false, false)],
                &[(true, false)],
                true,
            ),
            (Tf::eventually(p.clone()), &[], &[(false, false)], false),
            // []<>P
            (
                Tf::always(Tf::eventually(p.clone())),
                &[(true, false)],
                &[(false, false)],
                false,
            ),
            (
                Tf::always(Tf::eventually(p.clone())),
                &[],
                &[(false, false), (true, false)],
                true,
            ),
            // <>[]P
            (
                Tf::eventually(Tf::always(p.clone())),
                &[(false, false)],
                &[(true, false)],
                true,
            ),
            (
                Tf::eventually(Tf::always(p.clone())),
                &[],
                &[(true, false), (false, false)],
                false,
            ),
            // ~(P ~> Q) with Q = <<A>>-free: <>(P /\ []~P) is unsatisfiable
            (
                Tf::eventually(Tf::and(vec![p.clone(), Tf::always(p.neg())])),
                &[(true, false)],
                &[(false, false)],
                false,
            ),
            // []<><<A>>
            (
                Tf::always(Tf::eventually(a.clone())),
                &[],
                &[(false, false), (false, true)],
                true,
            ),
            (
                Tf::always(Tf::eventually(a.clone())),
                &[(false, true)],
                &[(false, false)],
                false,
            ),
            // P is checked at the first position only
            (p.clone(), &[(true, false)], &[(false, false)], true),
            (p.clone(), &[(false, false)], &[(true, false)], false),
        ];
        for (k, (f, stem, cycle, want)) in cases.iter().enumerate() {
            let t = tableau(f).unwrap();
            assert_eq!(accepts(&t, stem, cycle), *want, "case {k}: {f:?}");
        }
    }

    #[test]
    fn negation_is_dual() {
        let f = Tf::always(Tf::or(vec![
            Tf::State(0, false),
            Tf::eventually(Tf::State(1, true)),
        ]));
        assert_eq!(
            f.neg(),
            Tf::eventually(Tf::and(vec![
                Tf::State(0, true),
                Tf::always(Tf::State(1, false)),
            ]))
        );
        assert_eq!(f.neg().neg(), f);
    }

    #[test]
    fn solutions_preserve_tableau_predicate_order_and_solution_grouping() {
        let p = Tf::State(0, true);
        let q = Tf::State(1, true);
        let a = Tf::Step(0, true);

        // <>P \/ <>Q -> []~P /\ []~Q: single initial node [~P, ~Q]
        let short1 = Tf::or(vec![Tf::eventually(p.clone()), Tf::eventually(q.clone())]).neg();
        let sols1 = build_solutions(&[], &[short1]).unwrap();
        assert_eq!(
            sols1,
            vec![Solution {
                action: vec![],
                state: vec![],
                init_nodes: 1,
                nodes: vec![vec![0, 2]],
            }]
        );

        // <>Q \/ <>P -> []~Q /\ []~P: keeps Q before P even though atom 0 < atom 1
        let short2 = Tf::or(vec![Tf::eventually(q.clone()), Tf::eventually(p.clone())]).neg();
        let sols2 = build_solutions(&[], &[short2]).unwrap();
        assert_eq!(
            sols2,
            vec![Solution {
                action: vec![],
                state: vec![],
                init_nodes: 1,
                nodes: vec![vec![2, 0]],
            }]
        );

        // P ~> Q -> <>(P /\ []~Q): initial node [P, ~Q], non-initial node [~Q]
        let leads = Tf::eventually(Tf::and(vec![p.clone(), Tf::always(q.neg())]));
        let sols_leads = build_solutions(&[], &[leads]).unwrap();
        assert_eq!(
            sols_leads,
            vec![Solution {
                action: vec![],
                state: vec![],
                init_nodes: 1,
                nodes: vec![vec![1, 2], vec![2]],
            }]
        );

        // <>P \/ (P ~> Q) -> []~P /\ <>(P /\ []~Q): P /\ ~P clashes, so Q appears in no node
        let short5 = Tf::and(vec![
            Tf::always(p.neg()),
            Tf::eventually(Tf::and(vec![p.clone(), Tf::always(q.neg())])),
        ]);
        let sols5 = build_solutions(&[], &[short5]).unwrap();
        assert_eq!(
            sols5,
            vec![Solution {
                action: vec![],
                state: vec![],
                init_nodes: 1,
                nodes: vec![vec![0]],
            }]
        );

        // AtomOrder: []<>P and []<><<A>>_x -> both in solution 0 checkAction, P before A
        let state_goal = Tf::always(Tf::eventually(p.clone())).neg();
        let step_goal = Tf::always(Tf::eventually(a.clone())).neg();
        let sols_atom = build_solutions(&[], &[state_goal, step_goal.clone()]).unwrap();
        assert_eq!(
            sols_atom,
            vec![Solution {
                action: vec![0, 1],
                state: vec![],
                init_nodes: 0,
                nodes: vec![],
            }]
        );

        // target-step: <>P (solution 0 tableau) before []<><<A>>_x (solution 1 checkAction)
        let target_goal = Tf::eventually(p).neg();
        let sols_ts = build_solutions(&[], &[target_goal, step_goal]).unwrap();
        assert_eq!(
            sols_ts,
            vec![
                Solution {
                    action: vec![],
                    state: vec![],
                    init_nodes: 1,
                    nodes: vec![vec![0]],
                },
                Solution {
                    action: vec![1],
                    state: vec![],
                    init_nodes: 0,
                    nodes: vec![],
                },
            ]
        );
    }
}
