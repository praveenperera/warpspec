//! TLC's translation of temporal PROPERTY conjuncts and the SPECIFICATION's fairness into
//! liveness checks (`Liveness.astToLive`, `Liveness.processLiveness`), once for every engine
//!
//! An engine reads a formula in its own representation and scope, such as resolved expressions
//! under a runtime environment of values, thunks and closures. Through [`PropertyHost`] it
//! only says what a node is ([`Shape`]), what level it has, what a name or call stands for, what a constant
//! domain holds, and what a part evaluates to where this module asks. Every rule is here:
//!
//! - which atom a part becomes, numbered per occurrence and never merged with an equal one;
//! - which part is constant: one whose bound on the level (`getLevelBound`) is constant, a LET
//!   read through its body and a name bound to an argument through what it stands for. Only
//!   those are evaluated, once, and fold to their Boolean;
//! - an IF in a temporal formula takes the branch its guard picks where TLC evaluates the
//!   guard on the empty state to a Boolean, and is both branches otherwise;
//! - a step or ENABLED atom over a constant subscript stays an atom, evaluated where TLC
//!   evaluates it (`LNAction.eval`), so an error in its subscript or action is raised on the
//!   state or step TLC raises it on, never folded away;
//! - the checks: each disjunct of a temporal conjunct's negation, conjoined with the
//!   SPECIFICATION's conjuncts that are neither WF nor SF, its tableau ([`crate::gba`]) and
//!   TLC's evaluation schedule ([`crate::tlc_schedule`])

use std::collections::{BTreeSet, HashMap};

use warpspec_sema::level::{Level, LevelSemantics, MAX_UNFOLD_DEPTH};

use crate::gba::{R, Tableau, tableau_with};
use crate::tf::Tf;
use crate::tlc_schedule::dnf::{self, Owned, Pem};
use crate::tlc_schedule::{Bins, Fair, Schedule, fair_part};

/// The name errors give the SPECIFICATION's own temporal conjuncts, in place of a PROPERTY's
pub const SPECIFICATION: &str = "SPECIFICATION";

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
    /// Non-terminating recursive temporal operator during tableau construction
    /// (`EC.SYSTEM_STACK_OVERFLOW`, exit 255)
    StackOverflow,
    /// Temporal formula TLC rejects during spec or liveness processing
    /// (`EC.TLC_LIVE_CANNOT_HANDLE_FORMULA`, exit 255)
    CannotHandleFormula(String),
    /// Any other error evaluating a constant part, as the engine words it, which TLC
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
    /// TLC's words for `StackOverflow`
    pub const STACK_OVERFLOW: &str = "This was a Java StackOverflowError. It was probably the result\n\
        of an incorrect recursive function definition that caused TLC to enter\n\
        an infinite loop when trying to compute the function or its application\n\
        to an element in its putative domain.";
    /// TLC's words for `CannotHandleFormula`, before the location/formula
    pub const CANNOT_HANDLE_FORMULA: &str = "TLC cannot handle the temporal formula ";
}

impl std::fmt::Display for TableauError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotBoolean(e) => write!(f, "{}{e}", Self::NOT_BOOLEAN),
            Self::ActionForm => f.write_str(Self::ACTION_FORM),
            Self::DivisionByZero => f.write_str(Self::DIVISION_BY_ZERO),
            Self::StackOverflow => f.write_str(Self::STACK_OVERFLOW),
            Self::CannotHandleFormula(loc) => write!(f, "{}{loc}", Self::CANNOT_HANDLE_FORMULA),
            Self::Eval(m) => f.write_str(m),
        }
    }
}

/// How the liveness translation reads a formula: a level of [`Level`] with a constant taken
/// as a state predicate, as TLC's `LiveExprNode` levels are
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum LiveLevel {
    /// A constant or state predicate
    State,
    /// It reads primed variables
    Action,
    /// It has a temporal operator
    Temporal,
}

impl From<Level> for LiveLevel {
    fn from(l: Level) -> Self {
        match l {
            Level::Constant | Level::State => LiveLevel::State,
            Level::Action => LiveLevel::Action,
            Level::Temporal => LiveLevel::Temporal,
        }
    }
}

/// What a node of a formula is to the translation, in the host's representation
pub enum Shape<'p, N, B: ?Sized> {
    /// A labeled formula `L :: body`
    Label(&'p N),
    And(&'p [N]),
    Or(&'p [N]),
    Not(&'p N),
    Implies(&'p N, &'p N),
    If(&'p N, &'p N, &'p N),
    /// A bounded `\A` (true) or `\E` (false)
    Quant(bool, &'p B, &'p N),
    Always(&'p N),
    Eventually(&'p N),
    LeadsTo(&'p N, &'p N),
    /// `WF_sub(act)` or `SF_sub(act)`
    Fair {
        strong: bool,
        sub: &'p N,
        act: &'p N,
    },
    /// `ENABLED x`
    Enabled(&'p N),
    /// `<<act>>_sub`
    Angle {
        act: &'p N,
        sub: &'p N,
    },
    /// `[act]_sub`
    Square {
        act: &'p N,
        sub: &'p N,
    },
    /// `LET ... IN body`, which [`PropertyHost::unfold`] opens
    Let,
    /// A name the scope binds to an operator's argument, which TLC reads at SANY's level of
    /// the argument (`Specs.getLevel` of a `LazyValue`) rather than translate it, and which
    /// [`PropertyHost::unfold`] opens
    Param,
    /// A name or call the scope binds to a LET definition or an operator, or a call of an
    /// argument, with the call's arguments, which [`PropertyHost::unfold`] opens
    Local(&'p [N]),
    /// Anything else, a global definition or call included
    Other,
}

/// What evaluating a constant part gives
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstValue {
    Bool(bool),
    /// TLC's error evaluating it, or the error that it is no Boolean
    Raised(TableauError),
    /// The engine refuses evaluating it (for instance, it invokes an effectful or TLC runtime
    /// operator) so it must neither run effects nor fall back to an atom
    Refused(String),
    /// The engine cannot evaluate it before any state; it is kept as an atom, evaluated on
    /// each state, where it gives the same value
    Unknown,
}

/// One engine's view of the formulas: what each node is and what TLC computes of it
pub trait PropertyHost<'p> {
    /// A formula node
    type Node: 'p;
    /// A quantifier's bounds
    type Binds: ?Sized + 'p;
    /// The scope a node is read in
    type Env: Clone;
    /// The engine's error
    type Error;
    /// A key identifying a recursive operator call whose repetition on the active
    /// translation stack proves TLC's `Liveness.astToLive` diverges into a `StackOverflowError`
    type CallKey: Eq;

    /// What `e` is in `env`
    fn shape(&self, e: &'p Self::Node, env: &Self::Env) -> Shape<'p, Self::Node, Self::Binds>;
    /// The level of `e` in `env` under `sem`, through [`warpspec_sema::level`]
    fn level(&self, e: &'p Self::Node, env: &Self::Env, sem: LevelSemantics) -> Level;
    /// The body a name, call or LET stands for, and its scope
    fn unfold(
        &self,
        e: &'p Self::Node,
        env: &Self::Env,
    ) -> Result<Option<Scoped<'p, Self>>, Self::Error>;
    /// The scopes a bounded quantifier over constant domains binds, the first bound slowest
    fn instances(
        &self,
        binds: &'p Self::Binds,
        env: &Self::Env,
    ) -> Result<Vec<Self::Env>, Self::Error>;
    /// The value of `e`, which this module has found constant, with no effect run
    fn eval_constant(&self, e: &'p Self::Node, env: &Self::Env) -> ConstValue;
    /// The value TLC computes for the IF guard `c` on the empty state, None where that raises
    /// or reads a variable or is no Boolean: then TLC keeps both branches
    fn guard(&self, c: &'p Self::Node, env: &Self::Env) -> Result<Option<bool>, Self::Error>;
    /// The identity of the scope `env`, the same for every clone of it, which a walk keeps
    /// what it found in that scope by while it holds a clone
    fn scope_id(&self, env: &Self::Env) -> usize;
    /// The engine's error for what the translation cannot take
    fn refuse(&self, why: String) -> Self::Error;
    /// The engine's error for TLC's error building PROPERTY `name`'s tableau
    fn tableau_error(&self, name: &str, error: TableauError) -> Self::Error;
    /// If `e` in `env` is a call to a recursive operator whose arguments can be soundly
    /// equated across calls in `TLCState.Empty`, returns its call key for cycle detection
    fn recursive_call_key(&self, _e: &'p Self::Node, _env: &Self::Env) -> Option<Self::CallKey> {
        None
    }
}

/// A host's node and the scope it is read in
pub type Scoped<'p, H> = (
    &'p <H as PropertyHost<'p>>::Node,
    <H as PropertyHost<'p>>::Env,
);

/// What an atom tests, over the host's nodes `X`
#[derive(Clone, Copy, Debug)]
pub enum AtomKind<X> {
    /// A state predicate
    Pred(X),
    /// `ENABLED <<act>>_sub` on a state
    Enabled { act: X, sub: X },
    /// The step `<<act>>_sub`
    Angle {
        act: X,
        sub: X,
        enabled: Option<usize>,
    },
    /// The step `[act]_sub` inside a temporal formula
    Square { act: X, sub: X },
    /// An action a formula gives no subscript, so its value on a step is the action's own, a
    /// stuttering step included. TLC takes one in `<>[]A` and `[]<>A` alone, where [`assemble`]
    /// refuses it, so only the formulas a violated lasso evaluates again hold one
    Bare(X),
    /// A PROPERTY's `[][act]_sub` conjunct, `act \/ UNCHANGED sub` checked on each transition
    /// Next generates
    Implied { act: X, sub: X },
}

impl<X> AtomKind<X> {
    /// Source-state ENABLED atom that must hold before evaluating this step
    pub fn guard(&self) -> Option<usize> {
        match self {
            Self::Angle { enabled, .. } => *enabled,
            Self::Pred(_)
            | Self::Enabled { .. }
            | Self::Square { .. }
            | Self::Bare(_)
            | Self::Implied { .. } => None,
        }
    }
}

impl<X: Copy> AtomKind<X> {
    /// The predicate or action the atom evaluates
    pub fn body(&self) -> X {
        match *self {
            AtomKind::Pred(x) | AtomKind::Bare(x) => x,
            AtomKind::Enabled { act, .. }
            | AtomKind::Angle { act, .. }
            | AtomKind::Square { act, .. }
            | AtomKind::Implied { act, .. } => act,
        }
    }

    /// The subscript of a step or ENABLED atom
    pub fn sub(&self) -> Option<X> {
        match *self {
            AtomKind::Pred(_) | AtomKind::Bare(_) => None,
            AtomKind::Enabled { sub, .. }
            | AtomKind::Angle { sub, .. }
            | AtomKind::Square { sub, .. }
            | AtomKind::Implied { sub, .. } => Some(sub),
        }
    }
}

/// An atom: what it tests, the host's scope it is evaluated in, and a name for messages
#[derive(Clone, Debug)]
pub struct Atom<X, E> {
    pub kind: AtomKind<X>,
    pub env: E,
    pub label: String,
}

/// The state and step atoms a translation numbers, each in the order it meets them
#[derive(Debug)]
pub struct Atoms<X, E> {
    pub state: Vec<Atom<X, E>>,
    pub step: Vec<Atom<X, E>>,
}

impl<X, E> Default for Atoms<X, E> {
    fn default() -> Self {
        Self {
            state: Vec::new(),
            step: Vec::new(),
        }
    }
}

impl<X: Copy, E> Atoms<X, E> {
    /// Numbers a new state atom
    pub fn state_atom(&mut self, kind: AtomKind<X>, env: &E, label: String) -> usize
    where
        E: Clone,
    {
        self.state.push(Atom {
            kind,
            env: env.clone(),
            label,
        });
        self.state.len() - 1
    }

    /// Numbers a new step atom
    pub fn step_atom(&mut self, kind: AtomKind<X>, env: &E, label: String) -> usize
    where
        E: Clone,
    {
        self.step.push(Atom {
            kind,
            env: env.clone(),
            label,
        });
        self.step.len() - 1
    }
}

/// The atoms a host translates formulas into
pub type HostAtoms<'p, H> = Atoms<&'p <H as PropertyHost<'p>>::Node, <H as PropertyHost<'p>>::Env>;

/// Whether TLC evaluates `e` once as it builds the tableau rather than keep it as a predicate
/// (`Liveness.astToLive`): it translates a LET as its body, so `(LET A == x = 0 IN TRUE) \/
/// <>P` folds to TRUE, and a name bound to an argument or a LET definition as what it stands
/// for; any other formula it evaluates where its bound on the level (`getLevelBound`) is
/// constant
pub fn is_constant<'p, H: PropertyHost<'p>>(h: &H, e: &'p H::Node, env: &H::Env) -> bool {
    !reads_state(h, e, env, &mut Vec::new())
}

/// Whether TLC keeps `e` as a predicate or action rather than evaluate it as it builds the
/// tableau ([`is_constant`]), `seen` holding the bodies already entered through names, so a
/// recursive one ends there
pub fn reads_state<'p, H: PropertyHost<'p>>(
    h: &H,
    e: &'p H::Node,
    env: &H::Env,
    seen: &mut Vec<usize>,
) -> bool {
    reads_state_in(h, e, env, seen, true)
}

/// [`reads_state`], translating a LET as its body where `translated`, as TLC translates the
/// formula, and counting every definition, used or not, inside an argument, where TLC takes
/// its bound on the level (`getLevelBound`)
fn reads_state_in<'p, H: PropertyHost<'p>>(
    h: &H,
    e: &'p H::Node,
    env: &H::Env,
    seen: &mut Vec<usize>,
    translated: bool,
) -> bool {
    match h.shape(e, env) {
        Shape::Let if translated => {
            if let Ok(Some((b, en))) = h.unfold(e, env) {
                return reads_state_in(h, b, &en, seen, translated);
            }
        }
        Shape::Local(_) | Shape::Param => {
            if let Shape::Local(args) = h.shape(e, env)
                && args.iter().any(|x| reads_state_in(h, x, env, seen, false))
            {
                return true;
            }
            if let Ok(Some((b, en))) = h.unfold(e, env) {
                let k = b as *const H::Node as usize;
                if seen.contains(&k) {
                    return false;
                }
                seen.push(k);
                return reads_state_in(h, b, &en, seen, translated);
            }
        }
        _ => {}
    }
    // astToLive asks for the bound only when the supplied level is constant
    (translated && h.level(e, env, LevelSemantics::SanyLexical) > Level::Constant)
        || h.level(e, env, LevelSemantics::TlcBound) > Level::Constant
}

/// Translates PROPERTY conjuncts and SPECIFICATION fairness into formulas over atoms
pub struct Translator<'h, 'p, H: PropertyHost<'p>> {
    host: &'h H,
    atoms: &'h mut HostAtoms<'p, H>,
    /// State atoms owned by the other source (specification or properties), excluded from diagnostic numbering
    state_label_offset: usize,
    /// TLC's level of each node below temporal level met so far ([`Self::tlc_level`]), by
    /// node and scope, each holding its scope so no other takes its identity
    tlc_levels: HashMap<(usize, usize), (Level, H::Env)>,
    /// Active recursive operator calls during `tr` / `fair_in` for provable cycle detection
    active_calls: Vec<H::CallKey>,
    /// Active recursive operator calls during `tlc_level` so cycles short-circuit to Temporal
    active_level_calls: Vec<H::CallKey>,
}

impl<'h, 'p, H: PropertyHost<'p>> Translator<'h, 'p, H> {
    /// A translation numbering its atoms after those already in `atoms`
    pub fn new(host: &'h H, atoms: &'h mut HostAtoms<'p, H>) -> Self {
        Self {
            host,
            atoms,
            state_label_offset: 0,
            tlc_levels: HashMap::new(),
            active_calls: Vec::new(),
            active_level_calls: Vec::new(),
        }
    }

    /// The level of the node TLC translates `e` into (`Liveness.astToLive`): TLC translates
    /// `/\`, `\/`, `~`, `=>`, IF, LET, a bounded quantifier over a constant domain and every
    /// definition through their parts, whatever their level, and the node is as high as its
    /// highest part (`LNConj.getLevel`). Where that is below temporal level it wraps the node
    /// itself, except an IF whose guard it computes, a LET and a quantifier over no values:
    /// where its parts are constant, at TLC's bound on the node (`getLevelBound`), which counts
    /// every argument and LET definition, so `Ignore(x')` with `Ignore(a) == TRUE` is an
    /// action, and at most an action. Each other part is a leaf at SANY's level of it with
    /// the arguments in place of the parameters (`Specs.getLevel`)
    fn tlc_level(&mut self, e: &'p H::Node, env: &H::Env, depth: u32) -> Level {
        if depth > MAX_UNFOLD_DEPTH {
            return Level::Temporal;
        }
        let key = (e as *const H::Node as usize, self.host.scope_id(env));
        if let Some((l, _)) = self.tlc_levels.get(&key) {
            return *l;
        }
        let d = depth + 1;
        let bounded = |s: &Self, l: Level| {
            if l == Level::Constant {
                s.host.level(e, env, LevelSemantics::TlcBound)
            } else {
                l
            }
        };
        // TLC wraps what it translates below temporal level for `/\`, `\/`, `~`, `=>`, an IF it
        // builds both branches of, a quantifier over values and a call as the node itself: at
        // TLC's bound on the node where its parts are constant, and an action above a state
        let wrapped = |s: &Self, l: Level| {
            if l == Level::Constant {
                bounded(s, l).min(Level::Action)
            } else {
                l
            }
        };
        let level = match self.host.shape(e, env) {
            Shape::Label(x) => self.tlc_level(x, env, d),
            Shape::Not(x) => {
                let l = self.tlc_level(x, env, d);
                wrapped(self, l)
            }
            Shape::And(xs) | Shape::Or(xs) => {
                let l = xs
                    .iter()
                    .map(|x| self.tlc_level(x, env, d))
                    .max()
                    .unwrap_or(Level::Constant);
                wrapped(self, l)
            }
            Shape::Implies(p, q) => {
                let l = self.tlc_level(p, env, d).max(self.tlc_level(q, env, d));
                wrapped(self, l)
            }
            Shape::If(c, x, y) => match self.host.guard(c, env).ok().flatten() {
                Some(b) => self.tlc_level(if b { x } else { y }, env, d),
                None => {
                    let l = self
                        .tlc_level(c, env, d)
                        .max(self.tlc_level(x, env, d))
                        .max(self.tlc_level(y, env, d));
                    wrapped(self, l)
                }
            },
            Shape::Quant(_, binds, body) => match self.host.instances(binds, env) {
                // TLC's conjunction or disjunction of no parts is its Boolean, unwrapped
                Ok(all) if all.is_empty() => Level::Constant,
                Ok(all) => {
                    let l = all
                        .iter()
                        .map(|en| self.tlc_level(body, en, d))
                        .max()
                        .unwrap_or(Level::Constant);
                    wrapped(self, l)
                }
                Err(_) => bounded(self, self.host.level(e, env, LevelSemantics::SanyLexical)),
            },
            Shape::Let => match self.host.unfold(e, env) {
                Ok(Some((b, en))) => self.tlc_level(b, &en, d),
                _ => bounded(self, self.host.level(e, env, LevelSemantics::SanyLexical)),
            },
            Shape::Param => bounded(self, self.host.level(e, env, LevelSemantics::SanyLexical)),
            _ => {
                let rec_key = self.host.recursive_call_key(e, env);
                if let Some(ref k) = rec_key
                    && self.active_level_calls.contains(k)
                {
                    return Level::Temporal;
                }
                match self.host.unfold(e, env) {
                    Ok(Some((b, en))) => {
                        let pushed = if let Some(k) = rec_key {
                            self.active_level_calls.push(k);
                            true
                        } else {
                            false
                        };
                        let l = self.tlc_level(b, &en, d);
                        if pushed {
                            self.active_level_calls.pop();
                        }
                        wrapped(self, l)
                    }
                    _ => bounded(self, self.host.level(e, env, LevelSemantics::SanyLexical)),
                }
            }
        };
        if self.active_level_calls.is_empty() {
            self.tlc_levels.insert(key, (level, env.clone()));
        }
        level
    }

    /// SANY's level of `e`, which TLC sorts a formula by as it translates it
    /// (`Liveness.astToLive`)
    fn level(&self, e: &'p H::Node, env: &H::Env) -> LiveLevel {
        self.host.level(e, env, LevelSemantics::SanyLexical).into()
    }

    fn too_deep(&self, name: &str) -> H::Error {
        self.host.refuse(format!(
            "PROPERTY {name}: its definitions name each other more than {MAX_UNFOLD_DEPTH} deep"
        ))
    }

    /// The atoms `ENABLED <<act>>_sub` and `<<act>>_sub`
    fn fair_atoms(
        &mut self,
        sub: &'p H::Node,
        act: &'p H::Node,
        env: &H::Env,
        label: &str,
        strong: bool,
    ) -> (usize, usize) {
        let en = self.atoms.state_atom(
            AtomKind::Enabled { act, sub },
            env,
            format!("{label}: ENABLED <<A>>_v"),
        );
        let st = self.atoms.step_atom(
            AtomKind::Angle {
                act,
                sub,
                enabled: (!strong).then_some(en),
            },
            env,
            format!("{label}: <<A>>_v"),
        );
        (en, st)
    }

    /// TLC translates Boolean operands in order before it can fold their parent or wrap
    /// it as one state predicate. A failing operand of a call or bounded quantifier instead
    /// makes astToLiveAppl fall back to the original expression, evaluated as a whole
    fn state_constant(
        &self,
        name: &str,
        e: &'p H::Node,
        env: &H::Env,
        depth: u32,
    ) -> Result<Option<bool>, H::Error> {
        if depth > MAX_UNFOLD_DEPTH {
            return Err(self.too_deep(name));
        }
        let d = depth + 1;
        let child = |x| self.state_constant(name, x, env, d);
        match self.host.shape(e, env) {
            Shape::Label(x) => return child(x),
            Shape::Let => {
                if let Some((body, scope)) = self.host.unfold(e, env)? {
                    return self.state_constant(name, body, &scope, d);
                }
            }
            Shape::And(xs) | Shape::Or(xs) => {
                for x in xs {
                    child(x)?;
                }
            }
            Shape::Implies(p, q) => {
                child(p)?;
                child(q)?;
            }
            Shape::Not(x) => {
                child(x)?;
            }
            Shape::If(c, x, y) => match self.host.guard(c, env)? {
                Some(b) => return child(if b { x } else { y }),
                None => {
                    child(c)?;
                    child(x)?;
                    child(y)?;
                }
            },
            _ => {}
        }
        if !is_constant(self.host, e, env) {
            return Ok(None);
        }
        match self.host.eval_constant(e, env) {
            ConstValue::Bool(b) => Ok(Some(b)),
            ConstValue::Raised(err) => Err(self.host.tableau_error(name, err)),
            ConstValue::Refused(why) => Err(self.host.refuse(format!("PROPERTY {name}: {why}"))),
            ConstValue::Unknown => Ok(None),
        }
    }

    /// A compound state predicate keeps its own short-circuit order during search
    fn leaf(&mut self, name: &str, e: &'p H::Node, env: &H::Env) -> Result<Tf, H::Error> {
        if let Some(b) = self.state_constant(name, e, env, 0)? {
            return Ok(Tf::Bool(b));
        }
        let n = self.atoms.state.len() - self.state_label_offset;
        let k = self.atoms.state_atom(
            AtomKind::Pred(e),
            env,
            format!("{name}: state predicate {n}"),
        );
        Ok(Tf::State(k, true))
    }

    /// The part `e` of PROPERTY `name` that TLC translates below temporal level, as TLC builds
    /// it: a label, a LET, an IF whose guard TLC computes on no state and a quantifier over no
    /// values stand for what they hold, which may be a Boolean the formula around folds, and
    /// any other part is one leaf, since TLC wraps the parts it translates only for `/\`,
    /// `\/`, `~`, `=>`, a quantifier over values and a call (`Liveness.astToLiveAppl`)
    fn state_part(
        &mut self,
        name: &str,
        e: &'p H::Node,
        env: &H::Env,
        depth: u32,
    ) -> Result<Tf, H::Error> {
        if depth > MAX_UNFOLD_DEPTH {
            return Err(self.too_deep(name));
        }
        let d = depth + 1;
        match self.host.shape(e, env) {
            Shape::Label(x) => self.state_part(name, x, env, d),
            Shape::Let => match self.host.unfold(e, env)? {
                Some((b, en)) => self.state_part(name, b, &en, d),
                None => self.leaf(name, e, env),
            },
            // a guard TLC cannot compute leaves both branches, which it wraps as one leaf
            Shape::If(c, x, y) => match self.host.guard(c, env).ok().flatten() {
                Some(b) => self.state_part(name, if b { x } else { y }, env, d),
                None => self.leaf(name, e, env),
            },
            Shape::Quant(univ, binds, _) => match self.host.instances(binds, env) {
                Ok(all) if all.is_empty() => Ok(Tf::Bool(univ)),
                _ => self.leaf(name, e, env),
            },
            _ => self.leaf(name, e, env),
        }
    }

    /// The temporal formula `e` of PROPERTY `name` in `env`; anything outside the fragment TLC
    /// checks is the host's refusal
    pub fn formula(&mut self, name: &str, e: &'p H::Node, env: &H::Env) -> Result<Tf, H::Error> {
        self.tr(name, e, env, 0).map(Tf::simplified)
    }

    /// Formula in source order for TLC’s separate evaluation on a counterexample
    pub fn ordered_formula(
        &mut self,
        name: &str,
        e: &'p H::Node,
        env: &H::Env,
    ) -> Result<Tf, H::Error> {
        self.tr(name, e, env, 0)
    }

    fn tr(&mut self, name: &str, e: &'p H::Node, env: &H::Env, depth: u32) -> Result<Tf, H::Error> {
        let always = |x| Tf::Always(Box::new(x));
        let eventually = |x| Tf::Eventually(Box::new(x));
        if depth > MAX_UNFOLD_DEPTH {
            return Err(self.too_deep(name));
        }
        if let Shape::Enabled(x) = self.host.shape(e, env)
            && let Shape::Angle { act, sub } = self.host.shape(x, env)
        {
            let k = self.atoms.state_atom(
                AtomKind::Enabled { act, sub },
                env,
                format!("{name}: ENABLED <<A>>_v"),
            );
            return Ok(Tf::State(k, true));
        }
        // TLC translates every part through its own parts, so one SANY levels a state predicate
        // may reach an action, and an IF, LET or call SANY levels temporal may leave a state
        // predicate or an action
        match (self.level(e, env), self.tlc_level(e, env, depth)) {
            (_, l) if l <= Level::State => return self.state_part(name, e, env, depth),
            // TLC looks at an action's place only once it has folded the whole formula
            (_, Level::Action) => {
                let k = AtomKind::Bare(e);
                let k = self.atoms.step_atom(k, env, format!("{name}: A"));
                return Ok(Tf::Step(k, true));
            }
            (LiveLevel::State | LiveLevel::Action, _) => {
                return Err(self.host.refuse(format!(
                    "PROPERTY {name}: an action where a temporal formula is expected; write \
                     [][A]_v or <><<A>>_v"
                )));
            }
            (LiveLevel::Temporal, _) => {}
        }
        let d = depth + 1;
        let shape = self.host.shape(e, env);
        let mut translate = |xs: &'p [H::Node]| {
            xs.iter()
                .map(|x| self.tr(name, x, env, d))
                .collect::<Result<Vec<_>, _>>()
        };
        Ok(match shape {
            Shape::Label(x) => self.tr(name, x, env, d)?,
            Shape::And(xs) => Tf::And(translate(xs)?),
            Shape::Or(xs) => Tf::Or(translate(xs)?),
            Shape::Not(x) => self.tr(name, x, env, d)?.ordered_neg(),
            Shape::Implies(p, q) => {
                let p = self.tr(name, p, env, d)?;
                Tf::Or(vec![p.ordered_neg(), self.tr(name, q, env, d)?])
            }
            Shape::Always(x) => match self.host.shape(x, env) {
                Shape::Square { act, sub } => {
                    let k = self.atoms.step_atom(
                        AtomKind::Square { act, sub },
                        env,
                        format!("{name}: [A]_v"),
                    );
                    always(Tf::Step(k, true))
                }
                _ => always(self.tr(name, x, env, d)?),
            },
            Shape::Eventually(x) => match self.host.shape(x, env) {
                Shape::Angle { act, sub } => {
                    let k = self.atoms.step_atom(
                        AtomKind::Angle {
                            act,
                            sub,
                            enabled: None,
                        },
                        env,
                        format!("{name}: <<A>>_v"),
                    );
                    eventually(Tf::Step(k, true))
                }
                _ => eventually(self.tr(name, x, env, d)?),
            },
            // P ~> Q is [](P => <>Q)
            Shape::LeadsTo(p, q) => {
                let p = self.tr(name, p, env, d)?;
                let q = self.tr(name, q, env, d)?;
                always(Tf::Or(vec![p.ordered_neg(), eventually(q)]))
            }
            Shape::Fair { strong, sub, act } => {
                let word = if strong { "SF" } else { "WF" };
                let (en, st) = self.fair_atoms(sub, act, env, &format!("{name}: {word}"), strong);
                Tf::fairness(strong, en, st)
            }
            Shape::Quant(univ, binds, body) => {
                let mut ys = Vec::new();
                for en in self.host.instances(binds, env)? {
                    ys.push(self.tr(name, body, &en, d)?);
                }
                if univ { Tf::And(ys) } else { Tf::Or(ys) }
            }
            // IF c THEN F ELSE G: TLC evaluates c on the empty state (short-circuiting even
            // temporal guards like `TRUE \/ <>P`) and builds the branch it picks, or else builds
            // the guard and both branches (rejecting an action-level guard in `tr`)
            Shape::If(c, x, y) => match self.host.guard(c, env)? {
                Some(true) => self.tr(name, x, env, d)?,
                Some(false) => self.tr(name, y, env, d)?,
                None => {
                    let c = self.tr(name, c, env, d)?;
                    let (x, y) = (self.tr(name, x, env, d)?, self.tr(name, y, env, d)?);
                    Tf::Or(vec![
                        Tf::And(vec![c.clone(), x]),
                        Tf::And(vec![c.ordered_neg(), y]),
                    ])
                }
            },
            // TLC reads an argument by its level and cannot translate a temporal one
            Shape::Param => {
                return Err(self.host.refuse(format!(
                    "PROPERTY {name}: a temporal formula passed to an operator as an argument, \
                     which TLC cannot handle"
                )));
            }
            _ => {
                let rec_key = self.host.recursive_call_key(e, env);
                if let Some(ref k) = rec_key
                    && self.active_calls.contains(k)
                {
                    return Err(self.host.tableau_error(name, TableauError::StackOverflow));
                }
                match self.host.unfold(e, env)? {
                    Some((b, en)) => {
                        let pushed = if let Some(k) = rec_key {
                            self.active_calls.push(k);
                            true
                        } else {
                            false
                        };
                        let res = self.tr(name, b, &en, d);
                        if pushed {
                            self.active_calls.pop();
                        }
                        res?
                    }
                    None => {
                        return Err(self.host.refuse(format!(
                            "PROPERTY {name}: a temporal formula outside the fragment TLC checks"
                        )));
                    }
                }
            }
        })
    }

    /// Adds the SPECIFICATION conjunct `e` to `fair` where it is WF or SF, through its
    /// conjunctions, constant `\A`s, constant `=>` and IF guards and definitions, and any other
    /// to `assume`, a formula each check carries
    pub fn fairness(
        &mut self,
        e: &'p H::Node,
        env: &H::Env,
        fair: &mut Vec<Fair>,
        assume: &mut Vec<Tf>,
    ) -> Result<(), H::Error> {
        // number specification leaves independently of earlier property atoms
        let property_states = self.atoms.state.len() - self.state_label_offset;
        self.state_label_offset = property_states;
        let result = self.fair_in(e, env, fair, assume, 0);
        self.state_label_offset = self.atoms.state.len() - property_states;
        result
    }

    fn fair_in(
        &mut self,
        e: &'p H::Node,
        env: &H::Env,
        fair: &mut Vec<Fair>,
        assume: &mut Vec<Tf>,
        depth: u32,
    ) -> Result<(), H::Error> {
        const SPEC: &str = SPECIFICATION;
        if depth > MAX_UNFOLD_DEPTH {
            return Err(self.too_deep(SPEC));
        }
        let d = depth + 1;
        let constant = |s: &Self, x: &'p H::Node| -> Result<Option<bool>, H::Error> {
            if !is_constant(s.host, x, env) {
                return Ok(None);
            }
            match s.host.eval_constant(x, env) {
                ConstValue::Bool(b) => Ok(Some(b)),
                ConstValue::Raised(err) => Err(s.host.tableau_error(SPEC, err)),
                ConstValue::Refused(why) => Err(s.host.refuse(format!("{SPEC}: {why}"))),
                ConstValue::Unknown => Ok(None),
            }
        };
        match self.host.shape(e, env) {
            Shape::Label(x) => self.fair_in(x, env, fair, assume, d),
            Shape::And(xs) => xs
                .iter()
                .try_for_each(|x| self.fair_in(x, env, fair, assume, d)),
            Shape::Quant(true, binds, body) => {
                for en in self.host.instances(binds, env)? {
                    self.fair_in(body, &en, fair, assume, d)?;
                }
                Ok(())
            }
            // `c => F` with `c` constant once the quantifiers are bound: F where c holds
            Shape::Implies(p, q) if self.level(p, env) == LiveLevel::State => {
                match constant(self, p)? {
                    Some(true) => self.fair_in(q, env, fair, assume, d),
                    Some(false) => Ok(()),
                    None => self.assumption(e, env, assume),
                }
            }
            Shape::If(c, x, y) if self.level(c, env) == LiveLevel::State => {
                match constant(self, c)? {
                    Some(b) => self.fair_in(if b { x } else { y }, env, fair, assume, d),
                    None => self.assumption(e, env, assume),
                }
            }
            Shape::Fair { strong, sub, act } => {
                let word = if strong { "SF" } else { "WF" };
                let label = format!("fairness {} ({word})", fair.len());
                let (enabled, step) = self.fair_atoms(sub, act, env, &label, strong);
                fair.push(Fair {
                    strong,
                    enabled,
                    step,
                });
                Ok(())
            }
            _ => {
                let rec_key = self.host.recursive_call_key(e, env);
                if let Some(ref k) = rec_key
                    && self.active_calls.contains(k)
                {
                    return Err(self.host.tableau_error(SPEC, TableauError::StackOverflow));
                }
                match self.host.unfold(e, env)? {
                    Some((b, en)) => {
                        let pushed = if let Some(k) = rec_key {
                            self.active_calls.push(k);
                            true
                        } else {
                            false
                        };
                        let res = self.fair_in(b, &en, fair, assume, d);
                        if pushed {
                            self.active_calls.pop();
                        }
                        res
                    }
                    None => self.assumption(e, env, assume),
                }
            }
        }
    }

    /// Adds the SPECIFICATION conjunct `e`, which is no WF or SF, as an assumption each check
    /// carries
    fn assumption(
        &mut self,
        e: &'p H::Node,
        env: &H::Env,
        assume: &mut Vec<Tf>,
    ) -> Result<(), H::Error> {
        let f = self.formula(SPECIFICATION, e, env)?;
        assume.push(f);
        Ok(())
    }
}

/// One liveness check: a disjunct of the negation of all temporal conjuncts, with the
/// SPECIFICATION's assumptions, over the plan's numbering of atoms
#[derive(Debug)]
pub struct TemporalCheck {
    /// The first PROPERTY it is of
    pub property: String,
    pub formula: Tf,
    /// Its automaton, which reads each junction body of a `[]<>` or `<>[]` part as the one
    /// derived atom the schedule records
    pub tableau: Tableau,
    /// Whether TLC checks it without a tableau ([`Tf::tableau_free`]), over the graph's own
    /// nodes
    pub tableau_free: bool,
    /// Whether TLC warns of a stuttering counterexample of the solution it is in
    pub warns_on_stutter: bool,
    /// State atoms its tableau reads ([`Tf::tableau_atoms`]), ascending
    pub tableau_atoms: Vec<usize>,
    /// Its other state atoms, read when a state is expanded (`OrderOfSolution.checkState`)
    pub source_atoms: Vec<usize>,
    /// Its step atoms (`checkAction`), ascending
    pub step_atoms: Vec<usize>,
}

/// Why [`assemble`] builds no plan
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AssembleError {
    /// The PROPERTY, or [`SPECIFICATION`] for an assumption, that keeps an action where TLC
    /// takes none (`TableauError::ActionForm`)
    ActionForm(String),
    /// The caller's limit, or a formula past the tableau's size
    Refused(String),
}

impl From<String> for AssembleError {
    fn from(why: String) -> Self {
        Self::Refused(why)
    }
}

/// What [`assemble`] builds checks from: the translated formulas over the translation's atom
/// numbers
pub struct PlanInput<'a, X, E> {
    /// The state and step atoms the translation numbered
    pub state_atoms: usize,
    pub step_atoms: &'a [Atom<X, E>],
    /// Each temporal conjunct's PROPERTY and formula, in the cfg's order
    pub temporal: &'a [(String, Tf)],
    /// The SPECIFICATION's conjuncts that are neither WF nor SF
    pub assume: &'a [Tf],
    /// The SPECIFICATION's WF and SF
    pub fair: &'a [Fair],
}

/// The liveness checks of a model, over a numbering of only the atoms they read
#[derive(Debug)]
pub struct PropertyPlan {
    /// The translation's number of each state atom the plan reads, ascending, which is the
    /// order the translation met them
    pub state_order: Vec<usize>,
    /// The translation's number of each step atom the plan reads, ascending
    pub step_order: Vec<usize>,
    /// The SPECIFICATION's fairness, renumbered; none without a check
    pub fair: Vec<Fair>,
    /// Each check, in the order TLC searches its solutions and their disjuncts
    pub checks: Vec<TemporalCheck>,
    /// The PROPERTIES with a check that needs a tableau, in the cfg's order, which a
    /// SYMMETRY's liveness rules name
    pub tableau_props: Vec<String>,
    /// Whether the checks are of more than one PROPERTY
    pub several: bool,
    /// The state atoms the checks' tableaux read, ascending, compounds included
    pub tableau_atoms: Vec<usize>,
    /// The state atoms the checks or the fairness read, ascending
    pub graph_state: Vec<usize>,
    /// TLC's evaluation schedule, whose compounds are state atoms numbered after
    /// `state_order` and whose joined step atoms follow `step_order`
    pub schedule: Schedule,
    /// Source-state ENABLED guard for each weak fairness step
    pub step_guards: Vec<Option<usize>>,
    /// Whether every temporal conjunct's negation with the assumptions is FALSE, so no behavior
    /// can violate it: TLC's tautology (exit 77)
    pub tautology: bool,
}

/// Builds the checks of `input`'s temporal conjuncts: each disjunct of TLC's normal form of
/// the SPECIFICATION's assumptions and the negation of all the conjuncts becomes a check with
/// its tableau, except one that reads no atom and whose tableau has no node, which no behavior
/// can satisfy, without a fairness constraint whose atoms TLC would read for it. A conjunct
/// that folds to FALSE is violated by every behavior the assumptions allow, so it is the only
/// one checked. `tick` is called through each tableau's expansion and TLC's evaluation
/// schedule ([`crate::tlc_schedule`]), which a caller with a deadline stops through its error.
///
/// TLC folds its whole liveness formula before it looks at any part's form
/// (`Liveness.processLiveness`), so an action it takes nowhere is an error only in a part the
/// folding keeps: not in a tautology, nor in a conjunct beside one that folds to FALSE
pub fn assemble<X, E>(
    input: &PlanInput<'_, X, E>,
    tick: &mut dyn FnMut() -> R<()>,
) -> Result<PropertyPlan, AssembleError> {
    // the assumptions with the negations fold to FALSE where either of them does
    let tautology = !input.temporal.is_empty()
        && (Tf::and(input.assume.to_vec()) == Tf::Bool(false)
            || input
                .temporal
                .iter()
                .all(|(_, f)| f.neg() == Tf::Bool(false)));
    // TLC checks the negation of all the PROPERTIES at once (`Liveness.parseLiveness`), so one
    // that folds to FALSE makes that TRUE whatever the others say, and TLC reads none of them
    let decided = input
        .temporal
        .iter()
        .find(|(_, f)| f.neg() == Tf::Bool(true));
    let temporal = decided.map_or(input.temporal, std::slice::from_ref);
    if !tautology {
        let mut refused = None;
        for f in input.assume {
            if dnf::illegal_step(f, tick)? {
                refused = Some(SPECIFICATION);
                break;
            }
        }
        for (name, f) in temporal {
            if refused.is_none() && dnf::illegal_step(&f.neg(), tick)? {
                refused = Some(name.as_str());
            }
        }
        if let Some(name) = refused {
            return Err(AssembleError::ActionForm(name.to_string()));
        }
    }
    let assumed = || {
        (input.assume.iter())
            .map(|f| Owned::of(f.clone(), dnf::NO_ORIGIN))
            .collect()
    };
    let negated = || {
        (temporal.iter().enumerate())
            .map(|(i, (_, f))| Owned::of(f.neg(), i))
            .collect()
    };
    let (mut used_st, mut used_sp) = (BTreeSet::new(), BTreeSet::new());
    let mut groups: Vec<Vec<Pem>> = Vec::new();
    for group in dnf::group(dnf::pems(&dnf::livespec(assumed(), negated()), tick)?, tick)? {
        let mut kept = Vec::with_capacity(group.len());
        for pem in group {
            let (mut states, mut steps) = (BTreeSet::new(), BTreeSet::new());
            for f in pem.tf.iter().chain(pem.bodies()) {
                f.atoms(&mut states, &mut steps);
            }
            if steps
                .iter()
                .any(|&k| matches!(input.step_atoms[k].kind, AtomKind::Bare(_)))
            {
                return Err(AssembleError::Refused(
                    "an action with no subscript; write [][A]_v or <><<A>>_v".into(),
                ));
            }
            if input.fair.is_empty()
                && states.is_empty()
                && steps.is_empty()
                && tableau_with(&pem.formula(Tf::clone), tick)?
                    .nodes
                    .is_empty()
            {
                continue;
            }
            used_st.extend(states);
            used_sp.extend(steps);
            kept.push(pem);
        }
        if !kept.is_empty() {
            groups.push(kept);
        }
    }
    let fair_src: &[Fair] = if groups.is_empty() { &[] } else { input.fair };
    for f in fair_src {
        used_st.insert(f.enabled);
        used_sp.insert(f.step);
    }
    let graph_st = used_st.clone();
    // reading a weak fairness step reads its ENABLED guard first
    used_st.extend(
        used_sp
            .iter()
            .filter_map(|&k| input.step_atoms[k].kind.guard()),
    );
    let state_order: Vec<usize> = used_st.into_iter().collect();
    let step_order: Vec<usize> = used_sp.into_iter().collect();
    let renumber = |order: &[usize], n: usize| -> Vec<Result<usize, bool>> {
        let mut re = vec![Err(false); n];
        for (i, &k) in order.iter().enumerate() {
            re[k] = Ok(i);
        }
        re
    };
    let st_re = renumber(&state_order, input.state_atoms);
    let sp_re = renumber(&step_order, input.step_atoms.len());
    let at = |re: &[Result<usize, bool>], k: usize| re[k].expect("a used atom is numbered");
    let fold = |f: &Tf| f.renumbered(&|k| at(&st_re, k), &|k| at(&sp_re, k));
    let fair: Vec<Fair> = fair_src
        .iter()
        .map(|f| Fair {
            strong: f.strong,
            enabled: at(&st_re, f.enabled),
            step: at(&sp_re, f.step),
        })
        .collect();
    // the negation of weak fairness still tests ENABLED before the step
    let mut step_guards = vec![None; step_order.len()];
    for &k in &step_order {
        if let Some(source) = input.step_atoms[k].kind.guard() {
            let enabled = at(&st_re, source);
            let step = at(&sp_re, k);
            step_guards[step] = Some(enabled);
        }
    }
    let mut bins = Bins::new(step_guards.clone(), state_order.len(), step_order.len());
    let mut checks = Vec::new();
    let mut with_tableau = BTreeSet::new();
    let mut checked = BTreeSet::new();
    let mut tableau_atoms = BTreeSet::new();
    let mut scheduled = Vec::with_capacity(groups.len());
    for group in groups {
        let warns = !fair.is_empty() || dnf::warns_on_stutter(&group);
        let mut solved = Vec::with_capacity(group.len());
        for pem in group {
            let mut pem = pem.map(&fold);
            let f = pem.formula(Tf::clone);
            let (mut c_st, mut c_sp, mut c_tab) =
                (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
            for part in pem.tf.iter().chain(pem.bodies()) {
                part.atoms(&mut c_st, &mut c_sp);
            }
            if let Some(tf) = &pem.tf {
                tf.atoms(&mut c_tab, &mut BTreeSet::new());
            }
            tableau_atoms.extend(&c_tab);
            let tableau_free = f.tableau_free();
            if !tableau_free {
                with_tableau.extend(pem.origins.iter().copied());
            }
            let first = pem.origins.iter().min().copied().unwrap_or(0);
            checked.insert(&temporal[first].0);
            checked.extend(pem.origins.iter().map(|&i| &temporal[i].0));
            let mut failed = None;
            let accepted = pem.formula(|b| {
                bins.literal(b).unwrap_or_else(|e| {
                    failed = Some(e);
                    Tf::Bool(false)
                })
            });
            if let Some(e) = failed {
                return Err(e.into());
            }
            pem.origins = vec![checks.len()];
            checks.push(TemporalCheck {
                tableau: tableau_with(&accepted, tick)?,
                source_atoms: c_st.difference(&c_tab).copied().collect(),
                tableau_atoms: c_tab.into_iter().collect(),
                step_atoms: c_sp.into_iter().collect(),
                tableau_free,
                warns_on_stutter: warns,
                formula: f,
                property: temporal[first].0.clone(),
            });
            solved.push(pem);
        }
        scheduled.push(solved);
    }
    if !fair.is_empty() {
        let mut spec = Vec::with_capacity(fair.len() + input.assume.len());
        let mut pending = fair_src.iter().zip(&fair).peekable();
        for f in input.assume {
            let (mut states, mut steps) = (BTreeSet::new(), BTreeSet::new());
            f.atoms(&mut states, &mut steps);
            while let Some((src, f)) = pending.peek() {
                let later = states.first().is_some_and(|&k| src.enabled < k)
                    || steps.first().is_some_and(|&k| src.step < k);
                if !later {
                    break;
                }
                spec.push(fair_part(**f));
                pending.next();
            }
            spec.push(Owned::of(fold(f), dnf::NO_ORIGIN));
        }
        spec.extend(pending.map(|(_, f)| fair_part(*f)));
        let negated = (temporal.iter())
            .map(|(_, f)| Owned::of(fold(&f.neg()), dnf::NO_ORIGIN))
            .collect();
        scheduled = dnf::groups(&dnf::livespec(spec, negated), tick)?;
    }
    let schedule = bins.schedule(&scheduled, tick)?;
    tableau_atoms.extend((0..schedule.compounds.len()).map(|i| schedule.first_compound + i));
    let mut tableau_props: Vec<String> = Vec::new();
    for i in with_tableau {
        crate::tf::push_uniq(&mut tableau_props, temporal[i].0.clone());
    }
    Ok(PropertyPlan {
        step_guards,
        graph_state: (graph_st.iter().map(|&k| at(&st_re, k)))
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect(),
        state_order,
        step_order,
        fair,
        checks,
        tableau_props,
        tableau_atoms: tableau_atoms.into_iter().collect(),
        schedule,
        tautology,
        several: checked.len() > 1,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn folded_fairness_leaves_no_guard_on_an_unrelated_step() {
        use crate::tlc_schedule::ActionCheck;

        let mut atoms = Atoms::default();
        for enabled in [Some(0), Some(1), None] {
            atoms.step_atom(
                AtomKind::Angle {
                    act: (),
                    sub: (),
                    enabled,
                },
                &(),
                String::new(),
            );
        }
        let temporal = [
            (
                "Folded".into(),
                Tf::or(vec![Tf::Bool(true), Tf::fairness(false, 0, 0)]),
            ),
            ("Weak".into(), Tf::always(Tf::fairness(false, 1, 1))),
            ("Strong".into(), Tf::fairness(true, 2, 2)),
        ];
        let plan = assemble(
            &PlanInput {
                state_atoms: 3,
                step_atoms: &atoms.step,
                temporal: &temporal,
                assume: &[],
                fair: &[],
            },
            &mut || Ok(()),
        )
        .unwrap();
        assert_eq!(plan.state_order, [1, 2]);
        assert_eq!(plan.step_order, [1, 2]);
        assert_eq!(plan.step_guards, [Some(0), None]);
        let [solution] = plan.schedule.solutions.as_slice() else {
            panic!("one graph solution")
        };
        assert_eq!(
            solution.action_checks,
            [
                ActionCheck::Wf {
                    enabled: 0,
                    step: 0
                },
                ActionCheck::Step(1)
            ]
        );
        assert_eq!(solution.state, [1]);
    }

    /// A weak fairness step and its ENABLED guard are kept or folded away together wherever the
    /// formula stands, so a plan numbers both or neither
    #[test]
    fn a_weak_fairness_step_and_its_guard_are_kept_together() {
        let mut atoms = Atoms::default();
        for _ in 0..2 {
            atoms.state_atom(AtomKind::Pred(()), &(), String::new());
        }
        atoms.step_atom(
            AtomKind::Angle {
                act: (),
                sub: (),
                enabled: Some(0),
            },
            &(),
            String::new(),
        );
        let plan = |f: Tf| {
            assemble(
                &PlanInput {
                    state_atoms: 2,
                    step_atoms: &atoms.step,
                    temporal: &[("P".into(), f.simplified())],
                    assume: &[],
                    fair: &[],
                },
                &mut || Ok(()),
            )
        };
        let weak = || Tf::fairness(false, 0, 0);
        let other = || Tf::eventually(Tf::State(1, true));
        for (f, kept) in [
            (weak(), true),
            (weak().ordered_neg(), true),
            (Tf::And(vec![weak(), other()]), true),
            (Tf::Or(vec![other(), weak().ordered_neg()]), true),
            (Tf::And(vec![weak(), Tf::Bool(true)]), true),
            (
                Tf::And(vec![other(), Tf::Or(vec![weak(), Tf::Bool(true)])]),
                false,
            ),
            (Tf::And(vec![weak(), Tf::Bool(false)]), false),
        ] {
            let plan = plan(f.clone()).unwrap();
            assert_eq!(plan.state_order.contains(&0), kept, "{f:?}");
            assert_eq!(plan.step_order, vec![0; usize::from(kept)], "{f:?}");
            assert_eq!(plan.step_guards, vec![Some(0); usize::from(kept)], "{f:?}");
        }

        let unpaired = Tf::always(Tf::eventually(Tf::Step(0, true)));
        assert_eq!(
            plan(unpaired).unwrap_err(),
            AssembleError::Refused("weak fairness action without its ENABLED guard".into())
        );
    }

    #[test]
    fn a_conjunct_that_folds_to_false_is_the_only_one_checked() {
        let mut atoms = Atoms::<(), ()>::default();
        for _ in 0..2 {
            atoms.state_atom(AtomKind::Pred(()), &(), String::new());
        }
        let temporal = [
            ("Q".into(), Tf::eventually(Tf::State(0, true))),
            ("P".into(), Tf::Bool(false)),
            ("R".into(), Tf::eventually(Tf::State(1, true))),
        ];
        let plan = |temporal: &[(String, Tf)]| {
            assemble(
                &PlanInput {
                    state_atoms: 2,
                    step_atoms: &atoms.step,
                    temporal,
                    assume: &[],
                    fair: &[],
                },
                &mut || Ok(()),
            )
            .unwrap()
        };
        let checked = |p: &PropertyPlan| -> Vec<String> {
            p.checks.iter().map(|c| c.property.clone()).collect()
        };

        let decided = plan(&temporal);
        assert_eq!(checked(&decided), ["P"]);
        assert_eq!(decided.state_order, [0; 0]);
        assert!(!decided.tautology);

        let both = plan(&[temporal[0].clone(), temporal[2].clone()]);
        assert_eq!(checked(&both), ["Q", "R"]);
        assert_eq!(both.state_order, [0, 1]);
    }

    /// Checks follow the cfg's order of PROPERTIES and atoms the order the translation met them;
    /// an atom no check reads has no number
    #[test]
    fn checks_and_atoms_keep_the_order_they_were_written_in() {
        let mut atoms = Atoms::<(), ()>::default();
        for _ in 0..5 {
            atoms.state_atom(AtomKind::Pred(()), &(), String::new());
        }
        let temporal = [
            ("Z".into(), Tf::eventually(Tf::State(3, true))),
            (
                "A".into(),
                Tf::and(vec![
                    Tf::eventually(Tf::State(2, true)),
                    Tf::eventually(Tf::State(0, true)),
                ]),
            ),
        ];
        let plan = assemble(
            &PlanInput {
                state_atoms: 5,
                step_atoms: &atoms.step,
                temporal: &temporal,
                assume: &[],
                fair: &[],
            },
            &mut || Ok(()),
        )
        .unwrap();
        assert_eq!(plan.state_order, [0, 2, 3]);
        let checks: Vec<(&str, &[usize])> = plan
            .checks
            .iter()
            .map(|c| (c.property.as_str(), c.tableau_atoms.as_slice()))
            .collect();
        assert_eq!(checks, [("Z", &[2][..]), ("A", &[1]), ("A", &[0])]);
        assert_eq!(plan.tableau_props, ["Z", "A"]);
        assert_eq!(plan.graph_state, [0, 1, 2]);
    }

    #[test]
    fn an_action_form_is_refused_only_where_folding_keeps_it() {
        let mut atoms = Atoms::<(), ()>::default();
        atoms.step_atom(AtomKind::Square { act: (), sub: () }, &(), String::new());
        let step = Tf::eventually(Tf::Step(0, true));
        let plan = |temporal: &[Tf], assume: &[Tf]| {
            let temporal: Vec<(String, Tf)> = temporal
                .iter()
                .enumerate()
                .map(|(i, f)| (format!("P{i}"), f.clone()))
                .collect();
            assemble(
                &PlanInput {
                    state_atoms: 0,
                    step_atoms: &atoms.step,
                    temporal: &temporal,
                    assume,
                    fair: &[],
                },
                &mut || Ok(()),
            )
            .map(|p| {
                let checked: Vec<String> = p.checks.into_iter().map(|c| c.property).collect();
                (checked, p.tautology)
            })
        };
        let refused = |name: &str| Err(AssembleError::ActionForm(name.to_string()));
        let (yes, no) = (Tf::Bool(true), Tf::Bool(false));
        let one = |name: &str| Ok((vec![name.to_string()], false));

        assert_eq!(plan(&[step.clone(), no.clone()], &[]), one("P1"));
        assert_eq!(plan(&[no.clone(), step.clone()], &[]), one("P0"));
        assert_eq!(plan(&[yes.clone(), step.clone()], &[]), refused("P1"));
        assert_eq!(plan(std::slice::from_ref(&step), &[]), refused("P0"));
        // an assumption stays beside a PROPERTY that folds to FALSE
        let assumed = std::slice::from_ref(&step);
        assert_eq!(
            plan(std::slice::from_ref(&no), assumed),
            refused(SPECIFICATION)
        );
        // nothing is left of a tautology to refuse
        let nothing = Ok((vec![], true));
        assert_eq!(plan(std::slice::from_ref(&yes), assumed), nothing);
        assert_eq!(plan(assumed, std::slice::from_ref(&no)), nothing);
        assert_eq!(plan(assumed, &[step.clone(), no]), nothing);
    }

    #[test]
    fn a_bare_action_is_refused_only_where_tlc_takes_one() {
        let action = FakeNode::Action;
        let host = FakeHost {
            loop_body: &action,
            dec_body: &action,
            base_body: &action,
        };
        let mut atoms = HostAtoms::<FakeHost<'_>>::default();
        let formula = Translator::new(&host, &mut atoms)
            .formula("P", &action, &0)
            .expect("an action is an atom");
        assert_eq!(formula, Tf::Step(0, true));
        assert!(matches!(
            atoms.step[..],
            [Atom {
                kind: AtomKind::Bare(FakeNode::Action),
                ..
            }]
        ));
        let plan = |f: Tf| {
            assemble(
                &PlanInput {
                    state_atoms: 0,
                    step_atoms: &atoms.step,
                    temporal: &[("P".into(), f)],
                    assume: &[],
                    fair: &[],
                },
                &mut || Ok(()),
            )
            .map(|p| p.tautology)
        };
        let misplaced = Err(AssembleError::ActionForm("P".into()));
        assert_eq!(plan(formula.clone()), misplaced);
        assert_eq!(plan(Tf::always(formula.clone())), misplaced);
        assert_eq!(plan(Tf::eventually(formula.clone())), misplaced);
        for taken in [
            Tf::always(Tf::eventually(formula.clone())),
            Tf::eventually(Tf::always(formula.clone())),
        ] {
            assert!(matches!(plan(taken), Err(AssembleError::Refused(_))));
        }
        assert_eq!(
            plan(Tf::or(vec![Tf::Bool(true), Tf::always(formula)])),
            Ok(true)
        );
    }

    #[derive(Clone, Debug)]
    enum FakeNode {
        StateAtom,
        Action,
        True,
        Fault,
        Or(Vec<FakeNode>),
        Eventually(Box<FakeNode>),
        RecCall(u32),
        DecCall(u32),
    }

    struct FakeHost<'p> {
        loop_body: &'p FakeNode,
        dec_body: &'p FakeNode,
        base_body: &'p FakeNode,
    }

    impl<'p> PropertyHost<'p> for FakeHost<'p> {
        type Node = FakeNode;
        type Binds = ();
        type Env = u32;
        type Error = TableauError;
        type CallKey = (u8, u32);

        fn shape(&self, e: &'p FakeNode, _env: &u32) -> Shape<'p, FakeNode, ()> {
            match e {
                FakeNode::Eventually(x) => Shape::Eventually(x),
                FakeNode::Or(xs) => Shape::Or(xs),
                _ => Shape::Other,
            }
        }

        fn unfold(
            &self,
            e: &'p FakeNode,
            env: &u32,
        ) -> Result<Option<(&'p FakeNode, u32)>, TableauError> {
            match e {
                FakeNode::RecCall(_) => Ok(Some((self.loop_body, *env))),
                FakeNode::DecCall(_) => {
                    if *env == 0 {
                        Ok(Some((self.base_body, 0)))
                    } else {
                        Ok(Some((self.dec_body, env - 1)))
                    }
                }
                _ => Ok(None),
            }
        }

        fn level(&self, e: &'p FakeNode, _env: &u32, _sem: LevelSemantics) -> Level {
            match e {
                FakeNode::StateAtom => Level::State,
                FakeNode::Action => Level::Action,
                FakeNode::True | FakeNode::Fault | FakeNode::Or(_) => Level::Constant,
                FakeNode::Eventually(_) | FakeNode::RecCall(_) | FakeNode::DecCall(_) => {
                    Level::Temporal
                }
            }
        }

        fn eval_constant(&self, e: &'p FakeNode, _env: &u32) -> ConstValue {
            match e {
                FakeNode::True | FakeNode::Or(_) => ConstValue::Bool(true),
                FakeNode::Fault => ConstValue::Raised(TableauError::DivisionByZero),
                _ => ConstValue::Unknown,
            }
        }

        fn guard(&self, _e: &'p FakeNode, _env: &u32) -> Result<Option<bool>, TableauError> {
            Ok(None)
        }

        fn instances(&self, _binds: &'p (), _env: &u32) -> Result<Vec<u32>, TableauError> {
            Ok(Vec::new())
        }

        fn scope_id(&self, env: &u32) -> usize {
            *env as usize
        }

        fn refuse(&self, msg: String) -> TableauError {
            TableauError::Eval(msg)
        }

        fn tableau_error(&self, _name: &str, error: TableauError) -> TableauError {
            error
        }

        fn recursive_call_key(&self, e: &'p FakeNode, env: &u32) -> Option<(u8, u32)> {
            match e {
                FakeNode::RecCall(id) => Some((*id as u8, *env)),
                FakeNode::DecCall(id) => Some((*id as u8, *env)),
                _ => None,
            }
        }
    }

    #[test]
    fn short_circuit_in_the_parent_cannot_hide_a_tableau_error() {
        let host = FakeHost {
            loop_body: &FakeNode::StateAtom,
            dec_body: &FakeNode::StateAtom,
            base_body: &FakeNode::StateAtom,
        };
        let expr = FakeNode::Eventually(Box::new(FakeNode::Or(vec![
            FakeNode::True,
            FakeNode::Fault,
        ])));
        let mut atoms = HostAtoms::<FakeHost<'_>>::default();
        assert_eq!(
            Translator::new(&host, &mut atoms).formula("Prop", &expr, &0),
            Err(TableauError::DivisionByZero)
        );
    }

    #[test]
    fn recursive_temporal_cycle_reports_stack_overflow_while_terminating_recursion_succeeds() {
        let loop_body = FakeNode::RecCall(1);
        let dec_body = FakeNode::DecCall(2);
        let base_body = FakeNode::Eventually(Box::new(FakeNode::StateAtom));
        let host = FakeHost {
            loop_body: &loop_body,
            dec_body: &dec_body,
            base_body: &base_body,
        };
        let mut atoms = HostAtoms::<FakeHost<'_>>::default();
        let mut tr = Translator::new(&host, &mut atoms);
        let cycle = FakeNode::RecCall(1);
        assert_eq!(
            tr.formula("Loop", &cycle, &0),
            Err(TableauError::StackOverflow)
        );

        let dec = FakeNode::DecCall(2);
        let tf = tr
            .formula("Reach", &dec, &5)
            .expect("terminating recursion must translate without StackOverflow");
        assert!(matches!(tf, Tf::Eventually(_)));
    }
}
