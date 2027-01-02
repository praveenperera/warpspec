//! When a cycle of views whose states only grow goes on for ever
//!
//! Under a VIEW a cycle can close in the view alone. Logs that share a growing prefix, or a
//! number that counts, which the VIEW drops, never meet a state again, and a trip that ran once,
//! or 64 times, proves no next one: a guard may read how long the logs are or how large the
//! number is. This module proves the next trip.
//!
//! A trip led from a state `w` to another of its view. It may have changed two kinds of
//! variable, and nothing else. It put the same entries `u` behind one prefix `P` that all the
//! logs it changed share and left the rest of each: a log is a variable that holds a sequence,
//! or a value of a function whose values are all sequences. And it moved some integers, each
//! counter `v` by an amount `d(v)` of its own: a counter is a variable that holds an integer, or
//! the value at one key of a function. Write `w + k` for the state with `u` put behind `P`
//! another `k` times and every counter `v` moved by another `k * d(v)`, so the trip went from
//! `w` to `w + 1`. [`Rules::kind`] gives an expression a [`Kind`] only where its value on the
//! step from `s + k` to `t + k` follows from its value on the step from `s` to `t` in the same
//! way for every `k` from 0, errors included. Where Next's actions and every atom of the
//! liveness checks have the kind of a value `k` does not change, Next steps from `s + k` to
//! `t + k` for one `k` only if it does for every `k`, with the same atoms. So the trip from `w`
//! to `w + 1` leads on from there to `w + 2`, and so on, and every trip has the atoms of the one
//! that was checked
//!
//! An expression with no kind proves nothing, so the check is refused. `Len(log) < 300` has
//! none: it compares a length with a number that does not grow. Nor has `n < 300` or `n % 2`
//! for a counter `n`. Two numbers that move by the same amount on each trip keep their
//! difference, so how they compare is fixed: two counters of one step, a counter that takes one
//! more on each trip and the length of a log that takes one more entry, or `2 * n` and `m`
//! where `m` moves twice as fast. Two that move by different amounts may pass each other on a
//! later trip, so how they compare has no kind. The value at a key `p` moves by the amount of
//! that key, whichever it is, so `c[p]` keeps how it compares with another count at the same
//! `p`, and with no other: [`Key`] tells when two keys are one. Nor does a trip under a
//! CONSTRAINT or ACTION_CONSTRAINT prove anything, as the replay runs Next without them
//!
//! `P` only grows, so a length keeps how it compares with a number below that of `P`, and where
//! `P` ends in the last entry of `u` it does so on every later trip, which fixes the last entry
//! of a log too. The first trip can lack both, where the logs start empty, and a later one has
//! them
//!
//! The numbers are TLA+'s integers, which have no end. TLC stops with an error where one leaves
//! 32 bits, and WarpSpec where one leaves its own range, and so a later trip may not be one
//! either could run. Neither runs it: both report a trip they took, and the behavior that
//! violates the property is one of the model whatever number a checker can hold. An overflow
//! would be an end of the checker, never a step the model refuses. Only the arithmetic of this
//! proof must fit, and where it does not there is no kind

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use super::formula::Plan;
use crate::eval::{Binding, Env, Machine};
use crate::value::Value;
use warpspec_sema::hir::{
    Bind, BuiltinId, ConstId, Expr, ExprKind, JavaNative, LetDef, Literal, LocalSlot, Name, PathEl,
};
use warpspec_tableau::frontend::AtomKind;

/// Expressions one proof may read, as it reads an operator's body again at each call
const FUEL: u32 = 1 << 20;

/// How a value depends on the number of trips `k` behind a state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    /// It does not. The number it is, where it is a literal
    Fixed(Option<i64>),
    /// An integer that each trip moves by `step`, which is not 0. Where it is known to be at
    /// least `n` past the length of `P`, `past` is that `n`, and `step` what `P` grows by
    Moving { step: i64, past: Option<i64> },
    /// `P` before a sequence that does not change
    Log,
    /// A function whose domain does not change and whose values are all [`Self::Log`]
    Logs,
    /// A function whose domain does not change and whose value at each key the trip moves by the
    /// amount it has there in [`Trip::amounts`] at this index
    Counts(usize),
    /// The value of such a function at a key: what it moves by is not known, only that it is the
    /// amount of that key
    Count(usize, Key),
}

/// What says that two keys are one value, in the state a step leaves and in the one it reaches
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Key {
    /// The value bound to slot `.1` of the frame with this number
    Bound(u32, usize),
    Const(ConstId),
    Int(i64),
}

const FIXED: Option<Kind> = Some(Kind::Fixed(None));

impl Kind {
    fn is_fixed(self) -> bool {
        matches!(self, Self::Fixed(_))
    }

    /// An integer that moves by `step`, or is fixed where that is 0
    fn moving(step: i64) -> Self {
        match step {
            0 => Self::Fixed(None),
            step => Self::Moving { step, past: None },
        }
    }

    /// Whether each trip changes `self` and `other` alike, so that none changes how two such
    /// values compare
    fn alike(self, other: Self) -> bool {
        match (self, other) {
            (Self::Moving { step: a, .. }, Self::Moving { step: b, .. }) => a == b,
            (Self::Fixed(_), Self::Fixed(_)) => true,
            (a, b) => a == b,
        }
    }

    /// The kind of a value that is one of the two
    fn either(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Fixed(a), Self::Fixed(b)) => Some(Self::Fixed(a.filter(|_| a == b))),
            (
                Self::Moving { step, past: a },
                Self::Moving {
                    step: other,
                    past: b,
                },
            ) => {
                let past = a.zip(b).map(|(a, b)| a.min(b));
                (step == other).then_some(Self::Moving { step, past })
            }
            (a, b) => a.alike(b).then_some(a),
        }
    }
}

/// What a trip did to each variable
#[derive(Clone, Debug, PartialEq, Eq)]
struct Trip {
    vars: Vec<Kind>,
    /// What it moved the value at each key of a function by, for each function it changed so
    amounts: Vec<Vec<(Value, i64)>>,
    /// Entries it put behind the prefix of every log it changed, 0 where it changed none
    entries: i64,
    /// Whether the prefix ended in the last of those entries already, as it does from then on
    ended: bool,
}

/// The proof that a trip around a cycle of views can be taken again and again
pub(crate) struct Growth<'a, 'p> {
    m: &'a Machine<'p>,
    plan: &'a Plan<'p>,
    /// Whether the model is [`uniform`] over the trip last asked about, as the trips of one walk
    /// mostly do the same
    typed: RefCell<Option<(Trip, bool)>>,
}

impl<'a, 'p> Growth<'a, 'p> {
    pub(crate) fn new(m: &'a Machine<'p>, plan: &'a Plan<'p>) -> Self {
        Self {
            m,
            plan,
            typed: RefCell::new(None),
        }
    }

    /// Whether the trip from `s` to `t`, two states of one view, repeats for ever: it only put
    /// the same values behind one prefix of every log it changed and moved some integers, and
    /// neither Next nor an atom of the checks can tell how often that happened before
    pub(crate) fn repeats(&self, s: &[Value], t: &[Value]) -> bool {
        // TLC's replay, which the trip is, steps through states a constraint prunes
        let constraints = self.m.constraints();
        if constraints.prunes_states() || constraints.prunes_steps() {
            return false;
        }
        let Some(trip) = grown(s, t) else {
            return false;
        };
        let mut typed = self.typed.borrow_mut();
        match &*typed {
            Some((known, answer)) if *known == trip => *answer,
            _ => {
                let answer = uniform(self.m, self.plan, &trip);
                *typed = Some((trip, answer));
                answer
            }
        }
    }
}

/// The elements of `v` where it is a sequence
fn sequence(v: &Value) -> Option<&[Value]> {
    match v {
        Value::Seq(xs, _) => Some(xs),
        _ => None,
    }
}

/// Each key of the function `v` with its value there
fn pairs(v: &Value) -> Option<Vec<(Value, &Value)>> {
    Some(match v {
        Value::Fun(xs, _) => xs.iter().map(|(k, x)| (k.clone(), x)).collect(),
        Value::Rec(xs, _) => xs.iter().map(|(k, x)| (Value::Str(k.clone()), x)).collect(),
        Value::Seq(xs, _) => (1..).map(Value::Int).zip(xs.iter()).collect(),
        _ => return None,
    })
}

/// What a trip from the function `a` to `b` moved the value at each key by, or None where it did
/// more than move integers
fn moved(a: &Value, b: &Value) -> Option<Vec<(Value, i64)>> {
    let (a, b) = (pairs(a)?, pairs(b)?);
    if a.len() != b.len() {
        return None;
    }
    let by = |(x, y): (&Value, &Value)| match (x, y) {
        _ if x == y => Some(0),
        (Value::Int(x), Value::Int(y)) => y.checked_sub(*x),
        _ => None,
    };
    a.into_iter()
        .zip(b)
        .map(|((key, x), (k, y))| Some((key == k).then_some(key)?).zip(by((x, y))))
        .collect()
}

/// What the trip from `s` to `t` did, or None where it did nothing, or more than move integers
/// and put the same values behind one prefix of every log it changed
fn grown(s: &[Value], t: &[Value]) -> Option<Trip> {
    let mut kinds = Vec::with_capacity(s.len());
    let mut amounts: Vec<Vec<(Value, i64)>> = Vec::new();
    let mut logs: Vec<(&[Value], &[Value])> = Vec::new();
    for (a, b) in s.iter().zip(t) {
        if a == b {
            kinds.push(Kind::Fixed(None));
            continue;
        }
        if let (Value::Int(a), Value::Int(b)) = (a, b) {
            kinds.push(Kind::moving(b.checked_sub(*a)?));
            continue;
        }
        if let Some(by) = moved(a, b) {
            // two functions moved alike keep how their values at one key compare
            let at = amounts.iter().position(|known| *known == by);
            kinds.push(Kind::Counts(at.unwrap_or(amounts.len())));
            if at.is_none() {
                amounts.push(by);
            }
            continue;
        }
        let before = logs.len();
        let nested = match (a, b) {
            (Value::Fun(a, _), Value::Fun(b, _)) => {
                for ((key, x), (k, y)) in a.iter().zip(b.iter()) {
                    if key != k {
                        return None;
                    }
                    logs.push((sequence(x)?, sequence(y)?));
                }
                a.len() == b.len()
            }
            (Value::Rec(a, _), Value::Rec(b, _)) => {
                for ((key, x), (k, y)) in a.iter().zip(b.iter()) {
                    if key != k {
                        return None;
                    }
                    logs.push((sequence(x)?, sequence(y)?));
                }
                a.len() == b.len()
            }
            // a function on 1..n
            (Value::Seq(a, _), Value::Seq(b, _)) if a.len() == b.len() => {
                for (x, y) in a.iter().zip(b.iter()) {
                    logs.push((sequence(x)?, sequence(y)?));
                }
                true
            }
            (Value::Seq(a, _), Value::Seq(b, _)) => {
                logs.push((a, b));
                kinds.push(Kind::Log);
                continue;
            }
            _ => return None,
        };
        if !nested || logs.len() == before {
            return None;
        }
        kinds.push(Kind::Logs);
    }
    let Some((&(first, last), rest)) = logs.split_first() else {
        let moved = kinds.iter().any(|kind| !kind.is_fixed());
        return moved.then_some(Trip {
            vars: kinds,
            amounts,
            entries: 0,
            ended: false,
        });
    };
    let more = last.len().checked_sub(first.len())?;
    let prefix = rest.iter().fold(first.len(), |n, (a, _)| {
        let shared = a.iter().zip(first).take_while(|(x, y)| x == y).count();
        n.min(shared)
    });
    let put = last.get(..prefix + more)?;
    let grew = |&(a, b): &(&[Value], &[Value])| {
        b.len() == a.len() + more
            && b[..prefix] == a[..prefix]
            && b[..prefix + more] == *put
            && b[prefix + more..] == a[prefix..]
    };
    logs.iter().all(grew).then_some(Trip {
        vars: kinds,
        amounts,
        entries: i64::try_from(more).ok()?,
        ended: prefix > 0 && put[prefix - 1] == put[prefix + more - 1],
    })
}

/// Whether neither an action of Next nor an atom of `plan`'s checks depends on how often `trip` was
/// taken
fn uniform<'p>(m: &Machine<'p>, plan: &Plan<'p>, trip: &Trip) -> bool {
    let Ok(actions) = m.next_actions() else {
        return false;
    };
    let uses = &m.prog.uses;
    let rules = Rules {
        m,
        trip,
        fuel: Cell::new(FUEL),
        frames: Cell::new(0),
    };
    // what an effect or a register gives can differ on the next trip
    let fixed = |e: &'p Expr, env: &Env<'p>| {
        uses.scoped(e, env).is_pure()
            && rules.kind(e, &rules.scope(env)).is_some_and(Kind::is_fixed)
    };
    let read = |e: &'p Expr, env: &Env<'p>| {
        uses.scoped(e, env).is_pure() && rules.changes(e, &rules.scope(env)).is_some()
    };
    actions.iter().all(|a| {
        let (pred, env) = a.predicate();
        fixed(pred, env)
    }) && plan.state.iter().chain(&plan.step).all(|a| match a.kind {
        AtomKind::Pred(e) | AtomKind::Bare(e) => fixed(e, &a.env),
        AtomKind::Enabled { act, sub }
        | AtomKind::Angle { act, sub, .. }
        | AtomKind::Square { act, sub }
        | AtomKind::Implied { act, sub } => fixed(act, &a.env) && read(sub, &a.env),
    })
}

/// What a local name stands for
enum Slot<'p> {
    /// A value, or None where its kind is not known, which only a use of it refuses, and what
    /// it is as a key
    Is(Option<Kind>, Option<Key>),
    Def(&'p LetDef),
}

struct Frame<'p> {
    slots: Vec<Slot<'p>>,
    next: Scope<'p>,
}

type Scope<'p> = Option<Rc<Frame<'p>>>;

fn push<'p>(scope: &Scope<'p>, slots: Vec<Slot<'p>>) -> Scope<'p> {
    Some(Rc::new(Frame {
        slots,
        next: scope.clone(),
    }))
}

/// The slot a local name stands for, and the scope that holds it
fn slot_of<'s, 'p>(slot: LocalSlot, scope: &'s Scope<'p>) -> Option<(&'s Slot<'p>, &'s Scope<'p>)> {
    let mut at = scope;
    for _ in 0..slot.depth {
        at = &at.as_ref()?.next;
    }
    Some((at.as_ref()?.slots.get(slot.idx as usize)?, at))
}

struct Rules<'a, 'p> {
    m: &'a Machine<'p>,
    /// The kind of each variable, in the state a step leaves and in the one it reaches
    trip: &'a Trip,
    fuel: Cell<u32>,
    /// Frames of bound values numbered so far
    frames: Cell<u32>,
}

impl<'p> Rules<'_, 'p> {
    /// The names of the environment startup left an action or an atom in
    fn scope(&self, env: &Env<'p>) -> Scope<'p> {
        let frame = env.as_ref()?;
        let id = self.frame();
        let slots = frame.slots.iter().enumerate().map(|(i, b)| match b {
            Binding::Val(Value::Int(n), _) => {
                Slot::Is(Some(Kind::Fixed(Some(*n))), Some(Key::Bound(id, i)))
            }
            Binding::Val(..) => Slot::Is(FIXED, Some(Key::Bound(id, i))),
            Binding::Thunk(e, env) | Binding::Arg(e, env, _) => self.argument(e, &self.scope(env)),
            Binding::Let(def, ..) => Slot::Def(def),
            Binding::Op(_) => Slot::Is(None, None),
        });
        Some(Rc::new(Frame {
            slots: slots.collect(),
            next: self.scope(&frame.next),
        }))
    }

    /// The number of a new frame of bound values
    fn frame(&self) -> u32 {
        let id = self.frames.get();
        self.frames.set(id + 1);
        id
    }

    /// What an operator's parameter stands for where `e` is its argument
    fn argument(&self, e: &'p Expr, scope: &Scope<'p>) -> Slot<'p> {
        Slot::Is(self.kind(e, scope), self.key(e, scope))
    }

    /// What `e` is as a key. An expression of a fixed kind may still have another value in the
    /// state a step reaches, so only a bound value, a constant and a literal are keys
    fn key(&self, e: &'p Expr, scope: &Scope<'p>) -> Option<Key> {
        match &e.kind {
            ExprKind::Lit(Literal::Int(n)) => Some(Key::Int(*n)),
            ExprKind::Const(id) => Some(Key::Const(*id)),
            ExprKind::Label(e) => self.key(e, scope),
            ExprKind::Local(slot) => match slot_of(*slot, scope)?.0 {
                Slot::Is(_, key) => *key,
                Slot::Def(_) => None,
            },
            _ => None,
        }
    }

    /// The kind of the value at `name` of the record whose fields move by `amounts`
    fn field(&self, amounts: usize, name: Name) -> Option<Kind> {
        let atom = self.m.prog.atom(name);
        let mut amounts = self.trip.amounts.get(amounts)?.iter();
        let (_, step) = amounts.find(|(key, _)| matches!(key, Value::Str(s) if s == atom))?;
        Some(Kind::moving(*step))
    }

    /// The least a number can be, where it is known to be so far past the prefix
    fn least(&self, kind: Kind) -> Option<i64> {
        match kind {
            Kind::Moving { past, .. } => past?.checked_add(i64::from(self.trip.ended)),
            _ => None,
        }
    }

    /// Whether `kind` is a position that holds the same entry on every trip, or none at all: one
    /// past the prefix, or its last where that is the last entry each trip puts there
    fn reads_alike(&self, kind: Kind) -> bool {
        self.least(kind).is_some_and(|n| n >= 1)
    }

    /// The kind of `e`'s value, or None where none is known
    fn kind(&self, e: &'p Expr, scope: &Scope<'p>) -> Option<Kind> {
        self.fuel.set(self.fuel.get().checked_sub(1)?);
        let kind = |e| self.kind(e, scope);
        match &e.kind {
            ExprKind::Lit(Literal::Int(n)) => Some(Kind::Fixed(Some(*n))),
            ExprKind::Lit(Literal::Str(_) | Literal::Bool(_)) | ExprKind::Const(_) => FIXED,
            ExprKind::Local(slot) => self.local(*slot, &[], scope),
            ExprKind::Label(e) | ExprKind::Prime(e) => kind(e),
            ExprKind::Var(v) | ExprKind::Primed(v) => self.trip.vars.get(v.index()).copied(),
            ExprKind::Call(id, args) => {
                let op = &self.m.prog.hir.ops[*id];
                // startup keeps one value of it, whatever the state
                if op.startup_reads_state {
                    return None;
                }
                let args: Vec<_> = args.iter().map(|e| self.argument(e, scope)).collect();
                let fixed = |slot: &Slot| matches!(slot, Slot::Is(Some(k), _) if k.is_fixed());
                // the same value from the same arguments, however it is computed
                if op.constant && args.iter().all(fixed) {
                    return FIXED;
                }
                if op.recursive || op.params.iter().any(|&arity| arity > 0) {
                    return None;
                }
                self.kind(&op.body, &push(&None, args))
            }
            ExprKind::CallLocal(slot, args) => self.local(*slot, args, scope),
            ExprKind::Builtin(id, args) => self.builtin(*id, args, scope),
            ExprKind::And(xs)
            | ExprKind::Or(xs)
            | ExprKind::SetEnum(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Product(xs) => self.fixed(xs, scope),
            ExprKind::Not(e) | ExprKind::Enabled(e) => self.fixed([&**e], scope),
            ExprKind::Field(e, name) => match kind(e)? {
                Kind::Fixed(_) => FIXED,
                Kind::Logs => Some(Kind::Log),
                Kind::Counts(amounts) => self.field(amounts, *name),
                Kind::Moving { .. } | Kind::Log | Kind::Count(..) => None,
            },
            // whether the log is as long as that
            ExprKind::In(at, set) | ExprKind::NotIn(at, set) if self.numbers_log(set, scope) => {
                self.reads_alike(kind(at)?).then_some(Kind::Fixed(None))
            }
            ExprKind::In(a, b) | ExprKind::NotIn(a, b) => self.fixed([&**a, &**b], scope),
            ExprKind::Implies(a, b) | ExprKind::Equiv(a, b) | ExprKind::FuncSet(a, b) => {
                self.fixed([&**a, &**b], scope)
            }
            // a variable Next has not assigned takes the other side, which is of its kind
            ExprKind::Eq(a, b) | ExprKind::Neq(a, b) => {
                let (a, b) = (kind(a)?, kind(b)?);
                (a.alike(b) || self.above(a, b, 1) || self.above(b, a, 1))
                    .then_some(Kind::Fixed(None))
            }
            ExprKind::If(test, a, b) => {
                self.fixed([&**test], scope)?;
                kind(a)?.either(kind(b)?)
            }
            ExprKind::Case(arms, other) => {
                self.fixed(arms.iter().map(|(test, _)| test), scope)?;
                let mut values = arms
                    .iter()
                    .map(|(_, e)| e)
                    .chain(other.as_deref())
                    .map(kind);
                let first = values.next()??;
                values.try_fold(first, |a, b| a.either(b?))
            }
            ExprKind::Let(group, body) => {
                let defs = group.defs.iter().map(Slot::Def).collect();
                self.kind(body, &push(scope, defs))
            }
            ExprKind::Quant(_, binds, body) | ExprKind::SetMap(body, binds) => {
                self.fixed([&**body], &self.bind(binds, scope)?)
            }
            ExprKind::Choose(bind, body) | ExprKind::SetFilter(bind, body) => {
                self.fixed([&**body], &self.bind(std::slice::from_ref(&**bind), scope)?)
            }
            ExprKind::FuncCons(binds, body) => {
                let inside = self.bind(binds, scope)?;
                match self.kind(body, &inside)? {
                    Kind::Fixed(_) => FIXED,
                    Kind::Log => Some(Kind::Logs),
                    // the value at each key of the domain moves as it does there
                    Kind::Count(amounts, key) => match &binds[..] {
                        [b] if b.n == 1 && !b.tuple => {
                            let own = inside.as_ref()?.slots.first()?;
                            matches!(own, Slot::Is(_, Some(bound)) if *bound == key)
                                .then_some(Kind::Counts(amounts))
                        }
                        _ => None,
                    },
                    Kind::Moving { .. } | Kind::Logs | Kind::Counts(_) => None,
                }
            }
            ExprKind::Record(fields) | ExprKind::RecordSet(fields) => {
                self.fixed(fields.iter().map(|(_, e)| e), scope)
            }
            ExprKind::Except(f, updates) => {
                let whole = match kind(f)? {
                    Kind::Fixed(_) => Kind::Fixed(None),
                    whole @ (Kind::Logs | Kind::Counts(_)) => whole,
                    Kind::Moving { .. } | Kind::Log | Kind::Count(..) => return None,
                };
                for (path, e) in updates {
                    for el in path {
                        match el {
                            PathEl::Idx(at) => self.fixed(at, scope)?,
                            PathEl::Field(_) => Kind::Fixed(None),
                        };
                    }
                    let entry = match (whole, &path[..]) {
                        (Kind::Logs, [_]) => Kind::Log,
                        (Kind::Counts(amounts), [PathEl::Field(name)]) => {
                            self.field(amounts, *name)?
                        }
                        (Kind::Counts(amounts), [PathEl::Idx(at)]) => match &at[..] {
                            [at] => Kind::Count(amounts, self.key(at, scope)?),
                            _ => return None,
                        },
                        // an update inside a log reads the log by its position
                        (Kind::Logs | Kind::Counts(_), _) => return None,
                        _ => Kind::Fixed(None),
                    };
                    let at = push(scope, vec![Slot::Is(Some(entry), None)]);
                    if !self.kind(e, &at)?.alike(entry) {
                        return None;
                    }
                }
                Some(whole)
            }
            ExprKind::App(f, args) => match kind(f)? {
                Kind::Fixed(_) => self.fixed(args, scope),
                Kind::Logs => self.fixed(args, scope).map(|_| Kind::Log),
                // the same entry on each trip, or none at all
                Kind::Log => match &args[..] {
                    [at] if self.reads_alike(kind(at)?) => FIXED,
                    _ => None,
                },
                Kind::Counts(amounts) => match &args[..] {
                    [at] => {
                        self.fixed([at], scope)?;
                        Some(Kind::Count(amounts, self.key(at, scope)?))
                    }
                    _ => None,
                },
                Kind::Moving { .. } | Kind::Count(..) => None,
            },
            ExprKind::Unchanged(e) => self.changes(e, scope),
            ExprKind::SquareAct(a, v) | ExprKind::AngleAct(a, v) => {
                self.fixed([&**a], scope)?;
                self.changes(v, scope)
            }
            ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Fresh(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Compose(..)
            | ExprKind::Temporal(..) => None,
        }
    }

    /// The fixed kind of a value computed from `parts` alone, where each of them is fixed
    fn fixed(&self, parts: impl IntoIterator<Item = &'p Expr>, scope: &Scope<'p>) -> Option<Kind> {
        parts
            .into_iter()
            .all(|e| self.kind(e, scope).is_some_and(Kind::is_fixed))
            .then_some(Kind::Fixed(None))
    }

    /// The fixed kind of whether a step changes `e`. Each side has the kinds of the other, part
    /// by part, so `e` may hold logs in a tuple, as `vars` does
    fn changes(&self, e: &'p Expr, scope: &Scope<'p>) -> Option<Kind> {
        match &e.kind {
            ExprKind::Tuple(parts) => {
                let all = parts.iter().all(|e| self.changes(e, scope).is_some());
                all.then_some(Kind::Fixed(None))
            }
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.m.prog.hir.ops[*id];
                let plain = !op.recursive && !op.startup_reads_state;
                plain.then(|| self.changes(&op.body, &None))?
            }
            _ => self.kind(e, scope).map(|_| Kind::Fixed(None)),
        }
    }

    /// The scope of a body under `binds`, whose sets read the scope outside and hold values no
    /// trip changes
    fn bind(&self, binds: &'p [Bind], scope: &Scope<'p>) -> Option<Scope<'p>> {
        self.fixed(binds.iter().map(|b| &b.set), scope)?;
        Some(binds.iter().fold(scope.clone(), |scope, b| {
            let id = self.frame();
            let bound = |i| Slot::Is(FIXED, Some(Key::Bound(id, i)));
            push(&scope, (0..b.n as usize).map(bound).collect())
        }))
    }

    /// The kind of the local name `slot`, applied to `args`
    fn local(&self, slot: LocalSlot, args: &'p [Expr], scope: &Scope<'p>) -> Option<Kind> {
        let (slot, at) = slot_of(slot, scope)?;
        match slot {
            Slot::Is(kind, _) => kind.filter(|_| args.is_empty()),
            Slot::Def(def) => {
                if def.recursive || def.params.iter().any(|&arity| arity > 0) {
                    return None;
                }
                if def.params.is_empty() {
                    return self.kind(&def.body, at);
                }
                let args = args.iter().map(|a| self.argument(a, scope)).collect();
                self.kind(&def.body, &push(at, args))
            }
        }
    }

    /// Whether `e` is the domain of a log
    fn numbers_log(&self, e: &'p Expr, scope: &Scope<'p>) -> bool {
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Domain, log) => match &log[..] {
                [log] => self.kind(log, scope) == Some(Kind::Log),
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether `a` is known to be at least `by` more than the literal `b` on every trip
    fn above(&self, a: Kind, b: Kind, by: i64) -> bool {
        let Kind::Fixed(Some(b)) = b else {
            return false;
        };
        self.least(a)
            .zip(b.checked_add(by))
            .is_some_and(|(a, b)| a >= b)
    }

    /// The fixed kind of whether `a < b`: of two numbers that move alike, or of one whose least
    /// value already decides it
    fn orders(&self, a: Kind, b: Kind) -> Option<Kind> {
        let counts = matches!(a, Kind::Moving { .. } | Kind::Count(..)) && a.alike(b);
        (counts || self.above(a, b, 0) || self.above(b, a, 1)).then_some(Kind::Fixed(None))
    }

    /// The kind of a built-in operator's value. One that reads a log or a number that moves has a
    /// rule here, and the value of any other follows from its arguments alone
    fn builtin(&self, id: BuiltinId, args: &'p [Expr], scope: &Scope<'p>) -> Option<Kind> {
        use BuiltinId as B;
        use Kind::{Count, Counts, Fixed, Log, Logs, Moving};
        let kinds = args
            .iter()
            .map(|a| self.kind(a, scope))
            .collect::<Option<Vec<_>>>()?;
        let entries = self.trip.entries;
        let sum =
            |past: Option<i64>, n: Option<i64>| past.zip(n).and_then(|(a, b)| a.checked_add(b));
        match (id, kinds.as_slice()) {
            (_, all) if all.iter().all(|k| k.is_fixed()) => FIXED,
            (B::Len, [Log]) => Some(Moving {
                step: entries,
                past: Some(0),
            }),
            (B::Concat | B::Append, [Log, Fixed(_)]) => Some(Log),
            // from past the prefix, to an end that moves with it
            (B::SubSeq, [Log, from, Moving { step, .. }])
                if self.reads_alike(*from) && *step == entries =>
            {
                FIXED
            }
            // all of the prefix
            (B::SubSeq, [Log, Fixed(Some(1)), Moving { past, .. }])
                if past.is_some_and(|n| n >= 0) =>
            {
                Some(Log)
            }
            (B::Plus, &[Moving { step, past }, Fixed(n)] | &[Fixed(n), Moving { step, past }]) => {
                let past = sum(past, n);
                Some(Moving { step, past })
            }
            (B::Plus, &[Moving { step: a, .. }, Moving { step: b, .. }]) => {
                a.checked_add(b).map(Kind::moving)
            }
            (B::Minus, &[Moving { step, past }, Fixed(n)]) => {
                let past = sum(past, n.and_then(i64::checked_neg));
                Some(Moving { step, past })
            }
            (B::Minus, &[Moving { step: a, .. }, Moving { step: b, .. }]) => {
                a.checked_sub(b).map(Kind::moving)
            }
            (B::Minus, &[Fixed(_), Moving { step, .. }]) | (B::Neg, &[Moving { step, .. }]) => {
                step.checked_neg().map(Kind::moving)
            }
            (
                B::Times,
                &[Moving { step, .. }, Fixed(Some(n))] | &[Fixed(Some(n)), Moving { step, .. }],
            ) => step.checked_mul(n).map(Kind::moving),
            (B::Plus, &[count @ Count(..), Fixed(_)] | &[Fixed(_), count @ Count(..)])
            | (B::Minus, &[count @ Count(..), Fixed(_)]) => Some(count),
            (B::Minus, &[a @ Count(..), b @ Count(..)]) => a.alike(b).then_some(Fixed(None)),
            (B::Domain, [Logs | Counts(_)]) => FIXED,
            // `a < b` and `b <= a` are one question
            (B::Lt | B::Ge, &[a, b]) => self.orders(a, b),
            (B::Gt | B::Le, &[a, b]) => self.orders(b, a),
            (B::Java(JavaNative::IsPrefix), [Log, Log]) => FIXED,
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::Budget;

    fn sequence_of(xs: impl Iterator<Item = Value>) -> Value {
        Value::seq(xs.collect(), Budget::TLC32_TEST).expect("a sequence")
    }

    fn log(entries: &[i64]) -> Value {
        sequence_of(entries.iter().copied().map(Value::Int))
    }

    fn logs(all: &[&[i64]]) -> Value {
        sequence_of(all.iter().map(|entries| log(entries)))
    }

    fn logs_only(vars: Vec<Kind>, entries: i64) -> Trip {
        Trip {
            vars,
            amounts: Vec::new(),
            entries,
            ended: false,
        }
    }

    #[test]
    fn a_trip_puts_the_same_entries_behind_one_prefix_of_every_log_it_changes() {
        let n = Value::Int(7);
        // 1 2 before both logs, and the trip put 3 there
        let s = [logs(&[&[1, 2, 9], &[1, 2]]), n.clone()];
        let t = [logs(&[&[1, 2, 3, 9], &[1, 2, 3]]), n.clone()];
        let vars = vec![Kind::Logs, Kind::Fixed(None)];
        assert_eq!(grown(&s, &t), Some(logs_only(vars, 1)));
        let (s, t) = ([log(&[1, 9])], [log(&[1, 2, 1, 9])]);
        assert_eq!(grown(&s, &t), None, "the whole log is the prefix");
        let (s, t) = ([log(&[1])], [log(&[1, 2, 2])]);
        let vars = vec![Kind::Log];
        assert_eq!(grown(&s, &t), Some(logs_only(vars, 2)));
    }

    #[test]
    fn a_trip_moves_each_integer_by_an_amount_of_its_own() {
        let moving = |step| Kind::Moving { step, past: None };
        let ints = |xs: [i64; 3]| xs.map(Value::Int);
        let trip = |vars: [Kind; 3], entries| Some(logs_only(vars.to_vec(), entries));
        let (s, t) = (ints([0, 5, 9]), ints([1, 3, 9]));
        let vars = [moving(1), moving(-2), Kind::Fixed(None)];
        assert_eq!(grown(&s, &t), trip(vars, 0));
        let s = [Value::Int(4), log(&[1]), Value::Int(0)];
        let t = [Value::Int(6), log(&[1, 2]), Value::Int(1)];
        let vars = [moving(2), Kind::Log, moving(1)];
        assert_eq!(grown(&s, &t), trip(vars, 1));
        // one that leaves the range of a step is no trip, and neither is one beside a change of
        // another kind
        let far = ints([0, i64::MIN, 0]);
        assert_eq!(grown(&far, &ints([1, i64::MAX, 0])), None);
        let word = |b| [Value::Int(0), Value::Bool(b)];
        assert_eq!(grown(&word(false), &word(true)), None);
    }

    #[test]
    fn a_trip_moves_the_value_at_each_key_by_an_amount_of_its_own() {
        let counts = |xs: &[i64]| log(xs);
        let amounts = |by: &[i64]| {
            let keys = (1..).map(Value::Int);
            keys.zip(by.iter().copied()).collect::<Vec<_>>()
        };
        // the first two move alike, the third does not
        let s = [counts(&[0, 5]), counts(&[7, 7]), counts(&[0, 0])];
        let t = [counts(&[1, 5]), counts(&[8, 7]), counts(&[0, 1])];
        let trip = grown(&s, &t).expect("a trip");
        let at = |i| Kind::Counts(i);
        assert_eq!(trip.vars, [at(0), at(0), at(1)]);
        assert_eq!(trip.amounts, [amounts(&[1, 0]), amounts(&[0, 1])]);
        // a value of another kind may stay, and not change
        let held = |n, b| sequence_of([Value::Int(n), Value::Bool(b)].into_iter());
        let trip = grown(&[held(0, true)], &[held(2, true)]).expect("a trip");
        assert_eq!(trip.amounts, [amounts(&[2, 0])]);
        assert_eq!(grown(&[held(0, true)], &[held(2, false)]), None);
    }

    #[test]
    fn a_prefix_has_ended_once_it_ends_in_the_last_entry_put_behind_it() {
        let ended = |s: &[i64], t: &[i64]| grown(&[log(s)], &[log(t)]).expect("a trip").ended;
        assert!(!ended(&[], &[7]));
        assert!(ended(&[7], &[7, 7]));
        assert!(!ended(&[8], &[8, 7]));
        assert!(ended(&[8, 7], &[8, 7, 9, 7]));
        assert!(!ended(&[7, 9], &[7, 9, 9, 7]));
    }

    #[test]
    fn any_other_change_is_no_growth() {
        let s = logs(&[&[1, 9], &[1]]);
        for t in [
            // the entries after the prefix changed
            logs(&[&[1, 2, 8], &[1, 2]]),
            // one log grew by more, by another entry, or not at all
            logs(&[&[1, 2, 2, 9], &[1, 2]]),
            logs(&[&[1, 2, 9], &[1, 3]]),
            logs(&[&[1, 2, 9], &[1]]),
            // a log was cut, or the prefix was
            logs(&[&[1], &[]]),
            logs(&[&[2, 2, 9], &[2, 2]]),
            Value::Int(1),
        ] {
            assert_eq!(grown(std::slice::from_ref(&s), &[t]), None);
        }
        assert_eq!(
            grown(std::slice::from_ref(&s), std::slice::from_ref(&s)),
            None
        );
        assert_eq!(grown(&[Value::Int(1)], &[log(&[1])]), None);
    }
}
