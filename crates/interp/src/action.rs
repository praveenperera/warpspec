//! Successor enumeration, as TLC's `getNextStates`: an action's conjuncts are taken left to
//! right, `x' = e` assigns `x'` when it is not yet assigned (and compares it otherwise),
//! `x' \in S` assigns each member of `S` in turn, disjunctions and `\E` branch, `\A` is the
//! conjunction over its domain, IF and CASE pick their arm, and any other conjunct is a
//! guard. Every way to reach the end of the conjuncts with every primed variable assigned
//! is one generated successor, duplicates included, as TLC counts them
//!
//! The startup split supplies the action and its context for the entire successor walk

pub(crate) mod split;

use std::cell::Cell;
use std::collections::BTreeSet;
use std::ops::Deref;
use std::rc::Rc;

use crate::check::NonBooleanInit;
use crate::constraints::Asked;
use crate::diagnostic::{Held, ValueSource};
use crate::early::{self, Known};
use crate::error::{Fault, R};
use crate::eval::{
    ActionApplication, AssignmentWalk, Binding, Callback, Closure, Control, Ctx, Defer, Drawn,
    Elements, Env, LetFrom, Machine, Members, St, let_frame, lookup, push,
};
use crate::list::List;
use crate::load::InitNode;
use crate::value::{self, Value};
use warpspec_sema::alias::{
    self, FreshRef, Host as AliasHostTrait, Local, Order, Part, Target, UnchangedError, Why,
};
use warpspec_sema::evaluation::{AfterAssigned, Entry, Walk};
use warpspec_sema::hir::{
    BuiltinId, Expr, ExprId, ExprKind, FreshVar, LetGroup, LocalSlot, OpId, Ops,
};

/// TLC prints operator arguments as part of the call but they are not state values
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LabelArgs<T, S> {
    Values(T),
    WithOperator(S),
}

/// The action a successor comes from, as TLC splits Next into actions: the innermost
/// operator applied to constant arguments, with those arguments
#[derive(Clone, Debug)]
pub(crate) struct Act(Label);

/// What a [`Label`] names
#[derive(Debug)]
pub(crate) struct Called {
    pub name: Rc<str>,
    pub args: Option<LabelArgs<List<Value>, Rc<str>>>,
    /// Which of TLC's actions it is, its index in the ordered startup split of Next
    pub split: u64,
}

/// A step's action as a trace names it: the operator, and the arguments TLC lists as its
/// context. Every step an action takes shares one, as a search keeps a label for each state
#[derive(Clone, Debug)]
pub(crate) struct Label(Rc<Called>);

impl Deref for Label {
    type Target = Called;

    fn deref(&self) -> &Called {
        &self.0
    }
}

impl Deref for Act {
    type Target = Called;

    fn deref(&self) -> &Called {
        &self.0
    }
}

impl Called {
    /// The call a state graph labels its edges with, `Send(r1,r2)`, its arguments with no
    /// space between them as TLC writes them there
    pub fn graph_label(&self) -> String {
        match &self.args {
            None => self.name.to_string(),
            Some(LabelArgs::Values(xs)) => {
                let args: Vec<String> = xs.iter().map(ToString::to_string).collect();
                format!("{}({})", self.name, args.join(","))
            }
            Some(LabelArgs::WithOperator(s)) => format!("{}({s})", self.name),
        }
    }
}

impl Label {
    pub fn new(called: Called) -> Self {
        Self(Rc::new(called))
    }

    /// Whether both are the one label of an action's steps
    pub fn shared(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    /// The application, `Send(p1, <<0, 1>>)`, when the operator has parameters
    pub fn call(&self) -> Option<String> {
        let args = match self.args.as_ref()? {
            LabelArgs::Values(xs) => xs,
            LabelArgs::WithOperator(s) => return Some(format!("{}({s})", self.name)),
        };
        let shown: Vec<String> = args.iter().map(ToString::to_string).collect();
        Some(format!("{}({})", self.name, shown.join(", ")))
    }
}

impl Act {
    pub fn new(name: &str) -> Self {
        Self::called(Called {
            name: Rc::from(name),
            args: None,
            split: 0,
        })
    }

    pub fn called(called: Called) -> Self {
        Self(Label::new(called))
    }

    /// Which of TLC's actions this is, among those Next splits into
    pub fn split(&self) -> u64 {
        self.split
    }

    /// The label a successor from this action is traced under
    pub fn label(&self) -> Label {
        self.0.clone()
    }
}

/// Adapter connecting [`Enum`] to [`warpspec_sema::alias`]
struct AliasHost<'a, 'm, 'p, 's, 'k>(&'a Enum<'m, 'p, 's, 'k>);

impl<'p> AliasHostTrait<'p> for AliasHost<'_, '_, 'p, '_, '_> {
    type Frames = Env<'p>;
    type Error = Fault;

    fn ops(&self) -> &'p Ops {
        &self.0.m.prog.hir.ops
    }

    fn max_depth(&self) -> u32 {
        20_000
    }

    fn global(&self) -> Self::Frames {
        None
    }

    fn let_group(
        &mut self,
        frames: &Self::Frames,
        _site: ExprId,
        group: &'p LetGroup,
    ) -> Self::Frames {
        let_frame(group, frames, self.0.let_from())
    }

    fn arguments(
        &mut self,
        callee: &Self::Frames,
        _site: ExprId,
        arities: &[u32],
        args: &'p [Expr],
        caller: &Self::Frames,
    ) -> Result<Self::Frames, Self::Error> {
        let slots = self.0.lazy_args(args, Some(arities), caller)?;
        Ok(push(callee, slots))
    }

    fn local(&self, frames: &Self::Frames, slot: LocalSlot) -> Local<'p, Self::Frames> {
        let (b, frame) = lookup(frames, slot);
        match b {
            Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => Local::Alias(x, tenv.clone()),
            Binding::Let(d, ..) => Local::Let(d, Some(frame.clone())),
            Binding::Op(Closure::Global(id)) => Local::Global(*id),
            Binding::Op(Closure::Let(d, f)) => Local::Let(d, Some(f.clone())),
            Binding::Val(_) | Binding::Op(Closure::Lambda(..) | Closure::Undefined) => Local::Value,
        }
    }

    fn is_kept(&self, op: OpId) -> Result<bool, Self::Error> {
        self.0.m.kept(op)
    }

    fn is_apart(&self, fresh: &FreshVar) -> bool {
        self.0.apart(fresh)
    }
}

/// A successor as the enumeration holds it, every variable assigned in place: the search
/// probes and checks it there, and builds a state of its own only for one it keeps
#[derive(Clone, Copy)]
pub(crate) struct Succ<'a>(&'a [Option<Value>]);

impl<'a> Succ<'a> {
    /// The successor in `next`, when every variable is assigned
    pub(crate) fn complete(next: &'a [Option<Value>]) -> Option<Self> {
        next.iter().all(Option::is_some).then_some(Succ(next))
    }

    /// Variable `i`'s value
    pub fn get(self, i: usize) -> &'a Value {
        self.0[i]
            .as_ref()
            .expect("a successor has every variable assigned")
    }

    /// The values, in variable order
    pub fn iter(self) -> impl ExactSizeIterator<Item = &'a Value> + 'a {
        let all = self.0;
        (0..all.len()).map(move |i| Succ(all).get(i))
    }

    /// The successor as a state of its own
    pub fn to_list(self) -> List<Value> {
        self.iter().cloned().collect()
    }

    /// The state as `St`, which reads it in place
    pub fn st(self) -> St<'a> {
        St::Partial(self.0)
    }

    /// The hash of the state built from it, [`Value::hash64`] of its sequence
    pub fn hash64(self) -> u64 {
        Value::seq_hash(self.iter())
    }

    /// Whether it holds the values of state `t`
    pub fn same_as(self, t: &[Value]) -> bool {
        t.len() == self.0.len() && self.iter().zip(t).all(|(a, b)| a == b)
    }
}

type RecoveryVisit<'a> = dyn FnMut(&[Option<Value>], &Act) -> R<bool> + 'a;

/// Receives what an enumeration finds; returns false to stop it
pub(crate) enum Sink<'s> {
    /// Each successor, every variable assigned: the next state, the action's name, and what
    /// the enumeration asked of its CONSTRAINT
    Succ(&'s mut dyn FnMut(Succ<'_>, &Act, &Known) -> R<bool>),
    /// Finish the matching action without entering another action during TLC recovery
    Recovery(&'s Cell<Option<u64>>, &'s mut RecoveryVisit<'s>),
    /// Collect one full StateVec (including partial states) before checking any successor
    Batch(&'s mut RecoveryVisit<'s>),
    /// Each ENABLED witness: the successor as far as the action assigned it, which TLC's
    /// `enabled` takes whatever it left unassigned
    Witness(&'s mut dyn FnMut(St<'_>) -> R<bool>),
    /// Intermediate states collected by the first operand of `A \cdot B`, matching TLC's
    /// `StateVec` (accepting partial states without checking allAssigned or CONSTRAINT)
    Collect(&'s mut Vec<Vec<Option<Value>>>),
}

impl<'s> Sink<'s> {
    pub fn new(emit: &'s mut dyn FnMut(Succ<'_>, &Act, &Known) -> R<bool>) -> Self {
        Sink::Succ(emit)
    }

    fn witness(&self) -> bool {
        matches!(self, Sink::Witness(_))
    }
}

/// How an enumeration of Init treats its first `x \in S` choice, the one TLC reaches first
/// in its depth-first walk of Init: a parallel search hands the choice's members to worker
/// threads, which give each member's initial states back for the coordinator to take in
/// member order, so the states come in exactly the serial walk's order
pub(crate) enum Fork<'f> {
    /// The coordinator's walk: it may hand the members to `Fanout`, and emits what comes
    /// before and after the choice itself
    Fan(&'f mut dyn Fanout),
    /// A worker's walk: it assigns the choice only the members the feed hands it, ignoring
    /// every state before the choice, and stops once none is left, as the coordinator emits
    /// the rest. It never evaluates the choice's set, which the coordinator has listed
    Take(&'f mut dyn MemberFeed),
}

/// Where a worker's walk of Init gets the members of the first choice it takes
pub(crate) trait MemberFeed {
    /// The next member to walk, or `None` once this worker has no more to take. The walk of
    /// the member before it, if any, is over
    fn next(&mut self) -> R<Option<Value>>;
}

/// The coordinator's side of a parallel Init: what decides whether to hand a choice's members
/// to the workers, and what the workers made of them
pub(crate) trait Fanout {
    /// Whether to hand members `done..n` of the first choice to the workers, the members
    /// before `done` having been walked on this thread
    fn wants(&mut self, n: u128, done: u128) -> bool;
    /// How many members one window hands to the workers
    fn chunk(&self) -> usize;
    /// What the workers made of `members`, which follow each other in the choice, from the
    /// first
    fn window(&mut self, members: Vec<Value>) -> R<Window>;
    /// Says whether every invariant holds on the state emitted next, as a worker found
    fn hint(&mut self, invariants_hold: bool);
}

/// What the workers made of a window of a choice's members, from the window's first
pub(crate) struct Window {
    /// The initial states of each member they finished, in member order and Init's order
    pub done: Vec<Vec<FannedState>>,
    /// What the members after `done` are
    pub then: WindowEnd,
}

/// The members after a window's finished ones
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WindowEnd {
    /// Not walked yet, so the next window starts at the first of them: the window held no
    /// more, or its states filled its budget, or one of them may fail an invariant, past
    /// which the check may not need Init's states
    Continue,
    /// The first is one the workers could not finish exactly as this thread would, so this
    /// thread walks it and every later one itself
    HandBack,
}

/// An initial state a worker found, with whether every invariant holds on it
pub(crate) struct FannedState {
    pub vars: Vec<Value>,
    /// True only when the worker evaluated each invariant to TRUE on it
    pub invariants_hold: bool,
}

/// The conjuncts still to take
enum Cont<'c, 'p> {
    Exprs {
        xs: &'p [Expr],
        env: Env<'p>,
        next: Option<&'c Cont<'c, 'p>>,
    },
    Pairs {
        items: &'c [(&'p Expr, Env<'p>)],
        next: Option<&'c Cont<'c, 'p>>,
    },
    /// TLC's `ActionItemList.CHANGED` (`-3`), pushed by `<<A>>_v`: checks `v' # v` after `A`
    Changed {
        sub: &'p Expr,
        env: Env<'p>,
        next: Option<&'c Cont<'c, 'p>>,
    },
}

/// What one instance of a `\A` over actions comes to
enum Instance<'p> {
    /// A guard that holds, so the next instance follows
    Holds,
    /// A guard that fails, so no successor follows
    Fails,
    /// An action to walk, past the IFs already decided
    Walks(&'p Expr),
}

struct Enum<'m, 'p, 's, 'k> {
    m: &'m Machine<'p>,
    /// The state unprimed variables read: the state Next steps from, or the initial state
    /// an ENABLED in Init reads as far as Init has assigned it
    s: St<'m>,
    next: &'m mut Vec<Option<Value>>,
    sink: &'k mut Sink<'s>,
    walk: Walk,
    /// The action being evaluated where an error was raised, innermost first
    failed_in: Option<Rc<str>>,
    failed_split: Option<u64>,
    /// The successor Next completed with a variable unassigned, which stopped it
    partial: Option<Partial>,
    /// Enumerating Next's successors: what this branch has asked of their CONSTRAINT
    early: Option<Known>,
    /// How Init's first choice is split across threads, until it is reached
    fork: Option<Fork<'k>>,
    /// A worker's walk has not reached its choice yet, so it drops the states it emits, which
    /// the coordinator emits itself
    skipping: bool,
    /// Where the top-level walk of Next (`Worker`) counts the intermediate states of each `\cdot`
    /// as generated (`Tool.java` `nss.incrementStatesGenerated(sz)`); none inside both operands of
    /// `\cdot` (`StateVec` and the anonymous `INextStateFunctor` wrapper, whose
    /// `incrementStatesGenerated` is a no-op)
    composed: Option<&'k Cell<u64>>,
    /// True when the error was raised inside an action composition `A \cdot B`
    in_compose: bool,
    callback: Callback,
}

/// A successor Next completed with a variable unassigned, which TLC reports as an error and
/// traces with `null` for each such variable
#[derive(Clone, Debug)]
pub(crate) struct Partial {
    pub vars: Vec<Option<Value>>,
    pub label: Label,
}

/// Why enumerating a state's successors stopped
#[derive(Debug)]
pub(crate) struct NextFault {
    pub fault: Fault,
    /// The action it was raised in, innermost first
    pub action: Option<Rc<str>>,
    /// Which of TLC's actions it was raised in ([`Act::split`])
    pub split: Option<u64>,
    /// The successor left incomplete, when that is what raised it
    pub partial: Option<Box<Partial>>,
    /// Intermediate states counted as generated by top-level `\cdot` before the error
    pub extra_generated: u64,
    /// True when the error was raised inside an action composition `A \cdot B`
    pub in_compose: bool,
}

/// A refusal from the sink supplies no evidence about generation or its counts
pub(crate) fn generation_result<T>(result: Result<T, NextFault>) -> R<Result<T, NextFault>> {
    match result {
        Err(f) if f.fault.is_refusal() => Err(f.fault),
        other => Ok(other),
    }
}

/// Enumerates each startup action from the partial next state and returns the count of
/// extra intermediate states counted as generated by top-level `\cdot` (`Tool.java`
/// `nss.incrementStatesGenerated`). An error comes with the name of the action it was raised
/// in, the successor it left incomplete, and any extra generated count recorded beforehand
pub(crate) fn enumerate_named<'p>(
    m: &Machine<'p>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    sink: &mut Sink<'_>,
) -> Result<u64, NextFault> {
    enumerate_counting(m, s, next, sink, &Cell::new(0))
}

/// [`enumerate_named`] from TLC's action `first` on. An error comes with the index of the
/// action it was raised in
pub(crate) fn enumerate_from(
    m: &Machine<'_>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    sink: &mut Sink<'_>,
    first: usize,
) -> Result<u64, (usize, NextFault)> {
    let at = Cell::new(first);
    enumerate_actions(m, s, next, sink, Actions::From(&at), &Cell::new(0))
        .map_err(|e| (at.get(), e))
}

/// [`enumerate_named`], with the intermediate states counted so far in `composed`: all of a
/// composition's before its first successor, so the sink reads how many TLC has generated where
/// the search stops
pub(crate) fn enumerate_counting(
    m: &Machine<'_>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    sink: &mut Sink<'_>,
    composed: &Cell<u64>,
) -> Result<u64, NextFault> {
    enumerate_actions(m, s, next, sink, Actions::All, composed)
}

/// Collect one StateVec before ModelChecker.doNext starts checking it
pub(crate) fn diagnostic_action(
    m: &Machine<'_>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    index: usize,
    emit: &mut RecoveryVisit<'_>,
) -> Result<u64, NextFault> {
    let boundary = Cell::new(None);
    enumerate_actions(
        m,
        s,
        next,
        &mut Sink::Recovery(&boundary, emit),
        Actions::One(index),
        &Cell::new(0),
    )
}

/// Every successor action `index` gives from `s`, as TLC's liveness revisit generates them
/// all before checking any (`Tool.getNextStates(action, s)`), so no CONSTRAINT is asked as
/// they are built
pub(crate) fn action_states(
    m: &Machine<'_>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    index: usize,
    sink: &mut Sink<'_>,
) -> Result<u64, NextFault> {
    enumerate_actions(m, s, next, sink, Actions::One(index), &Cell::new(0))
}

/// Which of the actions Next splits into an enumeration runs
enum Actions<'a> {
    All,
    One(usize),
    /// From this one on, left at the one that runs
    From(&'a Cell<usize>),
}

fn enumerate_actions(
    m: &Machine<'_>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    sink: &mut Sink<'_>,
    actions: Actions<'_>,
    composed: &Cell<u64>,
) -> Result<u64, NextFault> {
    composed.set(0);
    // only the search's own enumeration asks the CONSTRAINT as it builds a successor
    let batched =
        matches!(sink, Sink::Recovery(..) | Sink::Batch(..)) || matches!(actions, Actions::One(_));
    let mut e = Enum {
        m,
        s: St::Full(s),
        next,
        sink,
        walk: Walk::Next(m.prog.after_assigned),
        failed_in: None,
        failed_split: None,
        partial: None,
        early: (!batched
            && (m.constraints().conjuncts(Asked::All).first()).is_some_and(|c| c.early.is_some()))
        .then_some(Known::NONE),
        fork: None,
        skipping: false,
        composed: Some(composed),
        in_compose: false,
        callback: m.callback(),
    };
    let walk = m
        .next_actions()
        .map_err(|e| match e {
            split::SplitFailure::Refused(f) => f,
            split::SplitFailure::Startup(m) => Fault::unsupported(m),
        })
        .and_then(|all| {
            s.iter().try_for_each(|v| m.clear_sources(v))?;
            let selected = match actions {
                Actions::All => 0..all.len(),
                Actions::One(i) => i..i + 1,
                Actions::From(at) => at.get()..all.len(),
            };
            for i in selected {
                if let Actions::From(at) = actions {
                    at.set(i);
                }
                let action = &all[i];
                if !e.go(action.pred, &action.env, None, &action.act)? {
                    break;
                }
            }
            Ok(())
        });
    match walk {
        Ok(_) => Ok(composed.get()),
        Err(fault) => Err(NextFault {
            fault,
            action: e.failed_in.take(),
            split: e.failed_split.take(),
            partial: e.partial.take().map(Box::new),
            extra_generated: composed.get(),
            in_compose: e.in_compose,
        }),
    }
}

/// Collects the intermediate states of `a` from `s` starting from an empty next state, as
/// TLC's `Tool.eval` evaluates the left operand of `A \cdot B` in action-level formulas
pub(crate) fn compose_states<'p>(
    m: &Machine<'p>,
    a: &'p Expr,
    env: &Env<'p>,
    s: St<'_>,
) -> R<Vec<Vec<Option<Value>>>> {
    let mut t_buf = vec![None; m.prog.hir.vars.len()];
    let mut iss = Vec::new();
    let mut sink = Sink::Collect(&mut iss);
    let mut e = Enum {
        m,
        s,
        next: &mut t_buf,
        sink: &mut sink,
        walk: Walk::Next(m.prog.after_assigned),
        failed_in: None,
        failed_split: None,
        partial: None,
        early: None,
        fork: None,
        skipping: false,
        composed: None,
        in_compose: false,
        callback: m.callback(),
    };
    e.go(a, env, None, &Act::new("Next"))?;
    Ok(iss)
}

/// Enumerates the initial states the predicate `a` allows, as TLC's `getInitStates`: `x = e`
/// and `x \in S` assign an unassigned variable, as `x' = e` does in an action. With a `fork`,
/// Init's first choice is split across threads ([`Fork`])
pub(crate) fn enumerate_init<'p, 's, 'k>(
    m: &Machine<'p>,
    a: &'p Expr,
    next: &mut Vec<Option<Value>>,
    sink: &'k mut Sink<'s>,
    fork: Option<Fork<'k>>,
) -> Result<(), NextFault> {
    let mut e = Enum {
        m,
        s: St::None,
        next,
        sink,
        walk: Walk::Init,
        failed_in: None,
        failed_split: None,
        partial: None,
        early: None,
        skipping: matches!(fork, Some(Fork::Take(_))),
        fork,
        composed: None,
        in_compose: false,
        callback: Callback::INIT,
    };
    match m.with_init(|| e.go(a, &None, None, &Act::new("Init"))) {
        Ok(_) => Ok(()),
        Err(fault) => Err(NextFault {
            fault,
            action: e.failed_in.take(),
            split: e.failed_split.take(),
            partial: e.partial.take().map(Box::new),
            extra_generated: 0,
            in_compose: false,
        }),
    }
}

/// Whether Init may reject a candidate whose variables all have a value, or cannot be told not
/// to without walking it: it takes a conjunct after the last variable got its value
pub(crate) fn init_may_reject(prog: &crate::load::Program, init: &Expr) -> bool {
    let mut bound = BTreeSet::new();
    binds(prog, init, &mut bound, 64).is_none()
}

/// Adds the variables `e` gives a value to `bound`, or None where it may be taken with all of
/// them bound already or is of a form that is not followed
fn binds(
    prog: &crate::load::Program,
    e: &Expr,
    bound: &mut BTreeSet<u32>,
    depth: u32,
) -> Option<()> {
    let depth = depth.checked_sub(1)?;
    if bound.len() >= prog.hir.vars.len() {
        return None;
    }
    match &e.kind {
        ExprKind::And(xs) => xs.iter().try_for_each(|x| binds(prog, x, bound, depth)),
        ExprKind::Or(xs) => {
            let (first, rest) = xs.split_first()?;
            let before = bound.clone();
            binds(prog, first, bound, depth)?;
            rest.iter().try_for_each(|x| {
                let mut other = before.clone();
                binds(prog, x, &mut other, depth)?;
                (other == *bound).then_some(())
            })
        }
        ExprKind::Quant(false, _, body) | ExprKind::Label(body) => binds(prog, body, bound, depth),
        ExprKind::Call(id, _) => binds(prog, &prog.hir.ops[*id].body, bound, depth),
        ExprKind::Eq(lhs, _) | ExprKind::In(lhs, _) => match &lhs.kind {
            ExprKind::Var(v) => {
                bound.insert(v.slot());
                Some(())
            }
            _ => None,
        },
        ExprKind::Neq(..) | ExprKind::NotIn(..) | ExprKind::Not(..) => Some(()),
        _ => None,
    }
}

/// The witnesses of ENABLED `a` in state `s`, in TLC's order: each way the action completes,
/// given to `found` as far as it assigned the successor, until `found` returns false. In Init
/// `s` is the initial state as far as Init has assigned it, which TLC's `enabled` reads as
/// its `s0`: reading a variable Init has not assigned yet is TLC's undefined-identifier error
pub(crate) fn witnesses<'p>(
    m: &Machine<'p>,
    a: &'p Expr,
    env: &Env<'p>,
    s: St<'_>,
    found: &mut dyn FnMut(St<'_>) -> R<bool>,
) -> R<()> {
    // the variables an instance's ENABLED primes apart follow the state's own
    let mut next = vec![None; m.prog.hir.vars.len() + m.prog.hir.fresh.len()];
    let mut e = Enum {
        m,
        s,
        next: &mut next,
        sink: &mut Sink::Witness(found),
        walk: Walk::Next(AfterAssigned::Walk),
        failed_in: None,
        failed_split: None,
        partial: None,
        early: None,
        fork: None,
        skipping: false,
        composed: None,
        in_compose: false,
        callback: m.callback(),
    };
    m.with_witness(|| e.go(a, env, None, &Act::new("Next")))?;
    Ok(())
}

/// Whether `ENABLED <<a >>_sub` has a witness from `s`, pushing the subscript change onto `a`'s
/// continuation as TLC's `Tool.enabled` does for `OPCODE_aa`, so `A \cdot B` compares `sub`
/// against `A`'s intermediate state rather than `s`
pub(crate) fn witnesses_changed<'p>(
    m: &Machine<'p>,
    a: &'p Expr,
    sub: &'p Expr,
    env: &Env<'p>,
    s: St<'_>,
) -> R<bool> {
    let mut found = false;
    let mut next = vec![None; m.prog.hir.vars.len() + m.prog.hir.fresh.len()];
    let mut on_found = |_: St<'_>| -> R<bool> {
        found = true;
        Ok(false)
    };
    let mut sink = Sink::Witness(&mut on_found);
    let mut e = Enum {
        m,
        s,
        next: &mut next,
        sink: &mut sink,
        walk: Walk::Next(AfterAssigned::Walk),
        failed_in: None,
        failed_split: None,
        partial: None,
        early: None,
        fork: None,
        skipping: false,
        composed: None,
        in_compose: false,
        callback: m.callback(),
    };
    let cont = Cont::Changed {
        sub,
        env: env.clone(),
        next: None,
    };
    m.with_witness(|| e.go(a, env, Some(&cont), &Act::new("Next")))?;
    Ok(found)
}

impl<'m, 'p, 's, 'k> Enum<'m, 'p, 's, 'k> {
    /// How a LET this walk crosses enters its frame: as TLC's `enabled` takes it while
    /// searching an ENABLED's witness, as an expression once Init has given every variable its
    /// value, after which TLC only evaluates what is left, and as its walk of Init or an
    /// action otherwise
    fn let_from(&self) -> LetFrom {
        if self.sink.witness() {
            LetFrom::Enabled
        } else if self.walk.entry(self.next, Option::is_some) == Entry::BoundInit {
            LetFrom::Expression
        } else {
            LetFrom::Action
        }
    }

    fn cur_opt(&self, i: usize) -> Option<&Value> {
        match self.s {
            St::Full(s) => s.get(i),
            St::Partial(s) => s.get(i).and_then(Option::as_ref),
            St::None => None,
        }
    }

    fn cx(&self) -> Ctx<'_> {
        Ctx::action(
            self.walk,
            self.sink.witness(),
            self.s,
            St::Partial(self.next),
        )
    }

    /// Assigns variable `i` each member of `set` in turn, in TLC's `elements()` order, until
    /// the rest of the action asks to stop
    fn assign_each(
        &mut self,
        i: u32,
        walk: AssignmentWalk<'p>,
        drawn: &Drawn,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let ms = match walk {
            AssignmentWalk::Members(ms) => ms,
            AssignmentWalk::OnDemand(elements) => {
                return self.assign_on_demand(i, elements, drawn, k, act);
            }
        };
        // only Init's first choice is split, which every thread reaches the same way
        match self.fork.take() {
            None => self.assign_from(i, (&ms, drawn), 0, k, act),
            Some(Fork::Fan(fan)) => self.fan_out(fan, i, &ms, k, act),
            Some(Fork::Take(_)) => Err(Fault::Internal(
                "a worker evaluated the set of Init's first choice".into(),
            )),
        }
    }

    /// Assigns variable `i` each member `elements` gives, asking for one only once the rest of
    /// the action has run on the member before, until it asks to stop
    fn assign_on_demand(
        &mut self,
        i: u32,
        mut elements: Elements<'p>,
        drawn: &Drawn,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        if let Some(Fork::Take(_)) = self.fork.take() {
            return Err(Fault::Internal(
                "a worker evaluated the set of Init's first choice".into(),
            ));
        }
        while let Some(x) = self.m.next_element(&mut elements)? {
            let held = self.m.held_member(drawn, &x);
            if !self.assign(i, x, held, k, act)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Assigns variable `i` each member of Init's first choice a worker is handed, when this
    /// walk is a worker's and has reached that choice, and says whether it was
    fn take_members(&mut self, i: u32, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        let feed = match self.fork.take() {
            Some(Fork::Take(feed)) => feed,
            other => {
                self.fork = other;
                return Ok(false);
            }
        };
        self.skipping = false;
        while let Some(x) = feed.next()? {
            if !self.assign(i, x, Held::from(ValueSource::Unknown), k, act)? {
                break;
            }
        }
        // the coordinator emits what follows the choice
        self.skipping = true;
        Ok(true)
    }

    /// Assigns variable `i` members `from..` of `ms` in turn, until the rest of the action
    /// asks to stop
    fn assign_from(
        &mut self,
        i: u32,
        (ms, drawn): (&Members, &Drawn),
        from: u128,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        // each member is made as it is assigned, so a limit stops the walk
        for j in from..ms.len() {
            let x = self.m.next_member(ms, j)?;
            let held = self.m.held_member(drawn, &x);
            if !self.assign(i, x, held, k, act)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Init's first choice, of variable `i` among `ms`, with its members handed to `fan`
    /// once it asks for them: each member's states are emitted in member order, so in the
    /// order the walk here would emit them, and a member the workers could not finish
    /// exactly, with every one after it, is walked here
    fn fan_out(
        &mut self,
        fan: &mut dyn Fanout,
        i: u32,
        ms: &Members,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let n = ms.len();
        let mut j = 0;
        while j < n && !fan.wants(n, j) {
            let x = self.m.next_member(ms, j)?;
            if !self.assign(i, x, Held::from(ValueSource::Unknown), k, act)? {
                return Ok(false);
            }
            j += 1;
        }
        while j < n {
            // a member that cannot be listed ends the window, and is met again below, where
            // its error is the walk's own
            let members: Vec<Value> = (j..n)
                .take(fan.chunk())
                .map_while(|at| ms.get(at, self.m.budget()).ok())
                .collect();
            if members.is_empty() {
                return self.assign_from(i, (ms, &Drawn::UNKNOWN), j, k, act);
            }
            let window = fan.window(members)?;
            // a window that finished no member and hands none back would never end
            if window.then == WindowEnd::HandBack || window.done.is_empty() {
                for states in window.done {
                    if !self.emit_fanned(fan, states, act)? {
                        return Ok(false);
                    }
                    j += 1;
                }
                return self.assign_from(i, (ms, &Drawn::UNKNOWN), j, k, act);
            }
            for states in window.done {
                if !self.emit_fanned(fan, states, act)? {
                    return Ok(false);
                }
                j += 1;
            }
        }
        Ok(true)
    }

    /// Emits a member's states the workers found, in Init's order, and whether the search
    /// should go on
    fn emit_fanned(
        &mut self,
        fan: &mut dyn Fanout,
        states: Vec<FannedState>,
        act: &Act,
    ) -> R<bool> {
        for st in states {
            let Sink::Succ(emit) = &mut self.sink else {
                unreachable!("Init's states go to a successor sink")
            };
            let vals: Vec<Option<Value>> = st.vars.into_iter().map(Some).collect();
            let t = Succ::complete(&vals).expect("a worker's state assigns every variable");
            fan.hint(st.invariants_hold);
            // the search's Init sink reads neither the action nor the CONSTRAINT's
            // early answers, which Init's walk never asks
            if !self
                .m
                .in_callback(self.callback, || emit(t, act, &Known::NONE))?
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The slot of the variable `lhs` names that this walk has yet to assign
    fn target(&self, lhs: &'p Expr, env: &Env<'p>) -> R<Option<u32>> {
        let slot = self.variable(lhs, env)?;
        Ok(slot.filter(|&i| self.next[i as usize].is_none()))
    }

    /// The slot of the variable `lhs` names, which an assignment sets and a later conjunct tests
    fn variable(&self, lhs: &'p Expr, env: &Env<'p>) -> R<Option<u32>> {
        let init = self.walk == Walk::Init;
        let mut host = AliasHost(self);
        match alias::target(&mut host, lhs, init, env.clone())? {
            Target::Variable(v) => Ok(Some(v.slot())),
            Target::Apart(f, _) => Ok(Some(f.slot)),
            Target::Argument | Target::NotAVariable => Ok(None),
            Target::Unresolved(Why::Depth) => Err(Fault::unsupported(
                "evaluation exceeded the recursion depth limit",
            )),
            Target::Unresolved(Why::NestedPrime) => {
                Err(Fault::unsupported("a primed expression inside a prime"))
            }
        }
    }

    /// Whether `v` is a variable this walk primes apart: it searches an ENABLED's witness,
    /// which holds a slot for it
    fn apart(&self, v: &FreshVar) -> bool {
        self.walk != Walk::Init && (v.slot as usize) < self.next.len()
    }

    fn init_source(&self, e: &Expr) -> Option<&crate::load::InitSource> {
        use crate::load::InitSource;
        fn find<'a>(root: &Expr, source: &'a InitSource, e: &Expr) -> Option<&'a InitSource> {
            if std::ptr::eq(root, e) {
                return Some(source);
            }
            let within = |x: &Expr, at: usize| find(x, source.parts.get(at)?.as_ref()?, e);
            match &root.kind {
                ExprKind::And(xs) | ExprKind::Or(xs) => {
                    xs.iter().enumerate().find_map(|(at, x)| within(x, at))
                }
                ExprKind::Quant(_, _, body) => within(body, 0),
                ExprKind::If(_, a, b) => within(a, 0).or_else(|| within(b, 1)),
                _ => None,
            }
        }
        let prog = self.m.prog;
        let root = prog.plan.init.as_ref()?;
        let parts = match &root.kind {
            ExprKind::And(xs) if prog.init_sources.len() > 1 => xs.as_slice(),
            _ => std::slice::from_ref(root),
        };
        parts
            .iter()
            .zip(&prog.init_sources)
            .find_map(|(part, source)| {
                let body = match &part.kind {
                    ExprKind::Call(id, _) => &prog.hir.ops[*id].body,
                    _ => part,
                };
                find(body, source, e)
            })
    }

    fn guard(
        &mut self,
        e: &'p Expr,
        env: &Env<'p>,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let value = self.m.eval(e, env, &self.cx())?;
        self.guard_value(e, value, k, act)
    }

    fn guard_value(
        &mut self,
        e: &'p Expr,
        value: Value,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        if self.walk == Walk::Init
            && !matches!(value, Value::Bool(_))
            && let Some(source) = self.init_source(e)
        {
            let assigned = self.walk.entry(self.next, Option::is_some) == Entry::BoundInit;
            // TLC takes a conjunct it reaches once every variable has its value only as a value
            let form = match source.node {
                _ if assigned => NonBooleanInit::Found,
                InitNode::LookedUp => NonBooleanInit::Found,
                InitNode::Applied => NonBooleanInit::Applied,
                InitNode::Literal | InitNode::BuiltIn => NonBooleanInit::Uncoded,
            };
            let expected = "In computing initial states, TLC expected a boolean expression,";
            let what = match (form, source.node) {
                (NonBooleanInit::Applied, _) => format!("{expected}\nbut didn't find one."),
                (NonBooleanInit::Uncoded, InitNode::Literal) => {
                    "The init state relation is not a boolean expression.".to_owned()
                }
                (NonBooleanInit::Uncoded | NonBooleanInit::Found, _) => {
                    format!("{expected}\nbut instead found {value}.")
                }
            };
            let message = format!("{what}\n{}", source.text);
            self.m
                .output
                .init_diagnostic
                .replace(Some(crate::check::InitDiagnostic::Predicate {
                    message: message.clone(),
                    stack: Vec::new(),
                    form,
                    prints: Vec::new(),
                }));
            return Err(Fault::eval(message));
        }
        if value.as_bool()? {
            return self.proceed(k, act);
        }
        if self.walk == Walk::Init
            && self.walk.entry(self.next, Option::is_some) == Entry::BoundInit
        {
            self.m.output.regenerated.reject();
        }
        Ok(true)
    }

    /// Decides the instance `x` of a `\A` where that takes a guard alone, so a quantifier over
    /// many instances walks them in constant stack
    fn instance(&mut self, mut x: &'p Expr, env: &Env<'p>, act: &Act) -> R<Instance<'p>> {
        // a call stack names every instance before the one that failed, and Init has its own
        // words for a guard that is no Boolean
        if self.walk == Walk::Init
            || matches!(self.sink, Sink::Recovery(..))
            || self.m.traces_calls()
        {
            return Ok(Instance::Walks(x));
        }
        let guard = |this: &Self, x: &'p Expr| this.m.eval(x, env, &this.cx())?.as_bool();
        let r = loop {
            break match &x.kind {
                ExprKind::If(c, a, b) => match self.m.bool(c, env, &self.cx()) {
                    Ok(c) => {
                        x = if c { a } else { b };
                        continue;
                    }
                    Err(f) => Err(f),
                },
                ExprKind::Eq(lhs, _) => match self.target(lhs, env) {
                    Ok(Some(_)) => return Ok(Instance::Walks(x)),
                    Ok(None) => guard(self, x),
                    Err(f) => Err(f),
                },
                ExprKind::Neq(..) => guard(self, x),
                _ => return Ok(Instance::Walks(x)),
            };
        };
        if r.is_err() && self.failed_in.is_none() {
            self.failed_in = Some(act.name.clone());
            self.failed_split = Some(act.split);
        }
        Ok(if r? { Instance::Holds } else { Instance::Fails })
    }

    fn proceed(&mut self, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        match k {
            None => self.emit(act),
            Some(Cont::Exprs { xs, env, next }) => match xs.split_first() {
                None => self.proceed(*next, act),
                Some((x, rest)) => {
                    let node = Cont::Exprs {
                        xs: rest,
                        env: env.clone(),
                        next: *next,
                    };
                    self.go(x, env, Some(&node), act)
                }
            },
            Some(Cont::Pairs { items, next }) => {
                for (i, (x, env)) in items.iter().enumerate() {
                    let x = match self.instance(x, env, act)? {
                        Instance::Holds => continue,
                        Instance::Fails => return Ok(true),
                        Instance::Walks(x) => x,
                    };
                    let node = Cont::Pairs {
                        items: &items[i + 1..],
                        next: *next,
                    };
                    return self.go(x, env, Some(&node), act);
                }
                self.proceed(*next, act)
            }
            Some(Cont::Changed { sub, env, next }) => {
                // Tool.enabled reads each state separately before comparing the two values
                let cx0 = Ctx {
                    cur: self.s,
                    control: Control::action(self.sink.witness()),
                    ..Ctx::CONSTANT
                };
                let cx1 = Ctx {
                    cur: St::Partial(self.next),
                    control: cx0.control.comparison(),
                    ..cx0
                };
                let v0 = self.m.eval(sub, env, &cx0)?;
                let v1 = self.m.with_levels(self.m.next_state_level(), None, || {
                    self.m.eval(sub, env, &cx1)
                })?;
                if value::eq(&v0, &v1, self.m.budget())? {
                    Ok(true)
                } else {
                    self.proceed(*next, act)
                }
            }
        }
    }

    fn emit(&mut self, act: &Act) -> R<bool> {
        let emit = match &mut self.sink {
            Sink::Witness(found) => return found(St::Partial(self.next)),
            Sink::Collect(out) => {
                self.m.budget().push(out, self.next.clone())?;
                self.m.collected_intermediate();
                return Ok(true);
            }
            // Tool.getState collects the action even when the worker rejected a partial state
            Sink::Recovery(_, emit) | Sink::Batch(emit) => {
                return self.m.in_callback(self.callback, || emit(self.next, act));
            }
            Sink::Succ(emit) => emit,
        };
        let Some(t) = Succ::complete(self.next) else {
            self.partial = Some(Partial {
                vars: self.next.clone(),
                label: act.label(),
            });
            if self.walk == Walk::Init {
                return Err(Fault::eval("current state is not a legal state"));
            }
            return Err(Fault::eval(self.m.incomplete_successor(self.next, act)));
        };
        // a worker's walk before its choice: the coordinator emitted these
        if self.skipping {
            return Ok(true);
        }
        let known = self.early.as_ref().unwrap_or(&Known::NONE);
        // Run the successor callback at the outer `s0` level (for `ACTION_CONSTRAINT` etc.) and
        // restore the inner composition's `(level, next_level)` before resuming enumeration
        self.m.in_callback(self.callback, || emit(t, act, known))
    }

    /// Assigns `x'` to `v` for the rest of the conjuncts, a value of which `held` tells
    fn assign(
        &mut self,
        i: u32,
        v: Value,
        held: Held,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let held = self.m.hold_source(i as usize, held);
        self.next[i as usize] = Some(v);
        let asked = self.ask();
        let r = self.proceed(k, act);
        self.next[i as usize] = None;
        self.m.hold_source(i as usize, held);
        self.unask(asked);
        r
    }

    /// Asks what of the CONSTRAINT the variables now assigned decide, giving how many
    /// conjuncts held before, for [`Self::unask`]; once every variable is assigned the
    /// successor is emitted next, or not at all, so the rest is asked there
    fn ask(&mut self) -> Option<usize> {
        let known = self.early.as_mut()?;
        if known.decided.is_some() || self.next.iter().all(Option::is_some) {
            return None;
        }
        let held = known.held;
        early::ask(self.m, self.next, known);
        Some(held)
    }

    /// Forgets what [`Self::ask`] asked, as the variable it followed is unassigned
    fn unask(&mut self, asked: Option<usize>) {
        if let (Some(held), Some(known)) = (asked, self.early.as_mut()) {
            known.held = held;
            known.decided = None;
        }
    }

    fn go(&mut self, e: &'p Expr, env: &Env<'p>, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        if let Sink::Recovery(matched, _) = &self.sink
            && matched.get().is_some_and(|split| split != act.split)
        {
            return Ok(false);
        }
        // TLC enters no new action frame once Init has assigned all variables
        let r = if self.walk.entry(self.next, Option::is_some) == Entry::BoundInit {
            self.step(e, env, k, act)
        } else {
            self.m.frame(e, || self.step(e, env, k, act))
        };
        if r.is_err() && self.failed_in.is_none() {
            self.failed_in = Some(act.name.clone());
            self.failed_split = Some(act.split);
        }
        r
    }

    fn step(&mut self, e: &'p Expr, env: &Env<'p>, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        let _g = self.m.enter()?;
        let entry = self.walk.entry(self.next, Option::is_some);
        if entry.evaluates_value() {
            return self.guard(e, env, k, act);
        }
        if let Some(entry) = self.m.recursive_entry(e, env, &self.cx())? {
            return self.go(entry.body, &entry.env, k, act);
        }
        match &e.kind {
            ExprKind::And(xs) => match xs.split_first() {
                None => self.proceed(k, act),
                Some((x, rest)) => {
                    let node = Cont::Exprs {
                        xs: rest,
                        env: env.clone(),
                        next: k,
                    };
                    self.go(x, env, Some(&node), act)
                }
            },
            ExprKind::Or(xs) => {
                for x in xs {
                    if !self.go(x, env, k, act)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            // TLC replaces a constant definition with the value it computed at startup, so
            // in an action it is that value, and what it prints is printed once
            ExprKind::Call(id, args) if args.is_empty() && self.m.kept(*id)? => {
                self.guard(e, env, k, act)
            }
            ExprKind::Call(id, args) => self.call(*id, args, env, k, act),
            ExprKind::Local(s) => {
                let (b, frame) = lookup(env, *s);
                if let Some(value) = self.m.cached_guard(b, frame, &self.cx())? {
                    return self.guard_value(e, value, k, act);
                }
                match b {
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => {
                        let tenv = tenv.clone();
                        self.go(x, &tenv, k, act)
                    }
                    Binding::Let(d, from, _) if d.params.is_empty() => {
                        let fenv = self.m.let_env(d, *from, frame);
                        self.go(&d.body, &fenv, k, act)
                    }
                    Binding::Op(Closure::Global(id))
                        if self.m.prog.hir.ops[*id].params.is_empty() =>
                    {
                        self.call(*id, &[], env, k, act)
                    }
                    _ => self.guard(e, env, k, act),
                }
            }
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(Closure::Global(id)) => {
                        let id = *id;
                        self.call(id, args, env, k, act)
                    }
                    Binding::Op(Closure::Lambda(l, lenv)) => {
                        let lenv = lenv.clone();
                        let slots = self.lazy_args(args, None, env)?;
                        let fenv = push(&lenv, slots);
                        self.go(&l.body, &fenv, k, act)
                    }
                    Binding::Op(Closure::Let(d, f)) => {
                        let (d, f) = (*d, f.clone());
                        self.call_let(d, f, args, env, k, act)
                    }
                    Binding::Let(d, ..) if !d.params.is_empty() => {
                        let (d, f) = (*d, frame.clone());
                        self.call_let(d, f, args, env, k, act)
                    }
                    _ => self.guard(e, env, k, act),
                }
            }
            ExprKind::Label(x) => self.go(x, env, k, act),
            ExprKind::Let(g, body) => {
                let env = let_frame(g, env, self.let_from());
                self.go(body, &env, k, act)
            }
            ExprKind::Quant(false, binds, body) => {
                let sets = {
                    let cx = self.cx();
                    self.m.bind_sets(binds, env, &cx)?
                };
                let m = self.m;
                let mut cont = true;
                m.each_binding(binds, &sets, env, &mut |env| {
                    cont = self.go(body, env, k, act)?;
                    Ok(cont)
                })?;
                Ok(cont)
            }
            ExprKind::Quant(true, binds, body) => {
                let sets = {
                    let cx = self.cx();
                    self.m.bind_sets(binds, env, &cx)?
                };
                let mut items: Vec<(&'p Expr, Env<'p>)> = Vec::new();
                let budget = self.m.budget();
                self.m.each_binding(binds, &sets, env, &mut |env| {
                    budget.push(&mut items, (&**body, env.clone()))?;
                    Ok(true)
                })?;
                // TLC takes the first instance, then conses the others onto its list of
                // actions, so it walks them last first
                if items.len() > 2 {
                    items[1..].reverse();
                }
                let node = Cont::Pairs {
                    items: &items,
                    next: k,
                };
                self.proceed(Some(&node), act)
            }
            ExprKind::If(c, a, b) => {
                let c = {
                    let cx = self.cx();
                    self.m.bool(c, env, &cx)?
                };
                self.go(if c { a } else { b }, env, k, act)
            }
            ExprKind::Case(arms, other) => {
                for (p, x) in arms {
                    let c = {
                        let cx = self.cx();
                        self.m.bool(p, env, &cx)?
                    };
                    if c {
                        return self.go(x, env, k, act);
                    }
                }
                match other {
                    Some(o) => self.go(o, env, k, act),
                    None => Err(self.m.evaluator_fault(
                        "Attempted to evaluate a CASE with no conditions true".into(),
                    )),
                }
            }
            ExprKind::Implies(a, b) => {
                let c = {
                    let cx = self.cx();
                    self.m.bool(a, env, &cx)?
                };
                if c {
                    self.go(b, env, k, act)
                } else {
                    self.proceed(k, act)
                }
            }
            ExprKind::Eq(lhs, rhs) => {
                if let Some(i) = self.target(lhs, env)? {
                    let (v, held) = {
                        let cx = self.cx();
                        let v = self.m.eval(rhs, env, &cx)?;
                        let source = self.m.built_by(rhs, env, &cx);
                        let made = self.m.made(rhs, env, &cx);
                        (v, Held { source, made })
                    };
                    return self.assign(i, v, held, k, act);
                }
                self.guard(e, env, k, act)
            }
            ExprKind::In(lhs, set) => {
                if let Some(i) = self.target(lhs, env)? {
                    if self.take_members(i, k, act)? {
                        return Ok(false);
                    }
                    let (s, source, drawn) = {
                        let cx = self.cx();
                        let s = self.m.eval(set, env, &cx)?;
                        let source = self.m.receiver(set, &s, env, &cx);
                        (s, source, self.m.drawn_from(set, env, &cx))
                    };
                    let members = self.m.assignment_walk(set, &s, source)?;
                    return self.assign_each(i, members, &drawn, k, act);
                }
                self.guard(e, env, k, act)
            }
            // TLC assigns an unassigned `x \subseteq S` (`x' \subseteq S` in Next or ENABLED)
            // each member of `SUBSET S` as it does `x \in SUBSET S`, and tests an assigned
            // one for membership there, through a `SubsetValue` it builds at `S` either way
            ExprKind::Builtin(BuiltinId::Subseteq, xs) => {
                let [lhs, set] = &xs[..] else {
                    unreachable!("\\subseteq has two operands")
                };
                let Some(i) = self.variable(lhs, env)? else {
                    return self.guard(e, env, k, act);
                };
                if self.next[i as usize].is_none() && self.take_members(i, k, act)? {
                    return Ok(false);
                }
                let subsets = crate::builtins::subset_of(self.m.eval(set, env, &self.cx())?)?;
                let source = self.m.built_at(set);
                match self.next[i as usize].clone() {
                    None => {
                        let members = self.m.assignment_walk(e, &subsets, source)?;
                        // `SubsetValue` makes each subset as it lists it
                        let drawn = self.m.drawn_subsets(set, env, &self.cx());
                        self.assign_each(i, members, &drawn, k, act)
                    }
                    Some(x) => {
                        let inside = self.m.member_in(&x, &subsets, source)?;
                        self.guard_value(e, Value::Bool(inside), k, act)
                    }
                }
            }
            // getInitStatesAppl evaluates these as Boolean expressions, not
            // as actions that can assign variables or generate alternatives
            ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
                if self.walk == Walk::Init =>
            {
                self.guard(e, env, k, act)
            }
            ExprKind::Unchanged(x) => {
                let parts = self.unchanged_parts(x, env)?;
                self.unchanged(&parts, k, act)
            }
            // TLC's split into actions stops at `[A]_v`, so both of its alternatives keep the
            // name of the action holding it
            ExprKind::SquareAct(a, v) => {
                if !self.go(a, env, k, act)? {
                    return Ok(false);
                }
                let parts = self.unchanged_parts(v, env)?;
                self.unchanged(&parts, k, act)
            }
            ExprKind::AngleAct(a, v) => {
                let node = Cont::Changed {
                    sub: v,
                    env: env.clone(),
                    next: k,
                };
                self.go(a, env, Some(&node), act)
            }
            ExprKind::Compose(a, b) => self.compose(a, b, env, k, act),
            ExprKind::App(f, args) => {
                match self.m.action_application(
                    f,
                    entry.function_target(),
                    args,
                    env,
                    &self.cx(),
                )? {
                    ActionApplication::Value(v) => self.guard_value(e, v, k, act),
                    ActionApplication::Walk(body, inner) => self.go(body, &inner, k, act),
                }
            }
            ExprKind::Lit(_) | ExprKind::Const(_)
                if let Some(Value::Bool(b)) = self.m.prog.literal_value(e) =>
            {
                if b {
                    self.proceed(k, act)
                } else {
                    Ok(true)
                }
            }
            ExprKind::Temporal(t, _) => Err(Fault::eval(crate::eval::temporal_formula_error(*t))),
            _ => self.guard(e, env, k, act),
        }
    }

    /// The bindings of an action operator's arguments: values lazily, as TLC substitutes
    /// them, so an argument may read primed variables later conjuncts assign
    fn lazy_args(
        &self,
        args: &'p [Expr],
        arities: Option<&[u32]>,
        env: &Env<'p>,
    ) -> R<Vec<Binding<'p>>> {
        let cx = self.cx();
        args.iter()
            .enumerate()
            .map(|(i, a)| {
                let k = arities.and_then(|ar| ar.get(i).copied()).unwrap_or(0);
                // getOpContext enables caching even for state-level arguments
                // the memo checks the partial state at each use
                self.m.arg_binding(a, k, env, &cx, Defer::FirstUse)
            })
            .collect()
    }

    fn call_let(
        &mut self,
        d: &'p warpspec_sema::hir::LetDef,
        frame: Rc<crate::eval::Frame<'p>>,
        args: &'p [Expr],
        env: &Env<'p>,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let slots = self.lazy_args(args, Some(&d.params), env)?;
        let fenv = push(&Some(frame), slots);
        self.go(&d.body, &fenv, k, act)
    }

    fn call(
        &mut self,
        id: OpId,
        args: &'p [Expr],
        env: &Env<'p>,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let op = &self.m.prog.hir.ops[id];
        if let Some(owner) = self.m.prog.hir.ops.saved_domain_owner(id) {
            let entry = self.m.saved_entry(op, owner, args, env, &self.cx())?;
            return self.go(entry.body, &entry.env, k, act);
        }
        if op.params.is_empty() {
            return self.go(&op.body, &self.m.definition_env(id, env), k, act);
        }
        if args.len() != op.params.len() {
            return Err(Fault::unsupported(format!(
                "{} applied to {} arguments",
                op.name,
                args.len()
            )));
        }
        let slots = self.lazy_args(args, Some(&op.params), env)?;
        let fenv = push(&None, slots);
        self.go(&op.body, &fenv, k, act)
    }

    /// The parts of `UNCHANGED x` in TLC's order (`Order::Next` for actions, `Order::Enabled`
    /// for `ENABLED` witnesses)
    fn unchanged_parts(&self, x: &'p Expr, env: &Env<'p>) -> R<Vec<Part<'p, Env<'p>>>> {
        let order = if self.sink.witness() {
            Order::Enabled
        } else {
            Order::Next
        };
        let mut parts = Vec::new();
        let mut host = AliasHost(self);
        alias::unchanged_parts(&mut host, x, env.clone(), order, &mut parts).map_err(
            |e| match e {
                UnchangedError::Depth => {
                    Fault::unsupported("evaluation exceeded the recursion depth limit")
                }
                UnchangedError::Host(f) => f,
            },
        )?;
        Ok(parts)
    }

    /// Takes each part of an `UNCHANGED` in order, as TLC does: an unassigned variable is
    /// assigned its value, an assigned one compared, and an expression compared with its
    /// primed value, which reads only the variables assigned before it
    fn unchanged(
        &mut self,
        parts: &[Part<'p, Env<'p>>],
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let Some((part, more)) = parts.split_first() else {
            return self.proceed(k, act);
        };
        match part {
            Part::Whole(x, env) => {
                let cx = self.cx();
                let pcx = Ctx {
                    control: cx.control.comparison(),
                    ..cx.primed()
                };
                if self.m.unchanged_between(x, env, &cx, &pcx)? {
                    self.unchanged(more, k, act)
                } else {
                    Ok(true)
                }
            }
            // its value in the current state is its substitution's
            Part::Apart(FreshRef { slot, sub }, env) => {
                let now = {
                    let cx = self.cx();
                    self.m.eval(sub, env, &cx)?
                };
                let i = *slot as usize;
                match &self.next[i] {
                    None => {
                        self.next[i] = Some(now);
                        let r = self.unchanged(more, k, act);
                        self.next[i] = None;
                        r
                    }
                    Some(v) => {
                        if value::eq(v, &now, self.m.budget())? {
                            self.unchanged(more, k, act)
                        } else {
                            Ok(true)
                        }
                    }
                }
            }
            // Tool.getNextStates looks the variable up, so one the first action of a composition
            // left unassigned stays so. Tool.enabled evaluates it instead
            &Part::Variable(i)
                if !self.sink.witness()
                    && self.next[i.index()].is_none()
                    && matches!(self.s, St::Partial(s) if s[i.index()].is_none()) =>
            {
                self.unchanged(more, k, act)
            }
            &Part::Variable(i) => {
                // TLC evaluates the variable before it looks at the successor, so one Init
                // has not assigned is an error whether or not the action primed it
                let now = self
                    .m
                    .var(self.s, i, Control::action(self.sink.witness()))?;
                match &self.next[i.index()] {
                    None => {
                        // the state the step leaves holds the value, with no source
                        let held = Held::from(ValueSource::Unsourced);
                        let held = self.m.hold_source(i.index(), held);
                        self.next[i.index()] = Some(now);
                        let asked = self.ask();
                        let r = self.unchanged(more, k, act);
                        self.next[i.index()] = None;
                        self.m.hold_source(i.index(), held);
                        self.unask(asked);
                        r
                    }
                    Some(v) => {
                        if value::eq(v, &now, self.m.budget())? {
                            self.unchanged(more, k, act)
                        } else {
                            Ok(true)
                        }
                    }
                }
            }
        }
    }

    /// Action composition `a \cdot b`, matching TLC's `Tool.java` (`OPCODE_cdot` in
    /// `getNextStates` and `enabled`): enumerates intermediate states `t` from `a` starting
    /// from `s0.copyWith(s1)`, then enumerates `b` from each `t` into a copy of `s1`
    fn compose(
        &mut self,
        a: &'p Expr,
        b: &'p Expr,
        env: &Env<'p>,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        if let Some(why) = self.m.prog.jvm.cdot_disabled() {
            return Err(self.m.evaluator_fault(format!(
                "The current version of TLC does not support action composition ({why}). \
                 An incomplete implementation can be enabled via the tlc2.tool.impl.Tool.cdot=true java property."
            )));
        }
        // TLC's `s0.copyWith(s1)`: every variable already assigned in `s1` (`self.next`) gets
        // its value from `s0` (`self.s`), and every other variable stays unassigned
        let mut t_buf: Vec<Option<Value>> = (0..self.next.len())
            .map(|i| self.next[i].as_ref().and_then(|_| self.cur_opt(i).cloned()))
            .collect();
        let mut iss: Vec<Vec<Option<Value>>> = Vec::new();
        let witness = self.sink.witness();
        {
            let mut collect_sink = Sink::Collect(&mut iss);
            let mut left = Enum {
                m: self.m,
                s: self.s,
                next: &mut t_buf,
                sink: &mut collect_sink,
                walk: Walk::Next(self.m.prog.after_assigned),
                failed_in: None,
                failed_split: None,
                partial: None,
                early: None,
                fork: None,
                skipping: false,
                composed: None,
                in_compose: false,
                callback: self.m.callback(),
            };
            // Tool.java: in `getNextStates`, `args[0]` runs with `acts` (`k`); in `enabled`,
            // `args[0]` runs with `ActionItemList.Empty` (`None`). `s0.copyWith(s1)` keeps `s0`'s
            // level for the intermediate state
            let left_k = if witness { None } else { k };
            if let Err(err) = self.m.with_intermediate(|| left.go(a, env, left_k, act)) {
                if self.failed_in.is_none() {
                    self.failed_in = left.failed_in;
                    self.failed_split = left.failed_split;
                }
                if self.partial.is_none() {
                    self.partial = left.partial;
                }
                self.in_compose = true;
                return Err(err);
            }
        }
        // Tool.java `nss.incrementStatesGenerated(sz)`: Worker counts intermediate states as
        // generated, while `StateVec` (left operand of `\cdot` or `ENABLED`) and the anonymous
        // `INextStateFunctor` wrapper (right operand of `\cdot`) inherit the no-op default
        if let Some(composed) = self.composed
            && matches!(self.sink, Sink::Succ(_))
        {
            composed.set(composed.get() + iss.len() as u64);
        }
        for t in &iss {
            let mut u_buf = self.next.clone();
            let early = self.early.clone();
            let mut right = Enum {
                m: self.m,
                s: St::Partial(t),
                next: &mut u_buf,
                sink: &mut *self.sink,
                walk: self.walk,
                failed_in: None,
                failed_split: None,
                partial: None,
                early,
                fork: None,
                skipping: self.skipping,
                composed: None,
                in_compose: false,
                callback: self.callback,
            };
            let res = self.m.with_intermediate_source(|| right.go(b, env, k, act));
            match res {
                Ok(true) => {}
                Ok(false) => return Ok(false),
                Err(err) => {
                    if self.failed_in.is_none() {
                        self.failed_in = right.failed_in;
                        self.failed_split = right.failed_split;
                    }
                    if self.partial.is_none() {
                        self.partial = right.partial;
                    }
                    self.in_compose = true;
                    return Err(err);
                }
            }
        }
        Ok(true)
    }
}
