//! Successor enumeration, as TLC's `getNextStates`: an action's conjuncts are taken left to
//! right, `x' = e` assigns `x'` when it is not yet assigned (and compares it otherwise),
//! `x' \in S` assigns each member of `S` in turn, disjunctions and `\E` branch, `\A` is the
//! conjunction over its domain, IF and CASE pick their arm, and any other conjunct is a
//! guard. Every way to reach the end of the conjuncts with every primed variable assigned
//! is one generated successor, duplicates included, as TLC counts them
//!
//! The startup split supplies the action and its context for the entire successor walk

pub(crate) mod split;

use std::rc::Rc;

use crate::constraints::Asked;
use crate::diagnostic::ValueSource;
use crate::early::{self, Known};
use crate::error::{Fault, R};
use crate::eval::{
    ActionApplication, Binding, Closure, Ctx, Defer, Env, LetFrom, Machine, Members, St, let_frame,
    lookup, push,
};
use crate::list::List;
use crate::value::{self, Value};
use warpspec_sema::evaluation::{AfterAssigned, Entry, Walk};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, OpId, VarId};
use warpspec_sema::messages::subscript_unassigned;

/// TLC prints operator arguments as part of the call but they are not state values
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LabelArgs<T, S> {
    Values(T),
    WithOperator(S),
}

/// The action a successor comes from, as TLC splits Next into actions: the innermost
/// operator applied to constant arguments, with those arguments
#[derive(Clone, Debug)]
pub(crate) struct Act {
    pub name: Rc<str>,
    args: Option<LabelArgs<List<Value>, Rc<str>>>,
    /// Index in the ordered startup split
    split: u64,
}

/// A step's action as a trace names it: the operator, and the arguments TLC lists as its
/// context
#[derive(Clone, Debug)]
pub(crate) struct Label {
    pub name: Rc<str>,
    pub args: Option<LabelArgs<List<Value>, Rc<str>>>,
    /// Which of TLC's actions it is, among those Next splits into
    pub split: u64,
}

impl Label {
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
        Act {
            name: Rc::from(name),
            args: None,
            split: 0,
        }
    }

    /// Which of TLC's actions this is, among those Next splits into
    pub fn split(&self) -> u64 {
        self.split
    }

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

    /// The label a successor from this action is traced under
    pub fn label(&self) -> Label {
        Label {
            name: self.name.clone(),
            args: self.args.clone(),
            split: self.split,
        }
    }
}

/// A part of an `UNCHANGED`: a variable, a variable an instance's ENABLED primes apart, with
/// its substitution in its scope, or another expression in its scope
enum Same<'p> {
    Var(VarId),
    Fresh(u32, &'p Expr, Env<'p>),
    Expr(&'p Expr, Env<'p>),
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
    Recovery(&'s std::cell::Cell<Option<u64>>, &'s mut RecoveryVisit<'s>),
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
    /// A worker's walk: it takes only member `member` of the choice, ignoring every state
    /// before the choice, and stops once that member is done, as the coordinator emits the
    /// rest; `reached` is set once the walk reaches the choice
    Take {
        member: u128,
        reached: &'f std::cell::Cell<bool>,
    },
}

/// The coordinator's side of a parallel Init: what decides whether to hand a choice's members
/// to the workers, and what the workers made of them
pub(crate) trait Fanout {
    /// Whether to hand members `done..n` of the first choice to the workers, the members
    /// before `done` having been walked on this thread
    fn wants(&mut self, n: u128, done: u128) -> bool;
    /// How many members one window hands to the workers
    fn chunk(&self) -> u128;
    /// What the workers made of members `range`, from its first
    fn window(&mut self, range: std::ops::Range<u128>) -> R<Window>;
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
        /// When true (fairness `ENABLED <<A>>_v`), refuse runtime faults reading `sub` on a
        /// partial state where TLC reports `TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE`
        refuse_partial: bool,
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
    /// Intermediate states counted as generated by top-level `\cdot` (`Tool.java`
    /// `nss.incrementStatesGenerated(sz)`), added to the state's generated count
    extra_generated: u64,
    /// True only for the top-level `enumerate_named` walk (`Worker`), where `\cdot` calls
    /// `Worker.incrementStatesGenerated(sz)`; false inside both operands of `\cdot` (`StateVec`
    /// and the anonymous `INextStateFunctor` wrapper, whose `incrementStatesGenerated` is a no-op)
    count_compose: bool,
    /// True when the error was raised inside an action composition `A \cdot B`
    in_compose: bool,
    /// Outer `s0` level that `Sink::Succ` callbacks (`ACTION_CONSTRAINT`, `CONSTRAINT`, `INVARIANT`)
    /// expect when an inner `B` of `A \cdot B` emits a successor
    outer_level: u64,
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
    enumerate_actions(m, s, next, sink, None)
}

/// Collect one StateVec before ModelChecker.doNext starts checking it
pub(crate) fn diagnostic_action(
    m: &Machine<'_>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    index: usize,
    emit: &mut RecoveryVisit<'_>,
) -> Result<u64, NextFault> {
    let boundary = std::cell::Cell::new(None);
    enumerate_actions(
        m,
        s,
        next,
        &mut Sink::Recovery(&boundary, emit),
        Some(index),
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
    enumerate_actions(m, s, next, sink, Some(index))
}

fn enumerate_actions(
    m: &Machine<'_>,
    s: &[Value],
    next: &mut Vec<Option<Value>>,
    sink: &mut Sink<'_>,
    index: Option<usize>,
) -> Result<u64, NextFault> {
    // only the search's own enumeration asks the CONSTRAINT as it builds a successor
    let batched = matches!(sink, Sink::Recovery(..) | Sink::Batch(..)) || index.is_some();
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
        extra_generated: 0,
        count_compose: true,
        in_compose: false,
        outer_level: m.search.level.get(),
    };
    let walk = m
        .next_actions()
        .map_err(|e| match e {
            split::SplitFailure::Refused(f) => f,
            split::SplitFailure::Startup(m) => Fault::unsupported(m),
        })
        .and_then(|actions| {
            s.iter().try_for_each(|v| m.clear_sources(v))?;
            let selected = index.map_or(actions, |i| &actions[i..=i]);
            for action in selected {
                if !e.go(action.pred, &action.env, None, &action.act)? {
                    break;
                }
            }
            Ok(())
        });
    match walk {
        Ok(_) => Ok(e.extra_generated),
        Err(fault) => Err(NextFault {
            fault,
            action: e.failed_in.take(),
            split: e.failed_split.take(),
            partial: e.partial.take().map(Box::new),
            extra_generated: e.extra_generated,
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
        extra_generated: 0,
        count_compose: false,
        in_compose: false,
        outer_level: m.search.level.get(),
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
        skipping: matches!(fork, Some(Fork::Take { .. })),
        fork,
        extra_generated: 0,
        count_compose: false,
        in_compose: false,
        outer_level: m.search.level.get(),
    };
    match e.go(a, &None, None, &Act::new("Init")) {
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
        extra_generated: 0,
        count_compose: false,
        in_compose: false,
        outer_level: m.search.level.get(),
    };
    m.with_levels(m.search.level.get(), Some(1), || {
        e.go(a, env, None, &Act::new("Next"))
    })?;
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
        extra_generated: 0,
        count_compose: false,
        in_compose: false,
        outer_level: m.search.level.get(),
    };
    let cont = Cont::Changed {
        sub,
        env: env.clone(),
        next: None,
        refuse_partial: true,
    };
    m.with_levels(m.search.level.get(), Some(1), || {
        e.go(a, env, Some(&cont), &Act::new("Next"))
    })?;
    Ok(found)
}

impl<'m, 'p, 's, 'k> Enum<'m, 'p, 's, 'k> {
    /// How a LET this walk crosses enters its frame: as TLC's `enabled` takes it while
    /// searching an ENABLED's witness, and as its walk of Init or an action otherwise
    fn let_from(&self) -> LetFrom {
        if self.sink.witness() {
            LetFrom::Enabled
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
        if self.walk == Walk::Init {
            return Ctx {
                cur: St::Partial(self.next),
                next: St::None,
                primed: false,
                enabled: false,
            };
        }
        Ctx {
            cur: self.s,
            next: St::Partial(self.next),
            primed: false,
            enabled: self.sink.witness(),
        }
    }

    /// Assigns variable `i` each member of `set` in turn, in TLC's `elements()` order, until
    /// the rest of the action asks to stop
    fn assign_each(&mut self, i: u32, ms: Members, k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        // each member is made as it is assigned, so a limit stops the walk
        let budget = self.m.budget();
        // only Init's first choice is split, which every thread reaches the same way
        match self.fork.take() {
            None => {}
            Some(Fork::Fan(fan)) => return self.fan_out(fan, i, &ms, k, act),
            Some(Fork::Take { member, reached }) => {
                reached.set(true);
                if member < ms.len() {
                    self.skipping = false;
                    let x = ms.get(member, budget)?;
                    self.assign(i, x, ValueSource::Unknown, k, act)?;
                }
                // the coordinator emits what follows the choice
                self.skipping = true;
                return Ok(false);
            }
        }
        self.assign_from(i, &ms, 0, k, act)
    }

    /// Assigns variable `i` members `from..` of `ms` in turn, until the rest of the action
    /// asks to stop
    fn assign_from(
        &mut self,
        i: u32,
        ms: &Members,
        from: u128,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let budget = self.m.budget();
        for j in from..ms.len() {
            let x = ms.get(j, budget)?;
            if !self.assign(i, x, ValueSource::Unknown, k, act)? {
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
        let budget = self.m.budget();
        let n = ms.len();
        let mut j = 0;
        while j < n && !fan.wants(n, j) {
            let x = ms.get(j, budget)?;
            if !self.assign(i, x, ValueSource::Unknown, k, act)? {
                return Ok(false);
            }
            j += 1;
        }
        while j < n {
            let end = n.min(j.saturating_add(fan.chunk()));
            let window = fan.window(j..end)?;
            // a window that finished no member and hands none back would never end
            if window.then == WindowEnd::HandBack || window.done.is_empty() {
                for states in window.done {
                    if !self.emit_fanned(fan, states, act)? {
                        return Ok(false);
                    }
                    j += 1;
                }
                return self.assign_from(i, ms, j, k, act);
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
            if !emit(t, act, &Known::NONE)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn target(&self, lhs: &'p Expr, env: &Env<'p>) -> R<Option<u32>> {
        let Some((i, primed)) = self.var_of(lhs, env, false)? else {
            return Ok(None);
        };
        let i = match (primed, self.walk) {
            (true, Walk::Next(_)) | (false, Walk::Init) => i,
            _ => return Ok(None),
        };
        Ok(self.next[i as usize].is_none().then_some(i))
    }

    /// Follows zero-argument definitions, threaded zero-written-arity calls inside
    /// parameterized instances, local LET aliases, `LET ... IN` wrappers, and operator
    /// arguments to the underlying expression in its own frame, stopping at the evaluator's
    /// depth limit so a cycle or deep chain is refused rather than misreported as a TLC
    /// evaluation error
    fn resolve_alias(&self, e: &'p Expr, env: Env<'p>) -> R<(&'p Expr, Env<'p>)> {
        let _g = self.m.enter()?;
        let threaded = self.m.prog.threaded_aliases.contains(&e.id());
        match &e.kind {
            ExprKind::Call(id, args) if args.is_empty() => {
                let op = &self.m.prog.hir.ops[*id];
                if op.params.is_empty() && !self.m.kept(*id)? {
                    return self.resolve_alias(&op.body, None);
                }
            }
            ExprKind::Call(id, args) if threaded => {
                let op = &self.m.prog.hir.ops[*id];
                if args.len() == op.params.len() && !self.m.kept(*id)? {
                    let slots = self.lazy_args(args, Some(&op.params), &env)?;
                    let fenv = push(&None, slots);
                    return self.resolve_alias(&op.body, fenv);
                }
            }
            ExprKind::CallLocal(s, args) if threaded => {
                let (b, frame) = lookup(&env, *s);
                match b {
                    Binding::Let(d, ..) if args.len() == d.params.len() => {
                        let slots = self.lazy_args(args, Some(&d.params), &env)?;
                        let fenv = push(&Some(frame.clone()), slots);
                        return self.resolve_alias(&d.body, fenv);
                    }
                    Binding::Op(Closure::Global(id)) => {
                        let op = &self.m.prog.hir.ops[*id];
                        if args.len() == op.params.len() && !self.m.kept(*id)? {
                            let slots = self.lazy_args(args, Some(&op.params), &env)?;
                            let fenv = push(&None, slots);
                            return self.resolve_alias(&op.body, fenv);
                        }
                    }
                    Binding::Op(Closure::Let(d, f)) if args.len() == d.params.len() => {
                        let slots = self.lazy_args(args, Some(&d.params), &env)?;
                        let fenv = push(&Some(f.clone()), slots);
                        return self.resolve_alias(&d.body, fenv);
                    }
                    _ => {}
                }
            }
            ExprKind::Local(s) => {
                let (b, frame) = lookup(&env, *s);
                match b {
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => {
                        return self.resolve_alias(x, tenv.clone());
                    }
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        return self.resolve_alias(&d.body, Some(frame.clone()));
                    }
                    Binding::Op(Closure::Global(id)) => {
                        let op = &self.m.prog.hir.ops[*id];
                        if op.params.is_empty() && !self.m.kept(*id)? {
                            return self.resolve_alias(&op.body, None);
                        }
                    }
                    Binding::Op(Closure::Let(d, f)) if d.params.is_empty() => {
                        return self.resolve_alias(&d.body, Some(f.clone()));
                    }
                    _ => {}
                }
            }
            ExprKind::Label(x) => return self.resolve_alias(x, env),
            ExprKind::Let(g, body) => {
                let fenv = let_frame(g, &env, self.let_from());
                return self.resolve_alias(body, fenv);
            }
            _ => {}
        }
        Ok((e, env))
    }

    /// Whether `v` is a variable this walk primes apart: it searches an ENABLED's witness,
    /// which holds a slot for it
    fn apart(&self, v: &warpspec_sema::hir::FreshVar) -> bool {
        self.walk != Walk::Init && (v.slot as usize) < self.next.len()
    }

    /// The variable `e` names, and whether primed: through zero-argument definitions (such as
    /// an INSTANCE substitution), local LET aliases in their own frames, and operator
    /// arguments such as `Set(x')` passing `x'` for `p` to assign in `p = 1`. A variable an
    /// instance's ENABLED primes apart is its own slot of the witness where primed, and
    /// otherwise its substitution
    fn var_of(&self, e: &'p Expr, env: &Env<'p>, primed: bool) -> R<Option<(u32, bool)>> {
        let (e, env) = self.resolve_alias(e, env.clone())?;
        match &e.kind {
            ExprKind::Var(i) => Ok(Some((i.slot(), primed))),
            ExprKind::Fresh(v) if primed && self.apart(v) => Ok(Some((v.slot, true))),
            ExprKind::Fresh(v) => self.var_of(&v.sub, &env, primed),
            ExprKind::Primed(i) => {
                if primed {
                    return Err(Fault::unsupported("a primed expression inside a prime"));
                }
                Ok(Some((i.slot(), true)))
            }
            ExprKind::Prime(x) => {
                if primed {
                    return Err(Fault::unsupported("a primed expression inside a prime"));
                }
                self.var_of(x, &env, true)
            }
            _ => Ok(None),
        }
    }

    fn init_source(&self, e: &Expr) -> Option<&crate::load::InitSource> {
        use crate::load::InitSource;
        fn find<'a>(root: &Expr, source: &'a InitSource, e: &Expr) -> Option<&'a InitSource> {
            if std::ptr::eq(root, e) {
                return Some(source);
            }
            let parts = match &root.kind {
                ExprKind::And(xs) | ExprKind::Or(xs) => xs.as_slice(),
                ExprKind::Quant(_, _, body) => std::slice::from_ref(body.as_ref()),
                _ => return None,
            };
            parts
                .iter()
                .zip(&source.parts)
                .find_map(|(x, s)| find(x, s.as_ref()?, e))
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
            let nested = assigned || !source.literal;
            let message = if nested {
                format!(
                    "In computing initial states, TLC expected a boolean expression,\nbut instead found {value}.\n{}",
                    source.text
                )
            } else {
                format!(
                    "The init state relation is not a boolean expression.\n{}",
                    source.text
                )
            };
            self.m
                .output
                .init_diagnostic
                .replace(Some(crate::check::InitDiagnostic::Predicate {
                    message: message.clone(),
                    stack: Vec::new(),
                    nested,
                    prints: Vec::new(),
                }));
            return Err(Fault::eval(message));
        }
        if value.as_bool()? {
            self.proceed(k, act)
        } else {
            Ok(true)
        }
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
            Some(Cont::Changed {
                sub,
                env,
                next,
                refuse_partial,
            }) => {
                let enabled = self.sink.witness();
                let next_lvl = self.m.next_state_level();
                // Tool.enabled reads each state separately before comparing the two values
                let map_partial = |state: St<'_>, f: Fault| match f {
                    Fault::Eval(why)
                    | Fault::Method(why)
                    | Fault::Sourced(why)
                    | Fault::Undefined(why)
                    | Fault::Module(why)
                    | Fault::Arithmetic(_, why)
                    | Fault::EmptySequence(why)
                    | Fault::Overflow(why)
                    | Fault::Assert(why)
                        if *refuse_partial
                            && matches!(state, St::Partial(p) if p.iter().any(Option::is_none)) =>
                    {
                        Fault::unsupported(format!(
                            "ENABLED <<A>>_v of a successor A leaves partly unassigned, where reading v fails ({why}), which TLC reports in words the interpreter does not give"
                        ))
                    }
                    other => other,
                };
                let cx0 = Ctx {
                    cur: self.s,
                    next: St::None,
                    primed: false,
                    enabled,
                };
                self.m.search.unassigned.set(None);
                let v0 = self.m.eval(sub, env, &cx0).map_err(|f| {
                    // TLC reads v in the state before the step without naming the operator
                    if enabled && self.m.search.unassigned.get().is_some() {
                        f
                    } else {
                        map_partial(cx0.cur, f)
                    }
                })?;
                let cx1 = Ctx {
                    cur: St::Partial(self.next),
                    next: St::None,
                    primed: false,
                    enabled,
                };
                self.m.search.unassigned.set(None);
                let v1 = self
                    .m
                    .with_levels(next_lvl, None, || self.m.eval(sub, env, &cx1))
                    .map_err(|f| match (f, self.m.search.unassigned.get()) {
                        (Fault::Undefined(_), Some(v)) if enabled => {
                            Fault::Eval(subscript_unassigned(&self.m.prog.hir.vars[v.index()]))
                        }
                        (f, _) => map_partial(cx1.cur, f),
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
                // TLC's `StateVec.addElement` updates the mutable next-state buffer's level to
                // `s0.getLevel() + 1` in place, so later choices in A read `level + 1`
                self.m
                    .search
                    .next_level
                    .set(Some(self.m.search.level.get() + 1));
                return Ok(true);
            }
            // Tool.getState collects the action even when the worker rejected a partial state
            Sink::Recovery(_, emit) | Sink::Batch(emit) => {
                return self
                    .m
                    .with_levels(self.outer_level, None, || emit(self.next, act));
            }
            Sink::Succ(emit) => emit,
        };
        let Some(t) = Succ::complete(self.next) else {
            let missing: Vec<&str> = self
                .next
                .iter()
                .enumerate()
                .filter(|(_, v)| v.is_none())
                .map(|(j, _)| self.m.prog.hir.vars[j].as_str())
                .collect();
            self.partial = Some(Partial {
                vars: self.next.clone(),
                label: act.label(),
            });
            if self.walk == Walk::Init {
                return Err(Fault::eval("current state is not a legal state"));
            }
            let (noun, verb) = match missing.len() {
                1 => ("variable", "is"),
                _ => ("variables", "are"),
            };
            return Err(Fault::eval(format!(
                "Successor state is not completely specified by the next-state action. The following {noun} {verb} not defined: {}.",
                missing.join(", ")
            )));
        };
        // a worker's walk before its choice: the coordinator emitted these
        if self.skipping {
            return Ok(true);
        }
        let known = self.early.as_ref().unwrap_or(&Known::NONE);
        // Run the successor callback at the outer `s0` level (for `ACTION_CONSTRAINT` etc.) and
        // restore the inner composition's `(level, next_level)` before resuming enumeration
        self.m
            .with_levels(self.outer_level, None, || emit(t, act, known))
    }

    /// Assigns `x'` to `v` for the rest of the conjuncts, a value from `source`
    fn assign(
        &mut self,
        i: u32,
        v: Value,
        source: ValueSource,
        k: Option<&Cont<'_, 'p>>,
        act: &Act,
    ) -> R<bool> {
        let held = self.m.hold_source(i as usize, source);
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
                match b {
                    Binding::Thunk(x, tenv) | Binding::Arg(x, tenv, _) => {
                        let tenv = tenv.clone();
                        self.go(x, &tenv, k, act)
                    }
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        let fenv = Some(frame.clone());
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
                    let (v, source) = {
                        let cx = self.cx();
                        let v = self.m.eval(rhs, env, &cx)?;
                        (v, self.m.built_by(rhs, env, &cx))
                    };
                    return self.assign(i, v, source, k, act);
                }
                self.guard(e, env, k, act)
            }
            ExprKind::In(lhs, set) => {
                if let Some(i) = self.target(lhs, env)? {
                    let s = {
                        let cx = self.cx();
                        self.m.eval(set, env, &cx)?
                    };
                    return self.assign_each(i, self.m.assignment_members(set, &s)?, k, act);
                }
                self.guard(e, env, k, act)
            }
            // TLC assigns an unassigned `x \subseteq S` (`x' \subseteq S` in Next or ENABLED)
            // each member of `SUBSET S` as it does `x \in SUBSET S`, and tests an assigned
            // one as a guard
            ExprKind::Builtin(BuiltinId::Subseteq, xs) => {
                let [lhs, set] = &xs[..] else {
                    unreachable!("\\subseteq has two operands")
                };
                if let Some(i) = self.target(lhs, env)? {
                    let s = {
                        let cx = self.cx();
                        self.m.eval(set, env, &cx)?
                    };
                    let subsets = crate::builtins::subset_of(s)?;
                    return self.assign_each(i, self.m.assignment_members(e, &subsets)?, k, act);
                }
                self.guard(e, env, k, act)
            }
            ExprKind::Unchanged(x) => {
                let mut parts = Vec::new();
                self.flatten_unchanged(x, env, &mut parts)?;
                self.unchanged(&parts, k, act)
            }
            // TLC's split into actions stops at `[A]_v`, so both of its alternatives keep the
            // name of the action holding it
            ExprKind::SquareAct(a, v) => {
                if !self.go(a, env, k, act)? {
                    return Ok(false);
                }
                let mut parts = Vec::new();
                self.flatten_unchanged(v, env, &mut parts)?;
                self.unchanged(&parts, k, act)
            }
            ExprKind::AngleAct(a, v) => {
                if self.walk == Walk::Init {
                    return Err(Fault::unsupported("<<A>>_v in Init"));
                }
                let node = Cont::Changed {
                    sub: v,
                    env: env.clone(),
                    next: k,
                    refuse_partial: false,
                };
                self.go(a, env, Some(&node), act)
            }
            ExprKind::Compose(a, b) => {
                if self.walk == Walk::Init {
                    self.guard(e, env, k, act)
                } else {
                    self.compose(a, b, env, k, act)
                }
            }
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
            return self.go(&op.body, &None, k, act);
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

    /// Single-variable lookup for `UNCHANGED`, matching TLC's `getVar`: unwraps 0-arity
    /// definitions, threaded parameterized-instance calls, `LET` wrappers, labels, and
    /// substituting `INSTANCE` boundaries when the target resolves to one variable
    fn unchanged_var(&self, x: &'p Expr, env: &Env<'p>) -> R<Option<Same<'p>>> {
        let _g = self.m.enter()?;
        let (e, eenv) = self.resolve_alias(x, env.clone())?;
        match &e.kind {
            ExprKind::Var(i) => Ok(Some(Same::Var(*i))),
            ExprKind::Fresh(v) if self.apart(v) => Ok(Some(Same::Fresh(v.slot, &v.sub, eenv))),
            ExprKind::Fresh(v) => self.unchanged_var(&v.sub, &eenv),
            _ => Ok(None),
        }
    }

    /// The parts of `UNCHANGED x` in order, matching TLC's `Tool.processUnchangedImpl` and
    /// `enabledUnchangedImpl`: first resolve a single variable through any alias (`getVar`),
    /// and otherwise unfold only tuples and 0-arity definitions or lazy bindings that do not
    /// cross a substituting `INSTANCE` (`SubstInNode`), `LET ... IN`, or label wrapper; any
    /// other expression is compared whole as `e' = e`
    fn flatten_unchanged(&self, x: &'p Expr, env: &Env<'p>, out: &mut Vec<Same<'p>>) -> R<()> {
        let _g = self.m.enter()?;
        if let Some(var) = self.unchanged_var(x, env)? {
            out.push(var);
            return Ok(());
        }
        let crosses_subst = self.m.prog.hir.subst_boundary_calls.contains(&x.id());
        let threaded = self.m.prog.threaded_aliases.contains(&x.id());
        match &x.kind {
            ExprKind::Tuple(xs) => {
                for y in xs {
                    self.flatten_unchanged(y, env, out)?;
                }
            }
            ExprKind::Fresh(v) if !self.apart(v) => {
                self.flatten_unchanged(&v.sub, env, out)?;
            }
            ExprKind::Call(id, args) if !crosses_subst && args.is_empty() => {
                let op = &self.m.prog.hir.ops[*id];
                if op.params.is_empty() && !self.m.kept(*id)? {
                    self.flatten_unchanged(&op.body, &None, out)?;
                } else {
                    out.push(Same::Expr(x, env.clone()));
                }
            }
            ExprKind::Call(id, args) if !crosses_subst && threaded => {
                let op = &self.m.prog.hir.ops[*id];
                if args.len() == op.params.len() && !self.m.kept(*id)? {
                    let slots = self.lazy_args(args, Some(&op.params), env)?;
                    let fenv = push(&None, slots);
                    self.flatten_unchanged(&op.body, &fenv, out)?;
                } else {
                    out.push(Same::Expr(x, env.clone()));
                }
            }
            ExprKind::CallLocal(s, args) if !crosses_subst && threaded => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Let(d, ..) if args.len() == d.params.len() => {
                        let slots = self.lazy_args(args, Some(&d.params), env)?;
                        let fenv = push(&Some(frame.clone()), slots);
                        self.flatten_unchanged(&d.body, &fenv, out)?;
                    }
                    Binding::Op(Closure::Global(id)) => {
                        let op = &self.m.prog.hir.ops[*id];
                        if args.len() == op.params.len() && !self.m.kept(*id)? {
                            let slots = self.lazy_args(args, Some(&op.params), env)?;
                            let fenv = push(&None, slots);
                            self.flatten_unchanged(&op.body, &fenv, out)?;
                        } else {
                            out.push(Same::Expr(x, env.clone()));
                        }
                    }
                    Binding::Op(Closure::Let(d, f)) if args.len() == d.params.len() => {
                        let slots = self.lazy_args(args, Some(&d.params), env)?;
                        let fenv = push(&Some(f.clone()), slots);
                        self.flatten_unchanged(&d.body, &fenv, out)?;
                    }
                    _ => out.push(Same::Expr(x, env.clone())),
                }
            }
            ExprKind::Local(s) if !crosses_subst => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Thunk(y, tenv) | Binding::Arg(y, tenv, _) => {
                        self.flatten_unchanged(y, tenv, out)?;
                    }
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        self.flatten_unchanged(&d.body, &Some(frame.clone()), out)?;
                    }
                    Binding::Op(Closure::Global(id)) => {
                        let op = &self.m.prog.hir.ops[*id];
                        if op.params.is_empty() && !self.m.kept(*id)? {
                            self.flatten_unchanged(&op.body, &None, out)?;
                        } else {
                            out.push(Same::Expr(x, env.clone()));
                        }
                    }
                    Binding::Op(Closure::Let(d, f)) if d.params.is_empty() => {
                        self.flatten_unchanged(&d.body, &Some(f.clone()), out)?;
                    }
                    _ => out.push(Same::Expr(x, env.clone())),
                }
            }
            _ => out.push(Same::Expr(x, env.clone())),
        }
        Ok(())
    }

    /// Takes each part of an `UNCHANGED` in order, as TLC does: an unassigned variable is
    /// assigned its value, an assigned one compared, and an expression compared with its
    /// primed value, which reads only the variables assigned before it
    fn unchanged(&mut self, parts: &[Same<'p>], k: Option<&Cont<'_, 'p>>, act: &Act) -> R<bool> {
        let Some((part, more)) = parts.split_first() else {
            return self.proceed(k, act);
        };
        match part {
            Same::Expr(x, env) => {
                let same = {
                    let cx = self.cx();
                    let now = self.m.eval(x, env, &cx)?;
                    let pcx = cx.primed();
                    let then = self.m.eval(x, env, &pcx)?;
                    value::eq(&now, &then, self.m.budget())?
                };
                if same {
                    self.unchanged(more, k, act)
                } else {
                    Ok(true)
                }
            }
            // its value in the current state is its substitution's
            Same::Fresh(i, sub, env) => {
                let now = {
                    let cx = self.cx();
                    self.m.eval(sub, env, &cx)?
                };
                let i = *i as usize;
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
            &Same::Var(i) => {
                // TLC evaluates the variable before it looks at the successor, so one Init
                // has not assigned is an error whether or not the action primed it
                let now = self.m.var(self.s, i)?;
                match &self.next[i.index()] {
                    None => {
                        // the state the step leaves holds the value, with no source
                        let held = self.m.hold_source(i.index(), ValueSource::Unsourced);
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
            return Err(Fault::unsupported(format!(
                "The current version of TLC does not support action composition ({why}). \
                 An incomplete implementation can be enabled via the tlc2.tool.impl.Tool.cdot=true java property."
            )));
        }
        let cur_lvl = self.m.search.level.get();
        let outer_next = self.m.next_state_level();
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
                extra_generated: 0,
                count_compose: false,
                in_compose: false,
                outer_level: cur_lvl,
            };
            // Tool.java: in `getNextStates`, `args[0]` runs with `acts` (`k`); in `enabled`,
            // `args[0]` runs with `ActionItemList.Empty` (`None`). `s0.copyWith(s1)` keeps `s0`'s
            // level for the intermediate state
            let left_k = if witness { None } else { k };
            if let Err(err) = self
                .m
                .with_levels(cur_lvl, Some(cur_lvl), || left.go(a, env, left_k, act))
            {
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
        if self.count_compose && matches!(self.sink, Sink::Succ(_)) {
            self.extra_generated += iss.len() as u64;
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
                extra_generated: 0,
                count_compose: false,
                in_compose: false,
                outer_level: self.outer_level,
            };
            let res = self
                .m
                .with_levels(cur_lvl + 1, Some(outer_next), || right.go(b, env, k, act));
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
