//! Actions, walked in continuation-passing style into [`Action`] regions: the conjuncts still
//! to evaluate after a branch point are specialized inside every branch, so each path knows
//! statically which primed variables it has assigned and with what, and ends where its region
//! does
//!
//! The walk follows TLC's `getInitStates` and `getNextStates`: conjuncts left to right,
//! disjuncts as the alternatives of an [`Action::Choose`] in order, an existential as one
//! alternative per context in `ContextEnumerator` order (the first bound varying fastest) or an
//! [`Action::ForEach`] over sets known only at run time, and a universal as its first context
//! and then the others in reverse, as TLC conses them onto the conjuncts still to evaluate. A
//! path that reaches the end generates its successor ([`Generated`]): incomplete when it left
//! a variable unassigned, else judged by each CONSTRAINT and then ACTION_CONSTRAINT in order,
//! the first false one pruning it
//!
//! [`application`] says which conjuncts test a Boolean and which still branch after the last
//! assignment, including TLC's warning setting

#![deny(clippy::wildcard_enum_match_arm)]

use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::{
    Application, Assignment, Given, LazyForm, OperatorCall, SetClass, ShapeFrames, application,
    kept, scan_target,
};
use warpspec_abi::{FaultCause, FaultStage};
use warpspec_sema::alias::{
    self, Host as AliasHost, Local, Order, Part, Target, UnchangedError, Why,
};
use warpspec_sema::evaluation::{AfterAssigned, Entry, Walk};
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, FreshVar, LetGroup, LocalSlot, OpId, Ops, VarId,
};
use warpspec_sema::startup::{ActiveConstraint, CompilerInput, ConstraintUse};
use warpspec_value::canon::CanonValue;

use super::env::{Bound, Callable, Env, FrameAlloc, LazyArgument, Scoped, let_frame, lookup, push};
use super::sets::{Members, Stream, Test};
use super::value::{Demand, static_domains};
use super::{
    Binding, Fails, Halt, InitExpansion, MAX_UNROLL, Mode, R, Spec, St, UnionOrder, WitnessUnion,
    WitnessValue, judge_prefix, prefix, sorts, static_bool, static_int, too_large, unsupported,
};
use crate::pipeline::core_ir::{
    Action, Bound as PlanBound, CoreBinOp, CoreExpr, CoreVal, Domain, EffectPhase, FoldSource,
    Generated, IterPlan, Judge, LoopPlan, MANY, Seek, Sort, Stmt, action_raises, each_action_stmt,
};
use crate::pipeline::types::TrapReason;

/// Members of an initial assignment from which one region for all of them is tried first
const LOOPED: usize = 256;

/// The region a walk builds, or why the path stopped
type A = R<Action>;

/// One alternative, none, or a choice between several in order
pub(super) fn choose(mut alts: Vec<Action>) -> Action {
    match alts.len() {
        0 => Action::Disabled,
        1 => alts.pop().expect("one alternative"),
        _ => Action::Choose(alts),
    }
}

/// Whether every run of `a` ends in an error, so nothing after it runs
fn raises(a: &Action) -> bool {
    match a {
        Action::Raise(_) => true,
        Action::Do(_, next) => raises(next),
        Action::If { then, els, .. } => raises(then) && raises(els),
        Action::Choose(alts) => alts.last().is_some_and(raises),
        Action::Disabled | Action::Found | Action::Generate(_) | Action::ForEach { .. } => false,
    }
}

/// How many copies of the right action a composition writes: one for each path of the left one,
/// even where two give the same assignment. The body of a loop is written once
fn written_paths(action: &Action) -> Option<usize> {
    match action {
        Action::Disabled | Action::Found | Action::Generate(_) => Some(1),
        Action::Raise(_) => Some(0),
        Action::Do(_, next) => written_paths(next),
        Action::If { then, els, .. } => Some(written_paths(then)?.max(written_paths(els)?)),
        Action::Choose(alts) => alts
            .iter()
            .try_fold(0usize, |n, a| n.checked_add(written_paths(a)?)),
        Action::ForEach { body, .. } => written_paths(body),
    }
}

/// The conjuncts a path still has to evaluate, innermost first
pub(super) enum Cont<'a> {
    /// The successor is generated
    Done,
    /// Finish a pure left walk before any of its results are observable.
    Collect,
    /// One entry of the outer worker's intermediate vector.
    Count,
    /// Go on with the right action from the state the left one reached.
    Compose(Rc<Right<'a>>),
    /// Unprimed reads in this walk come from a completed left path.
    From(Rc<Cont<'a>>),
    /// The path is a witness of the ENABLED it searches
    Found,
    /// The end of the body of a universal action, which found this many variables assigned
    Passed(usize),
    Then(&'a Expr, Env<'a>, Rc<Cont<'a>>),
    /// The rest of a wide interval after the first member
    ForallTail {
        binds: &'a [Bind],
        body: &'a Expr,
        env: Env<'a>,
        first: i32,
        last: i32,
        site: ExprId,
        next: Rc<Cont<'a>>,
    },
    /// The part of `<<A>>_v` after A: v has another value in the successor, as far as the path
    /// has assigned it, than in the current state
    Changed(&'a Expr, Env<'a>, Rc<Cont<'a>>),
    /// The parts of an `UNCHANGED` from this one on, stated by the expression
    Unchanged(Unchanged<'a>, usize, &'a Expr, Rc<Cont<'a>>),
}

/// The right action of a composition, walked from each state the left one reaches
pub(super) struct Right<'a> {
    action: &'a Expr,
    env: Env<'a>,
    /// What the composition's own path assigned before it
    output: St<'a>,
    then: RightWalk<'a>,
    /// The levels the composition itself reads, none in a search that reads none
    levels: Option<ActionLevels>,
    /// The last effect a walk of the right action wrote, which its next walk goes on from: none
    /// where the left one is walked once, so that the effects are numbered as they are met
    effects: Option<Cell<u64>>,
}

/// How the right action of a composition is taken from each state of the left one
enum RightWalk<'a> {
    /// Walked as an action, going on with the conjuncts after the composition
    Action(Rc<Cont<'a>>),
    /// Tested as a Boolean on a step already made, where the first that holds ends the search
    Test,
}

/// The states `TLCGet("level")` tells of in an action
#[derive(Clone, Copy)]
pub(super) struct ActionLevels {
    /// The state the action starts from, in steps past the one Next expands
    pub(super) source: u32,
    /// The one a primed read tells of
    pub(super) output: OutputLevel,
}

#[derive(Clone, Copy)]
pub(super) enum OutputLevel {
    /// The successor Next makes
    Successor,
    /// The state the left action of a composition is building. TLC gives the one it builds
    /// first the level it starts the buffer with, and each after one it collected the level
    /// past the source
    Collected { first: BufferLevel, before: Met },
}

/// The level TLC starts the buffer of a composition's left action with
#[derive(Clone, Copy)]
pub(super) enum BufferLevel {
    /// The source's, in a walk
    Source,
    /// An initial state's, in a test
    Initial,
}

/// Whether the walk of a left action collected a state before where it stands
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Met {
    No,
    Yes,
    /// Only a run tells
    Unknown,
}

impl Met {
    pub(super) fn or(self, other: Self) -> Self {
        if self == other { self } else { Self::Unknown }
    }
}

impl ActionLevels {
    /// The levels of Next outside every composition
    pub(super) const NEXT: Self = Self {
        source: 0,
        output: OutputLevel::Successor,
    };

    fn left(self, first: BufferLevel) -> Self {
        Self {
            source: self.source,
            output: OutputLevel::Collected {
                first,
                before: Met::No,
            },
        }
    }

    fn right(self) -> Self {
        Self {
            source: self.source + 1,
            output: self.output,
        }
    }
}

impl<'a> Cont<'a> {
    fn terminal(self: &Rc<Self>) -> Rc<Self> {
        let mut at = self;
        while let Self::Then(_, _, tail) = at.as_ref() {
            at = tail;
        }
        at.clone()
    }

    /// Tool.getNextStates passes the remaining conjuncts to both walks.
    /// Replace only their final destination.
    fn ending(&self, end: Rc<Self>) -> R<Rc<Self>> {
        match self {
            Self::Then(e, env, tail) => Ok(Rc::new(Self::Then(e, env.clone(), tail.ending(end)?))),
            Self::Done | Self::From(..) | Self::Compose(..) | Self::Count | Self::Collect => {
                Ok(end)
            }
            Self::Changed(..)
            | Self::Unchanged(..)
            | Self::Found
            | Self::Passed(_)
            | Self::ForallTail { .. } => unsupported(
                DeclineRule::IntermediateState,
                "action composition in a witness or subscript",
            ),
        }
    }

    /// A constraint runs at the end of the same continuation. Keep its inputs
    /// static too, so it can fold before trying to loop over other bindings
    fn mentions(&self, spec: &Spec<'a>, v: VarId) -> R<bool> {
        let mut pending: Vec<_> = spec
            .input
            .checks
            .constraints
            .iter()
            .map(|c| c.asked())
            .collect();
        let mut rest = self;
        while let Self::Then(e, _, next) = rest {
            pending.push(*e);
            rest = next;
        }
        let mut seen = HashSet::new();
        while let Some(e) = pending.pop() {
            spec.control.tick()?;
            if matches!(e.kind, ExprKind::Var(id) if id == v) {
                return Ok(true);
            }
            if let ExprKind::Call(op, _) | ExprKind::OpRef(op) = e.kind
                && seen.insert(op)
            {
                pending.push(&spec.input.program.ops[op].body);
            }
            e.each_child(&mut |child| pending.push(child));
        }
        Ok(false)
    }

    /// Guard trials and quantified tests end in Found even within Next
    fn generates(&self) -> bool {
        let mut at = self;
        loop {
            match at {
                Self::Done | Self::Count | Self::Collect | Self::From(..) => return true,
                Self::Compose(right) => match &right.then {
                    RightWalk::Action(rest) => at = rest,
                    RightWalk::Test => return false,
                },
                Self::Found | Self::Passed(_) => return false,
                Self::Then(_, _, rest)
                | Self::ForallTail { next: rest, .. }
                | Self::Changed(_, _, rest)
                | Self::Unchanged(_, _, _, rest) => at = rest,
            }
        }
    }
}

type Unchanged<'a> = Rc<[Part<'a, Env<'a>>]>;

enum ForallDomains {
    Unordered(Vec<Domain>),
    /// One bound over `lo..hi`, whose first member TLC tests first and the others last first
    Interval {
        lo: CoreVal,
        hi: CoreVal,
    },
    IntervalTail {
        first: i32,
        last: i32,
    },
}

/// Which member a pass of a universal action loop tests
enum MemberOrder {
    /// The one the loop lists
    Listed,
    /// The complement of the one it lists
    Reversed,
    /// `first` where the loop lists `at`, its first, and elsewhere the one after the complement
    /// of the one it lists
    Rotated { first: CoreVal, at: CoreVal },
}

// UNCHANGED retains the frames of expressions compared later, so allocate
// tracked frames here. Assignment targets only need the shared shape walk.
struct UnchangedHost<'a, 'f> {
    input: &'a CompilerInput<'a>,
    frames: &'f mut FrameAlloc,
    assignment: Assignment,
}

impl<'a> AliasHost<'a> for UnchangedHost<'a, '_> {
    type Frames = Env<'a>;
    type Error = std::convert::Infallible;

    fn ops(&self) -> &'a Ops {
        &self.input.program.ops
    }

    fn max_depth(&self) -> u32 {
        warpspec_sema::MAX_UNFOLD_DEPTH
    }

    fn global(&self) -> Self::Frames {
        None
    }

    fn let_group(
        &mut self,
        frames: &Self::Frames,
        _site: ExprId,
        group: &'a LetGroup,
    ) -> Self::Frames {
        let_frame(self.frames, group, frames)
    }

    fn arguments(
        &mut self,
        callee: &Self::Frames,
        _site: ExprId,
        _arities: &[u32],
        args: &'a [Expr],
        caller: &Self::Frames,
    ) -> Result<Self::Frames, Self::Error> {
        let slots = args
            .iter()
            .map(|a| Bound::Lazy(LazyArgument::new(a, caller, self.frames.loops)))
            .collect();
        Ok(push(self.frames, callee, slots))
    }

    fn local(&self, frames: &Self::Frames, slot: LocalSlot) -> Local<'a, Self::Frames> {
        frames.local(slot)
    }

    fn is_kept(&self, op: OpId) -> Result<bool, Self::Error> {
        Ok(kept(self.input, op))
    }

    fn is_apart(&self, fresh: &FreshVar) -> bool {
        self.assignment.is_apart(fresh)
    }
}

/// Whether at most one path through `a` ends in a witness
pub(super) fn one_path(a: &Action) -> bool {
    match a {
        Action::Disabled | Action::Raise(_) | Action::Found | Action::Generate(_) => true,
        Action::Do(_, rest) => one_path(rest),
        Action::If { then, els, .. } => one_path(then) && one_path(els),
        Action::Choose(_) | Action::ForEach { .. } => false,
    }
}

impl<'a> Spec<'a> {
    /// The action `e` walked from `st` in a region of its own, going on with `k`
    pub(super) fn scoped(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        self.region(|s| s.act(e, env, k, st))
    }

    /// Init or one predicate in the scope frozen when startup split Next
    pub(super) fn action_root(&mut self, e: &'a Expr, env: &Env<'a>, st: St<'a>) -> A {
        self.region(|s| s.act(e, env, Rc::new(Cont::Done), st))
    }

    /// The search for a witness of `ENABLED act`, or `ENABLED <<act>>_sub`, from the current
    /// state, as `Tool.enabled` walks it: the alternatives in order, still enumerated after
    /// the last assignment
    pub(super) fn witnesses(&mut self, act: &'a Expr, sub: Option<&'a Expr>, env: &Env<'a>) -> A {
        let found = Rc::new(Cont::Found);
        let k = match sub {
            Some(v) => Rc::new(Cont::Changed(v, env.clone(), found)),
            None => found,
        };
        let st = St {
            mode: Mode::Witness,
            primed: vec![None; self.vars() + self.input.program.fresh.len()],
        };
        let changing = std::mem::replace(&mut self.changing, false);
        let primed_reads = std::mem::take(&mut self.primed_reads);
        let search = self.region(|s| s.act(act, env, k, st));
        self.primed_reads = primed_reads;
        self.changing = changing;
        search
    }

    /// Runs `f` where an action reads `levels`
    pub(super) fn at_levels<T>(
        &mut self,
        levels: Option<ActionLevels>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let before = std::mem::replace(&mut self.action_levels, levels);
        let r = f(self);
        self.action_levels = before;
        r
    }

    /// Whether the left action being walked collected a state so far
    pub(super) fn collected(&mut self) -> Option<&mut Met> {
        match &mut self.action_levels {
            Some(ActionLevels {
                output: OutputLevel::Collected { before, .. },
                ..
            }) => Some(before),
            Some(_) | None => None,
        }
    }

    fn collects(&mut self, met: Met) {
        if let Some(before) = self.collected() {
            *before = met;
        }
    }

    /// Runs `f` in a scope of its own: the statements it wrote come before the region it
    /// gives, or before the one a path that stopped ends with
    pub(super) fn region(&mut self, f: impl FnOnce(&mut Self) -> A) -> A {
        let entries = self.entries;
        self.open();
        let r = f(self);
        let r = r.or_else(|h| self.closed(h).map(Fails::action));
        let stmts = self.close();
        self.entries = entries;
        r.map(|a| prefix(stmts, a))
    }

    /// [`Self::region`] for a path a run takes only where a condition known at run time holds
    pub(super) fn branch(&mut self, f: impl FnOnce(&mut Self) -> A) -> A {
        self.conditional(|s| s.region(f))
    }

    fn next_conj(&mut self, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        match &*k {
            Cont::Done => self.candidate(st),
            Cont::Collect => {
                self.collects(Met::Yes);
                Ok(Action::Disabled)
            }
            Cont::Count => {
                self.collects(Met::Yes);
                Ok(Action::Generate(Generated::Intermediate))
            }
            Cont::Compose(right) => {
                // `Tool.enabled` takes any state its first action reaches
                let searched = matches!(right.then, RightWalk::Action(_))
                    && right.output.mode == Mode::Witness;
                if !searched && st.primed.iter().any(Option::is_none) {
                    return unsupported(
                        DeclineRule::IntermediateState,
                        "a partially assigned intermediate state",
                    );
                }
                if st.primed.iter().flatten().any(|x| x.unlisted()) {
                    return unsupported(
                        DeclineRule::LazyValue,
                        "an intermediate state with a set TLC cannot list",
                    );
                }
                // Keep primed reads on the output and isolate cached local values
                // from the previous unprimed state.
                let previous = self.intermediate.replace(st);
                let names = std::mem::take(&mut self.names);
                let left = (right.effects.as_ref()).map(|e| self.b.number_from(e.get()));
                let levels = right.levels.map(ActionLevels::right);
                let action = self.at_levels(levels, |s| s.composed_right(right));
                if let (Some(effects), Some(left)) = (&right.effects, left) {
                    effects.set(self.b.number_from(left));
                }
                self.names = names;
                self.intermediate = previous;
                self.collects(Met::Yes);
                action
            }
            Cont::From(rest) => self.next_conj(rest.clone(), st),
            Cont::Found => Ok(Action::Found),
            Cont::Passed(n) => match st.primed.iter().flatten().count() == *n {
                true => Ok(Action::Found),
                false => unsupported(
                    DeclineRule::IntermediateState,
                    "a new assignment inside a universal action loop",
                ),
            },
            Cont::Changed(v, env, rest) => {
                let same = self.action_comparison(v, env, &st)?;
                let changed = self.not(same);
                self.guarded(changed, rest.clone(), st)
            }
            Cont::Then(e, env, rest) => self.act(e, env, rest.clone(), st),
            Cont::ForallTail {
                binds,
                body,
                env,
                first,
                last,
                site,
                next,
            } => self.forall_loop(
                (
                    binds,
                    ForallDomains::IntervalTail {
                        first: *first,
                        last: *last,
                    },
                ),
                body,
                env,
                next.clone(),
                st,
                Some(*site),
            ),
            Cont::Unchanged(parts, at, e, rest) => {
                self.unchanged(parts.clone(), *at, e, rest.clone(), st)
            }
        }
    }

    /// Specializes the action `e` in `env`, then the conjuncts of `k`, on the path `st`
    fn act(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        self.charge(1)?;
        let id = Some(e.id());
        let walk = match st.mode {
            Mode::Init => Walk::Init,
            Mode::Next => Walk::Next(self.input.config.after_assigned),
            Mode::Witness => Walk::Next(AfterAssigned::Walk),
            Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::WitnessPrime
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => {
                return unsupported(
                    DeclineRule::UnsupportedActionEntry,
                    "action outside a state walk",
                );
            }
        };
        let entry = walk.entry(&st.primed, Option::is_some);
        match application(self.input, e, entry)? {
            Application::Walk => {}
            Application::Predicate | Application::Kept(_) => {
                return self.guard_value(e, env, k, st);
            }
            Application::Function(f, args) => {
                return self.function_action((f, args), e, env, entry, k, st);
            }
            Application::KeptDomain {
                op,
                owner,
                key,
                body,
            } => {
                self.kept_once(body, &st)?;
                let entry = self.kept_entry((op, owner), key, body, env, &st, id)?;
                let at = st.clone();
                return self.entered(&entry, &at, |s, body, env| s.act(body, env, k, st));
            }
            Application::Operator(OperatorCall::Global(op, args)) => {
                return self.act_call(&Callable::Global(op), args, env, k, st);
            }
            Application::Operator(OperatorCall::Local(slot, args)) => {
                return self.local_action(slot, args, e, env, k, st);
            }
            Application::Value | Application::Builtin(..) => {
                return unsupported(
                    DeclineRule::UnprovenOperation,
                    "a value without an action entry",
                );
            }
        }
        if self.intermediate.is_none()
            && let Some(holds) = self.guard_test(e, env, &k, &st)?
        {
            return self.guarded(holds, k, st);
        }
        self.act_form(e, env, k, st)
    }

    /// The walk of a form that is no application, whose guards no state settles together
    fn act_form(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        let id = Some(e.id());
        match &e.kind {
            ExprKind::And(xs) => {
                let k = xs
                    .iter()
                    .rev()
                    .fold(k, |k, x| Rc::new(Cont::Then(x, env.clone(), k)));
                self.next_conj(k, st)
            }
            ExprKind::Or(xs) => {
                let mut alts = Vec::with_capacity(xs.len());
                for x in xs {
                    alts.push(self.region(|s| s.act(x, env, k.clone(), st.clone()))?);
                }
                Ok(choose(alts))
            }
            ExprKind::Label(x) => self.act(x, env, k, st),
            ExprKind::Let(g, body) => {
                let env = if st.mode == Mode::Witness {
                    self.let_env(g, env)
                } else {
                    self.action_let_env(g, env)
                };
                self.act(body, &env, k, st)
            }
            ExprKind::If(c, a, b) => {
                let c = self.truth(c, env, &st, "an IF condition")?;
                self.act_if(c, a, Some(b), env, k, st)
            }
            ExprKind::Case(arms, other) => self.act_case(arms, other.as_deref(), env, k, st, e),
            ExprKind::Implies(a, b) => {
                // TLC walks the consequent only where the antecedent holds, and goes on with
                // the path where it does not
                let c = self.truth(a, env, &st, "an implication")?;
                self.act_if(c, b, None, env, k, st)
            }
            ExprKind::Quant(false, binds, body) => self.exists(binds, body, env, k, st, e),
            ExprKind::Quant(true, binds, body) => self.forall(binds, body, env, k, st, e),
            ExprKind::Call(..) | ExprKind::CallLocal(..) => unsupported(
                DeclineRule::UnprovenOperation,
                "operator without a call proof",
            ),
            ExprKind::Local(slot) => match lookup(env, *slot) {
                Some((Bound::Lazy(arg), at)) => self.argument_action(arg, at, *slot, k, st),
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.unfold(|s| s.act(&def.body, &at, k, st))
                }
                Some((Bound::Let(_) | Bound::Op(_) | Bound::Val(_), _)) | None => {
                    self.guard_value(e, env, k, st)
                }
            },
            ExprKind::Eq(lhs, rhs) => self.assign_value(lhs, rhs, e, env, k, st),
            ExprKind::In(lhs, set) => self.assign_member(lhs, set, e, env, k, st),
            ExprKind::Builtin(warpspec_sema::hir::BuiltinId::Subseteq, args) if args.len() == 2 => {
                self.assign_subset(&args[0], &args[1], e, env, k, st)
            }
            ExprKind::App(..) => unsupported(
                DeclineRule::UnprovenOperation,
                "application without a function proof",
            ),
            ExprKind::Unchanged(x) => {
                let parts = self.unchanged_parts(x, env, &st)?;
                self.unchanged(parts, 0, e, k, st)
            }
            ExprKind::SquareAct(a, v) => {
                // `[A]_v` is `A \/ UNCHANGED v`
                let parts = self.unchanged_parts(v, env, &st)?;
                let first = self.region(|s| s.act(a, env, k.clone(), st.clone()))?;
                let second = self.region(|s| s.unchanged(parts, 0, e, k, st))?;
                Ok(Action::Choose(vec![first, second]))
            }
            ExprKind::AngleAct(a, v) => {
                self.act(a, env, Rc::new(Cont::Changed(v, env.clone(), k)), st)
            }
            ExprKind::Compose(a, b) => {
                if let Some(why) = self.input.jvm.cdot_disabled() {
                    return Ok(Action::Raise(self.site(FaultCause::EvalError, why, id)));
                }
                let first = self.b.sites().len();
                let action = self.compose(a, b, env, k, st)?;
                self.b.composed_since(first);
                Ok(action)
            }
            ExprKind::Temporal(..) => unsupported(
                DeclineRule::UnsupportedActionEntry,
                "a temporal form in an action",
            ),
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Var(_)
            | ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_)
            | ExprKind::Builtin(..)
            | ExprKind::Enabled(_)
            | ExprKind::Not(_)
            | ExprKind::Equiv(..)
            | ExprKind::Neq(..)
            | ExprKind::NotIn(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::FuncSet(..)
            | ExprKind::Record(_)
            | ExprKind::RecordSet(_)
            | ExprKind::Except(..)
            | ExprKind::Field(..)
            | ExprKind::Tuple(_)
            | ExprKind::Product(_) => unsupported(
                DeclineRule::UnprovenOperation,
                "a predicate without a value entry",
            ),
        }
    }

    /// `f[args]` as an action: its constructor's one entry, or a test of the value applied
    fn function_action(
        &mut self,
        (f, args): (&'a Expr, &'a [Expr]),
        e: &'a Expr,
        env: &Env<'a>,
        entry: Entry,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        let id = Some(e.id());
        let built = self.constructor(f, env);
        let target = entry.function_target();
        let whole = match &built {
            Some(c) => self.built_before_key(c, target, &st)?,
            None => false,
        };
        if !(whole && built.as_ref().is_some_and(|c| c.anew)) {
            self.applied_once(f, env, built.as_ref(), &st)?;
        }
        let Some(c) = built else {
            return self.guard_value(e, env, k, st);
        };
        if whole {
            // an earlier use of a shared name may have kept it unbuilt, where an entry
            // no key asks for never fails
            let raising = match c.anew {
                true => self.raising,
                false => self.raising.entry(),
            };
            let holds = self.raising(raising, |s| {
                s.with_target(target, |s| s.applied_built(f, args, env, &st, id))
            })?;
            let holds = self.boolean(holds, "an action", id)?;
            return self.guarded(holds, k, st);
        }
        let entry = self.entry(c, target, args, env, &st, id)?;
        let at = st.clone();
        self.entered(&entry, &at, |s, body, env| s.act(body, env, k, st))
    }

    /// The action a local name stands for, applied to `args`
    fn local_action(
        &mut self,
        slot: LocalSlot,
        args: &'a [Expr],
        e: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        match lookup(env, slot) {
            Some((Bound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                self.unfold(|s| s.act(&def.body, &at, k, st))
            }
            Some((Bound::Let(def), at)) => self.act_call(&Callable::Let(def, at), args, env, k, st),
            Some((Bound::Op(c), _)) => self.act_call(&c, args, env, k, st),
            Some((Bound::Lazy(arg), at)) if args.is_empty() => {
                self.argument_action(arg, at, slot, k, st)
            }
            Some((Bound::Val(_), _)) if args.is_empty() => self.guard_value(e, env, k, st),
            Some((Bound::Lazy(..) | Bound::Val(_), _)) | None => unsupported(
                DeclineRule::UnprovenOperation,
                "an unresolved local action call",
            ),
        }
    }

    /// Walks `then` where `c` holds, and elsewhere `els`, or the rest of the path where there
    /// is none
    fn act_if(
        &mut self,
        c: CoreVal,
        then: &'a Expr,
        els: Option<&'a Expr>,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        self.split(
            c,
            |s| s.act(then, env, k.clone(), st.clone()),
            |s| match els {
                Some(els) => s.act(els, env, k.clone(), st.clone()),
                None => s.next_conj(k.clone(), st.clone()),
            },
        )
    }

    /// Walks `yes` where `c` holds and `no` elsewhere
    pub(super) fn split(
        &mut self,
        c: CoreVal,
        yes: impl Fn(&mut Self) -> A,
        no: impl Fn(&mut Self) -> A,
    ) -> A {
        match static_bool(&c) {
            Some(true) => yes(self),
            Some(false) => no(self),
            None => {
                let (then, els) = self.either(|s| s.branch(&yes), |s| s.branch(&no))?;
                Ok(Action::If {
                    cond: c,
                    then: Box::new(then),
                    els: Box::new(els),
                })
            }
        }
    }

    /// `x' = rhs`, an assignment where `lhs` names a variable the path has not given a value
    fn assign_value(
        &mut self,
        lhs: &'a Expr,
        rhs: &'a Expr,
        e: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        match self.target(lhs, env, &st)? {
<<<<<<< HEAD
            Some(v) if st.primed[v.index()].is_none() => self.assign_rhs(v, rhs, env, k, st),
||||||| 3e86a7b80
            Some(v) if st.primed[v.index()].is_none() => {
                let x = self.value(rhs, env, &st)?;
                let binding = self.binding(Given::Value, rhs, env, &st);
                self.assign(v, x, &binding, k, st)
            }
=======
            Some(v) if st.primed[v.index()].is_none() => {
                let x = self.held(rhs, env, &st)?;
                let binding = self.binding(Given::Value, rhs, env, &st);
                let mut st = st;
                st.primed[v.index()] = Some(super::Assignment {
                    order: x.order,
                    ..binding.bind(x.value, self.frames.loops)
                });
                self.next_conj(k, st)
            }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            Some(_) | None => self.guard_value(e, env, k, st),
        }
    }

    /// Assigns the unassigned `v` the value of `rhs`
    pub(super) fn assign_rhs(
        &mut self,
        v: VarId,
        rhs: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        if self.unlisted(rhs, env, &st)?.is_some()
            && let Some(walked) = self.assign_unlisted(v, rhs, env, &k, &st)?
        {
            return Ok(walked);
        }
        let x = self.value(rhs, env, &st)?;
        let binding = self.binding(Given::Value, rhs, env, &st);
        self.assign(v, x, &binding, k, st)
    }

    /// `x' \in set`, which assigns `x'` each member
    fn assign_member(
        &mut self,
        lhs: &'a Expr,
        set: &'a Expr,
        e: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        match self.target(lhs, env, &st)? {
            Some(v) if st.primed[v.index()].is_none() => {
                let binding = self.binding(Given::Part, set, env, &st);
                self.streamed(set, env, &st, &|s, members| {
                    s.assign_in(v, members, &binding, k.clone(), st.clone())
                })
            }
            Some(_) | None => self.guard_value(e, env, k, st),
        }
    }

    /// `x' \subseteq set`, which assigns `x'` each subset, as `x' \in SUBSET set`
    fn assign_subset(
        &mut self,
        lhs: &'a Expr,
        set: &'a Expr,
        e: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        match self.target(lhs, env, &st)? {
            Some(v) if st.primed[v.index()].is_none() => {
                let s = self.subsets(set, env, &st, Some(e.id()))?;
                let binding = self.binding(Given::Part, set, env, &st);
                self.assign_in(v, s, &binding, k, st)
            }
            Some(_) | None => self.guard_value(e, env, k, st),
        }
    }

    /// The variable `lhs` assigns where it stands left of `=`, `\in` or `\subseteq`: `x'` in
    /// Next, `x` in Init, through labels, aliases and the argument a parameter names
    pub(super) fn target(&self, lhs: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Option<VarId>> {
        let assignment = match st.mode {
            Mode::Init => Assignment::Init,
            Mode::Next | Mode::Witness => Assignment::Next {
                slots: st.primed.len(),
            },
            Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::WitnessPrime
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => return Ok(None),
        };
        match scan_target(self.input, lhs, assignment, env) {
            Target::Variable(v) => Ok(Some(v)),
            Target::Apart(f, _) => Ok(Some(VarId::from_index(f.slot as usize))),
            Target::Argument | Target::NotAVariable => Ok(None),
            Target::Unresolved(Why::Depth) => unsupported(
                DeclineRule::LoweringCapacityLimit,
                "an assignment through a long chain of names",
            ),
            Target::Unresolved(Why::NestedPrime) => unsupported(
                DeclineRule::UnsupportedActionEntry,
                "a primed expression inside a prime",
            ),
        }
    }

    /// Replay the pure left walk in enumeration order instead of materializing
    /// its vector. A failing branch must precede all counts and right walks.
    fn compose(
        &mut self,
        a: &'a Expr,
        b: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        if !matches!(st.mode, Mode::Next | Mode::Witness) {
            return unsupported(
                DeclineRule::IntermediateState,
                "composition outside a successor walk",
            );
        }
        if st.primed.len() != self.vars() {
            return unsupported(
                DeclineRule::IntermediateState,
                "a composition where an ENABLED primes an expression apart",
            );
        }
        // s0.copyWith(s1) copies the source value for each already assigned slot.
        // B starts instead with s1, including its original assignments.
        let mut seed = St {
            mode: Mode::Next,
            primed: st.primed.clone(),
        };
        for (i, slot) in seed.primed.iter_mut().enumerate() {
            if slot.is_some() {
                let v = VarId::from_index(i);
                *slot = match &self.intermediate {
                    Some(mid) => mid.primed[i].clone(),
                    None => Some(
                        Binding::Stored.bind(self.bind(CoreExpr::ReadVar(v), self.var_sort(v)), 0),
                    ),
                };
            }
        }
        let searches = st.mode == Mode::Witness;
        let (levels, then, conjuncts) = match searches {
            true => (None, RightWalk::Action(k), None),
            false => {
                let rest = k.ending(Rc::new(Cont::From(k.terminal())))?;
                (self.action_levels, RightWalk::Action(rest), Some(k))
            }
        };
        let outer = (conjuncts.as_ref()).is_some_and(|k| matches!(*k.terminal(), Cont::Done));
        let right = Right {
            action: b,
            env: env.clone(),
            output: st,
            then,
            levels,
            effects: None,
        };
        let changing = std::mem::replace(&mut self.changing, false);
        let paths = self.composition(
            (a, conjuncts.as_ref(), seed),
            BufferLevel::Source,
            right,
            outer,
        );
        self.changing = changing;
        paths
    }

    /// `A \cdot B` on a step already made, as TLC's `eval` tests it: it builds every state `a`
    /// leads to from an empty one, then tests `b` from each in turn until it holds
    pub(super) fn composed_value(
        &mut self,
        a: &'a Expr,
        b: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<CoreVal> {
        let levels = match st.mode {
            Mode::Next | Mode::Step | Mode::Edge => self.action_levels,
            Mode::Witness => None,
            Mode::Init
            | Mode::WitnessPrime
            | Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Primed
            | Mode::Atom
            | Mode::Post => {
                return unsupported(
                    DeclineRule::IntermediateState,
                    "a composition tested outside a step",
                );
            }
        };
        let seed = St {
            mode: Mode::Next,
            primed: vec![None; self.vars()],
        };
        let right = Right {
            action: b,
            env: env.clone(),
            output: st.clone(),
            then: RightWalk::Test,
            levels,
            effects: None,
        };
        let changing = std::mem::replace(&mut self.changing, false);
        let search =
            self.region(|s| s.composition((a, None, seed), BufferLevel::Initial, right, false));
        self.changing = changing;
        Ok(self.witness(Seek::Any, search?))
    }

    /// The right action of a composition, from the state of the left one just made current
    fn composed_right(&mut self, right: &Right<'a>) -> A {
        match &right.then {
            RightWalk::Action(k) => {
                self.scoped(right.action, &right.env, k.clone(), right.output.clone())
            }
            RightWalk::Test => self.region(|s| {
                let holds = s.truth(right.action, &right.env, &right.output, "an action")?;
                s.guarded(holds, Rc::new(Cont::Found), right.output.clone())
            }),
        }
    }

    /// The walks of a composition: each state `a` leads to from `seed` through `conjuncts`,
    /// then `right` from each
    fn composition(
        &mut self,
        (a, conjuncts, seed): (&'a Expr, Option<&Rc<Cont<'a>>>, St<'a>),
        first: BufferLevel,
        mut right: Right<'a>,
        outer: bool,
    ) -> A {
        let env = right.env.clone();
        let levels = right.levels.map(|levels| levels.left(first));
        let from = self.b.last_effect();
        // each walk of the left action after the first repeats its effects under their numbers
        let left = |s: &mut Self, end| {
            let end = match conjuncts {
                Some(k) => k.ending(Rc::new(end))?,
                None => Rc::new(end),
            };
            s.b.number_from(from);
            s.at_levels(levels, |s| s.scoped(a, &env, end, seed.clone()))
        };
        let mut paths = Vec::new();
        let preflight = self.trial(|s| {
            let collect = left(s, Cont::Collect)?;
            let bound = written_paths(&collect);
            if bound.is_none_or(|n| n > MAX_UNROLL) {
                return too_large(
                    "the paths of a composition's first action",
                    bound,
                    Some(a.id()),
                );
            }
            let ordered = action_raises(&collect) || s.b.last_effect() != from;
            Ok(ordered && !one_path(&collect))
        })?;
        if preflight {
            paths.push(left(self, Cont::Collect)?);
        }
        if outer {
            paths.push(left(self, Cont::Count)?);
        }
        let first = self.b.last_effect();
        if first != from && !paths.is_empty() && self.phase != EffectPhase::Successor {
            return unsupported(
                DeclineRule::EffectPlacement,
                "a composition whose first action has effects and more than one way",
            );
        }
        right.effects = (!paths.is_empty()).then(|| Cell::new(first));
        let right = Rc::new(right);
        paths.push(left(self, Cont::Compose(right.clone()))?);
        if let Some(effects) = &right.effects {
            assert_eq!(
                self.b.number_from(effects.get()),
                first,
                "every walk of a left action writes the same effects"
            );
        }
        // the states of this one went to the walk around it at the end of its own
        self.collects(Met::Unknown);
        Ok(choose(paths))
    }

    fn act_case(
        &mut self,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
        e: &'a Expr,
    ) -> A {
        let Some(((p, x), rest)) = arms.split_first() else {
            return match other {
                Some(o) => self.act(o, env, k, st),
                None => self.no_case(e),
            };
        };
        let c = self.truth(p, env, &st, "a CASE guard")?;
        self.split(
            c,
            |s| s.act(x, env, k.clone(), st.clone()),
            |s| s.act_case(rest, other, env, k.clone(), st.clone(), e),
        )
    }

    /// The rest of the path, run only where `ok` holds
    fn guarded(&mut self, ok: CoreVal, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        match static_bool(&ok) {
            Some(true) => self.next_conj(k, st),
            Some(false) => Ok(Action::Disabled),
            None => {
                let then = self.branch(|s| s.next_conj(k, st))?;
                Ok(Action::If {
                    cond: ok,
                    then: Box::new(then),
                    els: Box::new(Action::Disabled),
                })
            }
        }
    }

    /// Init and Next use an already evaluated argument as a single Boolean.
    /// A fresh argument still contributes every successful action alternative
    fn argument_action(
        &mut self,
        arg: LazyArgument<'a>,
        at: Env<'a>,
        slot: LocalSlot,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        if st.mode == Mode::Witness || !arg.needs_value(self) {
            return self.act(arg.expr, &arg.env, k, st);
        }
        // the formula requires a Boolean even when the first use accepted any value
        let frame = at.and_then(|f| f.id());
        let effects = self.effects_of(arg.expr, &arg.env);
        let Some(result) = frame.and_then(|frame| {
            self.cached_local(frame, slot.idx, &st, Demand::Value)
                .or_else(|| match effects.any() {
                    true => self.kept_name((frame, slot.idx), &st),
                    false => None,
                })
        }) else {
            let alike = !effects.any()
                || frame.is_some_and(|f| self.reads_as_before((f, slot.idx), effects, &st));
            if alike && self.repeatable_guard(arg.expr, &arg.env, &st)? {
                return self.guard_value(arg.expr, &arg.env, k, st);
            }
            return LazyArgument::uncertain();
        };
        let ok = self.boolean(result.value, "an action", Some(arg.expr.id()))?;
        self.guarded(ok, k, st)
    }

    /// An action that is a value: its Boolean guards the rest of the path
    fn guard_value(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        let v = self.truth(e, env, &st, "an action")?;
        self.guarded(v, k, st)
    }

    /// The body of `c` applied to `args` walked as an action
    fn act_call(
        &mut self,
        c: &Callable<'a>,
        args: &'a [Expr],
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        let at = st.clone();
        self.called(c, args, env, &at, |s, body, env| s.act(body, env, k, st))
    }

    fn binding(&self, given: Given, rhs: &'a Expr, env: &Env<'a>, st: &St<'a>) -> Binding<'a> {
        if st.mode != Mode::Witness {
            return Binding::Stored;
        }
        let form =
            self.form_scope(st)
                .assignment(self.input, self.active_frozen(), given, rhs, env);
        let union = (matches!(given, Given::Value)
            && self.form(st, rhs, env) == SetClass::Lazy(LazyForm::Union))
        .then(|| WitnessUnion {
            source: Scoped {
                expr: rhs,
                env: env.clone(),
            },
            before: st.clone(),
            order: std::cell::Cell::new(UnionOrder::Fresh),
        });
        Binding::Witness(Rc::new(WitnessValue { form, union }))
    }

    pub(super) fn assign(
        &mut self,
        v: VarId,
        x: CoreVal,
        binding: &Binding<'a>,
        k: Rc<Cont<'a>>,
        mut st: St<'a>,
    ) -> A {
        st.primed[v.index()] = Some(binding.bind(x, self.frames.loops));
        self.next_conj(k, st)
    }

    /// `x' \in S` for an unassigned `x'`: one alternative per member of S's stream, or a loop
    /// over a set known only at run time
    fn assign_in(
        &mut self,
        v: VarId,
        s: Stream<'a>,
        binding: &Binding<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        match s {
            Stream::Concat(parts) => {
                let [first, second] = *parts;
                let a = self.region(|sp| sp.assign_in(v, first, binding, k.clone(), st.clone()))?;
                if raises(&a) {
                    return Ok(a);
                }
                let b = self.region(|sp| sp.assign_in(v, second, binding, k, st))?;
                Ok(choose(vec![a, b]))
            }
            Stream::Walked(Members::Static(ms)) if self.runs_init(&st) => {
                self.each_listed(&ms, &|s, x| s.assign(v, x, binding, k.clone(), st.clone()))
            }
            Stream::Walked(Members::Static(ms)) => {
                if st.mode == Mode::Init
                    && matches!(binding, Binding::Stored)
                    && match self.init_expansion {
                        InitExpansion::UnrollOnly => false,
                        InitExpansion::ShareStored => ms.len() > 1 && !k.mentions(self, v)?,
                        InitExpansion::Standard | InitExpansion::CanShare => ms.len() > LOOPED,
                    }
                    && let Some(each) = self.init_trial(|s| s.assign_each(v, &ms, &k, &st))?
                {
                    return Ok(each);
                }
                if ms.len() > MAX_UNROLL {
                    return too_large("an assignment's members", Some(ms.len()), None);
                }
                let mut alts = Vec::with_capacity(ms.len());
                let can_loop = st.mode == Mode::Init && (2..=LOOPED).contains(&ms.len());
                for m in ms {
                    let branch = self.region(|sp| {
                        sp.assign(v, CoreVal::Static(m), binding, k.clone(), st.clone())
                    });
                    if can_loop
                        && self.init_expansion == InitExpansion::Standard
                        && let Err(Halt::Decline(d)) = &branch
                        && d.ran_out()
                        && !k.mentions(self, v)?
                    {
                        self.init_expansion = InitExpansion::CanShare;
                    }
                    alts.push(branch?);
                }
                Ok(choose(alts))
            }
            Stream::Walked(Members::Dynamic(set)) => {
                self.assign_looped(set, |s, x| s.assign(v, x, binding, k, st))
            }
            Stream::Walked(Members::Apart(set)) => self.each(&set, None, &|s, x| {
                s.assign(v, x, binding, k.clone(), st.clone())
            }),
            Stream::Tested(ms, tests) => self.assign_kept(v, ms, &tests, binding, k, st),
        }
    }

    /// `x' \in S` for the members of a lazy S that pass `tests`. Each member's path runs them
    /// in turn, so the paths before it have run by then, and none follows one that fails
    fn assign_kept(
        &mut self,
        v: VarId,
        ms: Members<'a>,
        tests: &[Test<'a>],
        binding: &Binding<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        match ms {
            Members::Static(ms) if self.runs_init(&st) && ms.len() > self.unroll => self
                .each_listed(&ms, &|s, x| {
                    s.assign_passing(v, x, tests, binding, k.clone(), st.clone())
                }),
            Members::Apart(set) => self.each(&set, None, &|s, x| {
                s.assign_passing(v, x, tests, binding, k.clone(), st.clone())
            }),
            Members::Static(ms) => {
                let mut alts = Vec::new();
                for m in ms {
                    let a = self.region(|s| {
                        let x = CoreVal::Static(m);
                        s.assign_passing(v, x, tests, binding, k.clone(), st.clone())
                    })?;
                    if matches!(a, Action::Disabled) {
                        continue;
                    }
                    let last = raises(&a);
                    alts.push(a);
                    if last {
                        break;
                    }
                    if alts.len() > MAX_UNROLL {
                        return too_large("an assignment's members", Some(alts.len()), None);
                    }
                }
                Ok(choose(alts))
            }
            Members::Dynamic(set) => {
                self.assign_looped(set, |s, x| s.assign_passing(v, x, tests, binding, k, st))
            }
        }
    }

    /// A loop that takes the path `assign` gives each member of `set`
    fn assign_looped(&mut self, set: CoreVal, assign: impl FnOnce(&mut Self, CoreVal) -> A) -> A {
        let (bound, x) = self.bound(Domain::Set(set));
        self.b.varies_in(bound.elem, self.frames.loops);
        let body = self.looped(|s| s.region(|s| assign(s, x)))?;
        Ok(Action::ForEach {
            plan: LoopPlan::Enumerate(IterPlan {
                bounds: vec![bound],
            }),
            body: Box::new(body),
        })
    }

    /// Gives `v` the value `x` where `x` passes `tests`, each run only while none before it
    /// refused
    fn assign_passing(
        &mut self,
        v: VarId,
        x: CoreVal,
        tests: &[Test<'a>],
        binding: &Binding<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        let Some((test, rest)) = tests.split_first() else {
            return self.assign(v, x, binding, k, st);
        };
        let kept = self.keeps(x.clone(), test, &st)?;
        match static_bool(&kept) {
            Some(true) => self.assign_passing(v, x, rest, binding, k, st),
            Some(false) => Ok(Action::Disabled),
            None => {
                let passes = self.branch(|s| s.assign_passing(v, x, rest, binding, k, st))?;
                Ok(Action::If {
                    cond: kept,
                    then: Box::new(passes),
                    els: Box::new(Action::Disabled),
                })
            }
        }
    }

    /// The initial states that give `v` each of `ms`, as one region the walk of Init runs per
    /// member. None where the rest of Init does more with the member than store it, which only
    /// a region written for each member can
    fn assign_each(
        &mut self,
        v: VarId,
        ms: &[CanonValue],
        k: &Rc<Cont<'a>>,
        st: &St<'a>,
    ) -> R<Option<Action>> {
        let Ok(set) = self.tree.set(ms.to_vec()) else {
            return Ok(None);
        };
        // the walk visits the set in its own order, which has to be the stream's
        if super::members(&set).as_deref() != Some(ms) {
            return Ok(None);
        }
        let set = CoreVal::Static(set);
        let sort = sorts::elem(&sorts::of(&set));
        let elem = self.b.fresh_temp(sort.clone());
        let x = CoreVal::Dynamic(elem, sort.clone());
        let body = self.region(|s| s.assign(v, x, &Binding::Stored, k.clone(), st.clone()))?;
        let mut plain = true;
        each_action_stmt(&body, &mut |_| plain = false);
        if !plain {
            return Ok(None);
        }
        Ok(Some(Action::ForEach {
            plan: LoopPlan::Enumerate(IterPlan {
                bounds: vec![PlanBound {
                    elem,
                    sort,
                    domain: Domain::Set(set),
                }],
            }),
            body: Box::new(body),
        }))
    }

    /// `\E` in an action: each context of the bounds walks the body in TLC's order, its
    /// tuple bounds bound only as it is reached
    fn exists(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
        e: &'a Expr,
    ) -> A {
        let id = Some(e.id());
        let domains = if st.mode.action() {
            self.bind_domains(binds, env, &st, id)?
        } else if self.runs_init(&st) {
            match self.attempt(|s| s.bind_domains(binds, env, &st, id)) {
                Err(Halt::Decline(whole)) => {
                    let walked = self.attempt(|s| {
                        s.each_context(binds, env, &st, id, &|s, members| {
                            let benv = s.bind_members(binds, members, env, id)?;
                            s.act(body, &benv, k.clone(), st.clone())
                        })
                    });
                    return match walked {
                        Err(Halt::Decline(_)) => Err(Halt::Decline(whole)),
                        walked => walked,
                    };
                }
                domains => domains?,
            }
        } else {
            // Init runs over listed members alone
            let sets = self.listed_sets(binds, env, &st, id)?;
            sets.into_iter().map(Domain::Set).collect()
        };
        let statics = if self.loops_over_sets(&st) {
            self.unrolled(&domains)
        } else {
            static_domains(&domains)
        };
        match statics {
            Some(statics) => {
                let contexts = self.contexts(&statics)?;
                let mut alts = Vec::with_capacity(contexts.len());
                for ctx in contexts {
                    alts.push(self.region(|s| {
                        let benv = s.bind_context(binds, &ctx, env, id)?;
                        s.act(body, &benv, k.clone(), st.clone())
                    })?);
                }
                Ok(choose(alts))
            }
            None if let ([bind], [Domain::Set(set)]) = (binds, domains.as_slice())
                && !bind.tuple
                && let Some(members) = self.narrowed_members(set) =>
            {
                let mut alts = Vec::with_capacity(members.len());
                for x in members.iter() {
                    alts.push(self.region(|s| {
                        let present = s.contains(CoreVal::Static(x.clone()), set.clone(), id)?;
                        let benv = s.bind_context(binds, std::slice::from_ref(x), env, id)?;
                        let body = Rc::new(Cont::Then(body, benv, k.clone()));
                        s.guarded(present, body, st.clone())
                    })?);
                }
                Ok(choose(alts))
            }
            None => {
                let (plan, members) = self.plan(domains);
                let body = self.looped(|s| {
                    s.region(|s| {
                        let benv = s.bind_members(binds, members, env, id)?;
                        s.act(body, &benv, k, st)
                    })
                })?;
                Ok(Action::ForEach {
                    plan: LoopPlan::Enumerate(plan),
                    body: Box::new(body),
                })
            }
        }
    }

    /// `\A` in an action: TLC enumerates every context, binding its tuples, then walks the
    /// first and conses the others onto the conjuncts left, so they run last to second
    fn forall(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
        e: &'a Expr,
    ) -> A {
        let id = Some(e.id());
        let domains = if self.loops_over_sets(&st) {
            self.bind_domains(binds, env, &st, id)?
        } else {
            // Init runs over listed members alone
            (self.listed_sets(binds, env, &st, id)?.into_iter())
                .map(Domain::Set)
                .collect()
        };
        let Some(statics) = static_domains(&domains) else {
            if let ([bind], [Domain::Interval { lo, hi }]) = (binds, domains.as_slice())
                && !bind.tuple
                && let (Some(first), Some(last)) = (static_int(lo), static_int(hi))
                && first < last
            {
                // Walk the first member as an action so each path carries its assignments
                // into the tail and then into the rest of the original continuation.
                let benv = self.bind_context(binds, &[self.tree.int(first)], env, id)?;
                let tail = Rc::new(Cont::ForallTail {
                    binds,
                    body,
                    env: env.clone(),
                    first,
                    last,
                    site: e.id(),
                    next: k,
                });
                return self.act(body, &benv, tail, st);
            }
            let domains = self.forall_domains((binds, body), env, domains, id)?;
            return self.forall_loop((binds, domains), body, env, k, st, id);
        };
        let contexts = self.contexts(&statics)?;
        let mut envs = Vec::with_capacity(contexts.len());
        for ctx in &contexts {
            envs.push(self.bind_context(binds, ctx, env, id)?);
        }
        let Some((first, rest)) = envs.split_first() else {
            return self.next_conj(k, st);
        };
        if self.intermediate.is_none()
            && let Some(factors) = self.guard_factors(body, first, rest, &st)?
        {
            if !k.generates() {
                return unsupported(
                    DeclineRule::IncompatibleRegisterForm,
                    "a guard product in a path-counting test",
                );
            }
            // share the continuation instead of cloning it once per combination. Keep
            // the factors separate so the slot walk owns packed multiplicity and overflow
            let mut action = self.looped(|s| s.region(|s| s.next_conj(k, st)))?;
            for n in factors.into_iter().rev() {
                let ordinals = (0..n).map(|i| self.tree.int(i)).collect();
                let set = self.op(self.tree.set(ordinals), id)?;
                let (plan, _) = self.plan(vec![Domain::Set(CoreVal::Static(set))]);
                action = Action::ForEach {
                    plan: LoopPlan::FactoredGuard(plan),
                    body: Box::new(action),
                };
            }
            return Ok(action);
        }
        // consing the others in enumeration order leaves the last innermost-first
        let k = rest
            .iter()
            .fold(k, |k, benv| Rc::new(Cont::Then(body, benv.clone(), k)));
        let k = Rc::new(Cont::Then(body, first.clone(), k));
        self.next_conj(k, st)
    }

    /// `-1 - x`, which reverses the order of the integers
    fn complement(&mut self, x: CoreVal) -> CoreVal {
        if let Some(x) = static_int(&x) {
            return CoreVal::Static(self.tree.int(!x));
        }
        let minus_one = CoreVal::Static(self.tree.int(-1));
        self.bind(CoreExpr::Binary(CoreBinOp::Sub, minus_one, x), Sort::Int)
    }

    /// The domains of an action's `\A`, as an interval where `body` has effects and the only
    /// bound is over one: as written, or the domain of a sequence a state holds
    fn forall_domains(
        &mut self,
        (binds, body): (&'a [Bind], &'a Expr),
        env: &Env<'a>,
        domains: Vec<Domain>,
        id: Option<ExprId>,
    ) -> R<ForallDomains> {
        let ([bind], [domain]) = (binds, domains.as_slice()) else {
            return Ok(ForallDomains::Unordered(domains));
        };
        // only the order of effects shows, and the loop takes its bounds in any other
        if bind.tuple || !self.effects_under(body, 1, env).any() {
            return Ok(ForallDomains::Unordered(domains));
        }
        match domain {
            Domain::Interval { lo, hi } => Ok(ForallDomains::Interval {
                lo: lo.clone(),
                hi: hi.clone(),
            }),
            Domain::Set(set)
                if let ExprKind::Builtin(BuiltinId::Domain, args) = &bind.set.kind
                    && let [arg] = args.as_slice()
                    && let ExprKind::Var(v) = arg.kind
                    && matches!(self.var_sort(v), Sort::Seq(_)) =>
            {
                let lo = CoreVal::Static(self.tree.int(1));
                let hi = self.cardinality(set.clone(), id)?;
                Ok(ForallDomains::Interval { lo, hi })
            }
            Domain::Set(_) => Ok(ForallDomains::Unordered(domains)),
        }
    }

    /// A universal action loop tests members with the assignments already made. A single
    /// path per member can stop at the first false test. With multiple paths, count only
    /// where reordering the paths cannot change a reported error or effect.
    fn forall_loop(
        &mut self,
        (binds, domains): (&'a [Bind], ForallDomains),
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
        id: Option<ExprId>,
    ) -> A {
        if !self.loops_over_sets(&st) {
            return unsupported(
                DeclineRule::RuntimeOperand,
                "a universal action over a set known only at run time in Init",
            );
        }
        let (domains, order) = match domains {
            ForallDomains::Unordered(domains) => (domains, MemberOrder::Listed),
            ForallDomains::Interval { lo, hi } => {
                let (before, after) = (self.complement(hi), self.complement(lo.clone()));
                let order = MemberOrder::Rotated {
                    first: lo,
                    at: before.clone(),
                };
                let (lo, hi) = (before, after);
                (vec![Domain::Interval { lo, hi }], order)
            }
            ForallDomains::IntervalTail { first, last } => {
                // Complementing both endpoints reverses the interval. The first member
                // is already walked, and first < last ensures first + 1 fits.
                let lo = CoreVal::Static(self.tree.int(!last));
                let hi = CoreVal::Static(self.tree.int(!(first + 1)));
                (vec![Domain::Interval { lo, hi }], MemberOrder::Reversed)
            }
        };
        let assigned = |st: &St<'a>| st.primed.iter().flatten().count();
        let done = Rc::new(Cont::Passed(assigned(&st)));
        let passes = |s: &mut Self, mut members: Vec<CoreVal>| {
            match &order {
                MemberOrder::Listed => {}
                MemberOrder::Reversed => members[0] = s.complement(members[0].clone()),
                MemberOrder::Rotated { first, at } => {
                    let leads = s.eq(members[0].clone(), at.clone(), id)?;
                    let zero = CoreVal::Static(s.tree.int(0));
                    let last = CoreExpr::Binary(CoreBinOp::Sub, zero, members[0].clone());
                    members[0] = s.cond(
                        leads,
                        |_| Ok(first.clone()),
                        |s| Ok(s.bind(last, Sort::Int)),
                    )?;
                }
            }
            let benv = s.bind_members(binds, members, env, id)?;
            s.region(|s| s.act(body, &benv, done.clone(), st.clone()))
        };
        // one path for each member at most is a test, which stops at the first that fails
        let single = self.trial(|s| {
            let (_, members) = s.plan(domains.clone());
            s.looped(|s| passes(s, members)).map(|a| one_path(&a))
        })?;
        let ways = self.order_free(!matches!(order, MemberOrder::Listed) && single, id, |s| {
            let (plan, members) = s.plan(domains);
            if single {
                let acc = s.b.fresh_temp(Sort::Bool);
                let body = s.looped(|s| {
                    s.block(|s| {
                        let search = passes(s, members)?;
                        Ok(s.witness(Seek::Any, search))
                    })
                })?;
                s.b.push(Stmt::quantifier(acc, true, plan, body));
                return Ok(CoreVal::Dynamic(acc, Sort::Bool));
            }
            let one = CoreVal::Static(s.tree.int(1));
            s.fold_loop(one, FoldSource::Members(plan), id, |s, acc| {
                let zero = CoreVal::Static(s.tree.int(0));
                let none = s.eq(acc.clone(), zero.clone(), id)?;
                s.cond(
                    none,
                    |_| Ok(zero),
                    |s| {
                        let search = passes(s, members.clone())?;
                        let ways = s.witness(Seek::Count, search);
                        let few = CoreVal::Static(s.tree.int(MANY - 1));
                        for n in [&ways, &acc] {
                            let fits = s.compare(CoreBinOp::Le, n.clone(), few.clone(), id)?;
                            let what = "the ways a universal action holds";
                            s.trap_unless(fits, TrapReason::Capacity, what, id)?;
                        }
                        s.arith(CoreBinOp::Mul, acc, ways, id)
                    },
                )
            })
        })?;
        if single {
            return self.guarded(ways, k, st);
        }
        let lo = CoreVal::Static(self.tree.int(1));
        let (bound, _) = self.bound(Domain::Interval { lo, hi: ways });
        let body = self.looped(|s| s.region(|s| s.next_conj(k, st)))?;
        Ok(Action::ForEach {
            plan: LoopPlan::Enumerate(IterPlan {
                bounds: vec![bound],
            }),
            body: Box::new(body),
        })
    }

    /// The parts of `UNCHANGED x` in TLC's order (`Order::Enabled` while searching an `ENABLED`
    /// witness, `Order::Next` otherwise): each variable, and each other expression, which TLC
    /// compares with its primed value
    fn unchanged_parts(&mut self, x: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Unchanged<'a>> {
        let order = if st.mode == Mode::Witness {
            Order::Enabled
        } else {
            Order::Next
        };
        let named = self.effects_of(x, env).any() && !self.facts.effects.at(x.id()).any();
        if named {
            return unsupported(
                DeclineRule::EffectPlacement,
                "an UNCHANGED of a name with effects",
            );
        }
        let mut parts = Vec::new();
        let mut host = UnchangedHost {
            input: self.input,
            frames: &mut self.frames,
            assignment: if st.mode == Mode::Init {
                Assignment::Init
            } else {
                Assignment::Next {
                    slots: st.primed.len(),
                }
            },
        };
        match alias::unchanged_parts(&mut host, x, env.clone(), order, &mut parts) {
            Ok(()) => {}
            Err(UnchangedError::Depth) => {
                return unsupported(
                    DeclineRule::LoweringCapacityLimit,
                    "an UNCHANGED through a long chain of names",
                );
            }
            Err(UnchangedError::Host(never)) => match never {},
        }
        Ok(parts.into())
    }

    /// An ENABLED witness comparison reads its successor with TLC's Primed control.
    /// Missing assignments there raise TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE
    fn action_comparison(&mut self, x: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<CoreVal> {
        let changing = std::mem::replace(&mut self.changing, st.mode == Mode::Witness);
        let same = self.unchanged_value(x, env, st);
        self.changing = changing;
        same
    }

    /// The parts of an `UNCHANGED` from `at` on: a variable the path has not assigned gets its
    /// value, and any other part has to equal its own for TLC to look at the next
    fn unchanged(
        &mut self,
        parts: Unchanged<'a>,
        at: usize,
        e: &'a Expr,
        k: Rc<Cont<'a>>,
        mut st: St<'a>,
    ) -> A {
        if !st.mode.action() {
            return unsupported(
                DeclineRule::UnsupportedActionEntry,
                "UNCHANGED outside Next",
            );
        }
        for (i, part) in parts.iter().enumerate().skip(at) {
            let (slot, now) = match part {
                Part::Variable(v) if let Some(mid) = &self.intermediate => {
                    let now = mid.primed[v.index()].as_ref().map(|b| b.value.clone());
                    (*v, now.map_or_else(|| self.undefined(*v, None), Ok)?)
                }
                Part::Variable(v) => {
                    let sort = self.var_sort(*v);
                    let now = match self.fixed.get(v) {
                        Some(x) => CoreVal::Static(x.clone()),
                        None => self.bind(CoreExpr::ReadVar(*v), sort),
                    };
                    (*v, now)
                }
                Part::Apart(f, env) => (
                    VarId::from_index(f.slot as usize),
                    self.value(f.sub, env, &st)?,
                ),
                Part::Whole(x, env) => {
                    if self.intermediate.is_some() {
                        return unsupported(
                            DeclineRule::IntermediateState,
                            "UNCHANGED of an expression on an intermediate state",
                        );
                    }
                    let same = self.action_comparison(x, env, &st)?;
                    let k = Rc::new(Cont::Unchanged(parts.clone(), i + 1, e, k));
                    return self.guarded(same, k, st);
                }
            };
            match st.primed[slot.index()].clone() {
                None => {
                    let binding = match part {
                        Part::Variable(v) if st.mode == Mode::Witness => {
                            Binding::Witness(Rc::new(WitnessValue {
                                form: self.facts.forms.current(*v),
                                union: None,
                            }))
                        }
                        Part::Variable(_) => Binding::Stored,
                        Part::Apart(f, env) => self.binding(Given::Value, f.sub, env, &st),
                        Part::Whole(..) => unreachable!(),
                    };
                    st.primed[slot.index()] = Some(binding.bind(now, self.frames.loops));
                }
                // a variable assigned earlier on the path compares its value with the
                // current one
                Some(x) => {
                    let same = self.eq(x.observe()?.clone(), now, Some(e.id()))?;
                    let k = Rc::new(Cont::Unchanged(parts.clone(), i + 1, e, k));
                    return self.guarded(same, k, st);
                }
            }
        }
        self.next_conj(k, st)
    }

    /// The end of a path: an incomplete successor, or a complete one judged by CONSTRAINT and
    /// then ACTION_CONSTRAINT in order
    fn candidate(&mut self, st: St<'a>) -> A {
        self.charge(st.primed.len())?;
        // TLC sorts the sets of the state it makes here
        for given in st.primed.iter().flatten() {
            given.order.used();
        }
        if let Some(v) = st.primed.iter().position(Option::is_none) {
            let name = self.input.program.var_name(VarId::from_index(v)).to_owned();
            let site = match st.mode {
                // an incomplete row is an emission, not an error evaluating Init.
                // the initial packer cannot encode its missing values for replay
                Mode::Init => self.trap(
                    TrapReason::Unsupported,
                    format!("The variable {name} was not initialized by the initial predicate"),
                    None,
                ),
                Mode::Next
                | Mode::Witness
                | Mode::State
                | Mode::View
                | Mode::Candidate
                | Mode::Step
                | Mode::Primed
                | Mode::WitnessPrime
                | Mode::Atom
                | Mode::Edge
                | Mode::Post => self.site(
                    FaultCause::EvalError,
                    format!(
                        "Successor state is not completely specified by the next-state \
                         action: {name} is unassigned"
                    ),
                    None,
                ),
            };
            return Ok(Action::Generate(Generated::Incomplete {
                assigned: st.primed.into_iter().map(|a| a.map(|x| x.value)).collect(),
                site,
            }));
        }
<<<<<<< HEAD
        // TLC lists the variables in order to fingerprint the state, and stops at the first
        let unlisted = (st.primed.iter().flatten()).find_map(|x| match &x.facts {
            Binding::Unlisted(u) => Some(u.clone()),
            Binding::Stored | Binding::Witness(_) => None,
        });
        let end = match unlisted {
            Some(u) => {
                let message = u.message.to_string();
                Judge::Unlisted(self.site(FaultCause::EvalError, message, Some(u.at)))
            }
            None => Judge::Keep,
        };
||||||| 3e86a7b80
        let state: Vec<CoreVal> = st.primed.into_iter().flatten().map(|x| x.value).collect();
=======
        let judged = !self.runs_init(&st);
        let state: Vec<CoreVal> = st.primed.into_iter().flatten().map(|x| x.value).collect();
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        self.open();
        let (state, facts): (Vec<CoreVal>, Vec<Binding<'a>>) = (st.primed.into_iter().flatten())
            .enumerate()
            .map(|(i, x)| match x.facts {
                // the variable's own value keeps its place in a state that is never stored
                Binding::Unlisted(_) => {
                    let v = VarId::from_index(i);
                    let sort = self.var_sort(v);
                    (self.bind(CoreExpr::ReadVar(v), sort), x.facts)
                }
                Binding::Stored | Binding::Witness(_) => (x.value, Binding::Stored),
            })
            .unzip();
        // a register holds the value as the variable's stored form does
        let state: Vec<CoreVal> = (state.into_iter().enumerate())
            .map(|(i, v)| {
                let sort = self.var_sort(VarId::from_index(i));
                match self.has_arena() {
                    true => self.convert(v, &sort, None),
                    false => v,
                }
            })
            .collect();
        let stmts = self.close();
        let checks = &self.input.checks;
        let mut cs: Vec<(ActiveConstraint<'a>, FaultStage, Mode)> = if judged {
            self.constraints()
        } else {
            // the walk hands over each state as Init reaches it, and the run judges it then
            Vec::new()
        };
        let phase = match st.mode {
            Mode::Init => EffectPhase::InitCheck,
            Mode::Next
            | Mode::Witness
            | Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::WitnessPrime
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => {
                cs.extend(
                    checks
                        .action_constraints
                        .iter()
                        .map(|c| (*c, FaultStage::ActionConstraint, Mode::Step)),
                );
                EffectPhase::Successor
            }
        };
        let before = std::mem::replace(&mut self.phase, phase);
<<<<<<< HEAD
        let candidate = St {
            mode: st.mode,
            primed: (facts.iter().zip(&state))
                .map(|(facts, v)| Some(facts.bind(v.clone())))
                .collect(),
        };
        let judge = match &end {
            Judge::Unlisted(_) => self.checks_read_no_unlisted(&candidate),
            Judge::Constraint { .. }
            | Judge::Keep
            | Judge::Prune
            | Judge::Raise(_)
            | Judge::Do(..)
            | Judge::If { .. } => Ok(()),
        }
        .and_then(|()| self.judge(&cs, &candidate, &end));
||||||| 3e86a7b80
        let judge = self.judge(&cs, &state);
=======
        let intermediate = self.intermediate.take();
        let judge = self.at_levels(Some(ActionLevels::NEXT), |s| s.judge(&cs, &state));
        self.intermediate = intermediate;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        self.phase = before;
        let judge = judge?;
        Ok(prefix(
            stmts,
            Action::Generate(Generated::Complete { state, judge }),
        ))
    }

<<<<<<< HEAD
    /// The constraints `cs` on `candidate`, in order: a false one prunes it with no later one
    /// evaluated, and `end` follows where they all hold
    fn judge(
        &mut self,
        cs: &[(&'a Expr, FaultStage, Mode)],
        candidate: &St<'a>,
        end: &Judge,
||||||| 3e86a7b80
    /// The constraints `cs` on the candidate `state`, in order: a false one prunes it with no
    /// later one evaluated
    fn judge(&mut self, cs: &[(&'a Expr, FaultStage, Mode)], state: &[CoreVal]) -> R<Judge> {
=======
    /// The constraints `cs` on the candidate `state`, in order: a false one prunes it with no
    /// later one evaluated
    pub(super) fn judge(
        &mut self,
        cs: &[(ActiveConstraint<'a>, FaultStage, Mode)],
        state: &[CoreVal],
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    ) -> R<Judge> {
        let Some(((c, stage, mode), rest)) = cs.split_first() else {
            return Ok(end.clone());
        };
        let st = St {
            mode: *mode,
<<<<<<< HEAD
            primed: candidate.primed.clone(),
||||||| 3e86a7b80
            primed: state
                .iter()
                .cloned()
                .map(|v| Some(Binding::Stored.bind(v)))
                .collect(),
=======
            primed: state
                .iter()
                .cloned()
                .map(|v| Some(Binding::Stored.bind(v, 0)))
                .collect(),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        };
        let entries = self.entries;
        self.open();
        let before = std::mem::replace(&mut self.stage, *stage);
        // a path that stops belongs to the constraint's stage, so its site is made in it
        let held = match c.asks {
            ConstraintUse::Prunes | ConstraintUse::Tracks => {
                self.truth(c.expr, &None, &st, "a constraint")
            }
            ConstraintUse::Counts { place, predicate } => (self)
                .count_witness(place, predicate, &st)
                .map(|()| self.bool(true)),
        };
        let r = match held {
            Ok(v) => Ok(v),
            Err(h) => Err(self.closed(h)),
        };
        self.stage = before;
        let check_stmts = self.close();
        let guarded = stmts_may_raise(&check_stmts);
        // successful constant predicates disappear, so the residual tree cannot
        // recover a raising predicate's place by counting preceding checks
        let init_check = self.phase == EffectPhase::InitCheck && (guarded || r.is_err());
        let j = match r {
            Ok(v) => match static_bool(&v) {
                Some(true) if guarded => self.conditional(|s| s.judge(rest, candidate, end)),
                Some(true) => self.judge(rest, candidate, end),
                Some(false) => Ok(Judge::Prune),
                None => {
                    self.open();
                    let then = self.conditional(|s| s.judge(rest, candidate, end));
                    let stmts = self.close();
                    then.map(|then| Judge::If {
                        cond: v,
                        then: Box::new(judge_prefix(stmts, then)),
                        els: Box::new(Judge::Prune),
                    })
                }
            },
            Err(f) => f.map(Fails::judge),
        };
        self.entries = entries;
        let check = judge_prefix(check_stmts, j?);
        Ok(if init_check {
            Judge::Constraint {
                index: self.input.checks.constraints.len() - cs.len(),
                check: Box::new(check),
            }
        } else {
            check
        })
    }
}

/// Whether any statement in `stmts` can raise a fault, guarding later constraints
fn stmts_may_raise(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Check { .. } => true,
        Stmt::If { then, els, .. } => block_may_raise(then) || block_may_raise(els),
        Stmt::Fold { body, .. } => block_may_raise(body),
        Stmt::Witness { .. } => true,
        Stmt::Let { .. } | Stmt::Effect { .. } => false,
    })
}

fn block_may_raise(b: &super::Block) -> bool {
    stmts_may_raise(&b.stmts)
        || match &b.end {
            super::End::Yield(_) => false,
            super::End::Raise(_) => true,
            super::End::If { then, els, .. } => block_may_raise(then) || block_may_raise(els),
        }
}
