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

use crate::pipeline::DeclineRule;
use std::cell::Cell;
use std::collections::HashSet;
use std::rc::Rc;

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
    Bind, Expr, ExprId, ExprKind, FreshVar, LetGroup, LocalSlot, OpId, Ops, VarId,
};
use warpspec_sema::startup::{CompilerInput, StateAdmission};
use warpspec_value::canon::CanonValue;

use super::env::{
    Bound, Callable, Env, FrameAlloc, LazyArgument, NameId, Scoped, let_frame, lookup, push,
};
use super::join::Arrivals;
use super::sets::{BoundMember, BoundWalk, Stream, TupleWidth, Walked, stmts_pure};
use super::sites::Raising;
use super::undo::Trial;
use super::value::{Demand, operator, static_domains};
use super::{
    AssignedFrom, Before, Binding, Fails, Halt, InitExpansion, MAX_UNROLL, Mode, R, Repeating,
    SlotValue, SourceId, Spec, St, judge_prefix, prefix, sorts, static_bool, unsupported,
};
use crate::pipeline::core_ir::{
    Action, Bound as PlanBound, CoreBinOp, CoreVal, Domain, EffectPhase, FaultSite, FoldSource,
    Generated, IterPlan, Judge, Late, LoopPlan, MANY, Seek, Sort, Stmt, action_needs_runtime,
    action_raises, each_action_stmt,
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
pub(super) fn raises(a: &Action) -> bool {
    match a {
        Action::Raise(_) => true,
        Action::Do(_, next) => raises(next),
        Action::If { then, els, .. } => raises(then) && raises(els),
        Action::Choose(alts) => alts.last().is_some_and(raises),
        Action::Disabled | Action::Found | Action::Generate(_) | Action::ForEach { .. } => false,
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
    /// Walks the right action of a composition from the state the path reached, towards the
    /// successor the composition began with, then the conjuncts after it
    Compose(&'a Expr, Env<'a>, St<'a>, Rc<Cont<'a>>),
    /// Tests the right action of a composition on the step from the state the path reached
    /// to the successor of the step tested
    Test(&'a Expr, Env<'a>, St<'a>),
    /// The path is a witness of the ENABLED it searches
    Found,
    /// The end of the body of a universal action, which found this many variables assigned
    Passed(usize),
    /// The end of a branch of a conditional whose branches are being joined
    Arrive(Rc<Arrivals<'a>>),
    /// [`Self::Passed`] where what is asked is whether some path assigns another variable
    Assigned(usize, Rc<Cell<bool>>),
    Then(&'a Expr, Env<'a>, Rc<Cont<'a>>),
    /// The members of a universal action after the first, which the path has walked
    ForallTail {
        rest: Contexts<'a>,
        body: &'a Expr,
        env: Env<'a>,
        next: Rc<Cont<'a>>,
    },
    /// The part of `<<A>>_v` after A: v has another value in the successor, as far as the path
    /// has assigned it, than in the current state
    Changed(&'a Expr, Env<'a>, Rc<Cont<'a>>),
    /// The parts of an `UNCHANGED` from this one on, stated by the expression
    Unchanged(Unchanged<'a>, usize, &'a Expr, Rc<Cont<'a>>),
}

impl<'a> Cont<'a> {
    /// Where the path goes once no conjunct is left
    fn terminal(&self) -> &Self {
        let mut at = self;
        loop {
            match at {
                Self::Arrive(ends) => at = &ends.rest,
                Self::Then(_, _, rest)
                | Self::ForallTail { next: rest, .. }
                | Self::Changed(_, _, rest)
                | Self::Unchanged(_, _, _, rest) => at = rest,
                Self::Done
                | Self::Collect
                | Self::Count
                | Self::Compose(..)
                | Self::Test(..)
                | Self::Found
                | Self::Passed(_)
                | Self::Assigned(..) => return at,
            }
        }
    }

    /// The same conjuncts on the way to `end`. Tool.getNextStates passes those after a
    /// composition to the walks of both its actions
    fn ending(&self, end: Rc<Self>) -> R<Rc<Self>> {
        Ok(Rc::new(match self {
            Self::Then(e, env, rest) => Self::Then(e, env.clone(), rest.ending(end)?),
            Self::ForallTail {
                rest,
                body,
                env,
                next,
            } => Self::ForallTail {
                rest: rest.clone(),
                body,
                env: env.clone(),
                next: next.ending(end)?,
            },
            Self::Changed(v, env, rest) => Self::Changed(v, env.clone(), rest.ending(end)?),
            Self::Unchanged(parts, at, e, rest) => {
                Self::Unchanged(parts.clone(), *at, e, rest.ending(end)?)
            }
            Self::Arrive(ends) => {
                ends.needs_rest();
                return unsupported(
                    DeclineRule::IntermediateState,
                    "action composition in a branch that joins another",
                );
            }
            Self::Done | Self::Collect | Self::Count | Self::Compose(..) | Self::Test(..) => {
                return Ok(end);
            }
            // the conjuncts after a universal action are no part of the test of one member
            Self::Found | Self::Passed(_) | Self::Assigned(..) => {
                return unsupported(
                    DeclineRule::IntermediateState,
                    "action composition in a universal action loop",
                );
            }
        }))
    }

    /// A constraint runs at the end of the same continuation. Keep its inputs
    /// static too, so it can fold before trying to loop over other bindings
    fn mentions(&self, spec: &Spec<'a>, v: VarId) -> R<bool> {
        let mut pending: Vec<_> = spec
            .input
            .checks
            .constraints
            .iter()
            .map(|c| c.expr)
            .collect();
        let mut rest = self;
        while let Self::Then(e, _, next) = rest {
            pending.push(*e);
            rest = next;
        }
        mentions(spec, pending, v)
    }

    /// Whether a path that goes on with it has nothing left to walk but its end, which is as
    /// short as a test of whether it got there
    pub(super) fn short(&self) -> bool {
        match self {
            Self::Done
            | Self::Collect
            | Self::Count
            | Self::Found
            | Self::Passed(_)
            | Self::Assigned(..)
            | Self::Arrive(_) => true,
            Self::Compose(..)
            | Self::Test(..)
            | Self::Then(..)
            | Self::ForallTail { .. }
            | Self::Changed(..)
            | Self::Unchanged(..) => false,
        }
    }

    /// Guard trials and quantified tests end in Found even within Next
    fn generates(&self) -> bool {
        !matches!(
            self.terminal(),
            Self::Found | Self::Passed(_) | Self::Assigned(..)
        )
    }
}

type Unchanged<'a> = Rc<[Part<'a, Env<'a>>]>;

/// The contexts of a universal action, without the first where the path has walked it
#[derive(Clone)]
pub(super) struct Contexts<'a> {
    binds: &'a [Bind],
    domains: Vec<BoundWalk>,
    walked: Option<Vec<BoundMember>>,
    id: Option<ExprId>,
}

/// What the body of a universal action does in one of its contexts
struct Survey {
    /// It is a test, with one path at most
    single: bool,
    /// Which context comes first may show
    ordered: bool,
    /// It may assign a variable the path has not assigned
    assigns: bool,
}

// UNCHANGED retains the frames of expressions compared later, so allocate
// tracked frames here. Assignment targets only need the shared shape walk.
struct UnchangedHost<'a, 'f> {
    loops: u32,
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
        arities: &[u32],
        args: &'a [Expr],
        caller: &Self::Frames,
    ) -> Result<Self::Frames, Self::Error> {
        let slots = (arities.iter().zip(args))
            .map(|(&arity, a)| {
                if arity > 0
                    && let Some(op) = operator(a, caller)
                {
                    return Bound::Op(op);
                }
                Bound::Lazy(LazyArgument::new(a, caller, self.loops))
            })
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

    /// The search for a witness of `ENABLED act`, or `ENABLED <<act>>_sub`, from the state
    /// `before`, as `Tool.enabled` walks it: the alternatives in order, still enumerated after
    /// the last assignment
    pub(super) fn witnesses(
        &mut self,
        act: &'a Expr,
        sub: Option<&'a Expr>,
        env: &Env<'a>,
        before: Before<'a>,
    ) -> A {
        let found = Rc::new(Cont::Found);
        let k = match sub {
            Some(v) => Rc::new(Cont::Changed(v, env.clone(), found)),
            None => found,
        };
        let st = St {
            before,
            ..St::new(
                Mode::Witness,
                vec![None; self.vars() + self.input.program.fresh.len()],
            )
        };
        let changing = std::mem::replace(&mut self.changing, false);
        let primed_reads = std::mem::take(&mut self.primed_reads);
        let search = self.region(|s| s.act(act, env, k, st));
        self.primed_reads = primed_reads;
        self.changing = changing;
        search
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

    pub(super) fn next_conj(&mut self, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        match &*k {
            Cont::Done => self.candidate(st),
            Cont::Collect => Ok(Action::Disabled),
            Cont::Count => Ok(Action::Generate(Generated::Intermediate)),
            Cont::Compose(right, env, output, rest) => {
                let st = self.resume_from(st, output)?;
                self.scoped(right, env, rest.clone(), st)
            }
            Cont::Test(right, env, output) => {
                let st = self.resume_from(st, output)?;
                self.region(|s| {
                    let holds = s.truth(right, env, &st, "an action")?;
                    s.guarded(holds, Rc::new(Cont::Found), st)
                })
            }
            Cont::Found => Ok(Action::Found),
            Cont::Arrive(ends) => Ok(ends.arrive(st)),
            Cont::Passed(n) => match st.primed.iter().flatten().count() == *n {
                true => Ok(Action::Found),
                false => unsupported(
                    DeclineRule::IntermediateState,
                    "a new assignment inside a universal action loop",
                ),
            },
            Cont::Assigned(n, more) => {
                more.set(more.get() || st.primed.iter().flatten().count() != *n);
                Ok(Action::Found)
            }
            Cont::Changed(v, env, rest) => {
                let same = self.action_comparison(v, env, &st)?;
                let changed = self.not(same);
                self.guarded(changed, rest.clone(), st)
            }
            Cont::Then(e, env, rest) => {
                let st = St {
                    entered: false,
                    ..st
                };
                self.act(e, env, rest.clone(), st)
            }
            Cont::ForallTail {
                rest,
                body,
                env,
                next,
            } => self.forall_test(rest, body, env, next.clone(), st),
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
            Mode::Collect if st.entered => Walk::Next(AfterAssigned::Walk),
            Mode::Next | Mode::Collect => Walk::Next(self.input.config.after_assigned),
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
        if let Some(holds) = self.guard_test(e, env, &k, &st)? {
            return self.guarded(holds, k, st);
        }
        self.act_form(e, env, k, st)
    }

    /// The walk of a form that is no application, whose guards no state settles together
    fn act_form(&mut self, e: &'a Expr, env: &Env<'a>, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        let id = Some(e.id());
        match &e.kind {
            ExprKind::And(xs) => {
                let later = |xs: &'a [Expr], k| {
                    let conjuncts = xs.iter().rev();
                    conjuncts.fold(k, |k, x| Rc::new(Cont::Then(x, env.clone(), k)))
                };
                match xs.split_first() {
                    Some((first, rest)) if st.entered => self.act(first, env, later(rest, k), st),
                    _ => self.next_conj(later(xs, k), st),
                }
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
                    self.no_let_effects(def)?;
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
                self.cdot_enabled(id)?;
                let first = self.b.sites().len();
                let next = st.mode == Mode::Next;
                let action = self.compose([a, b], env, k, st)?;
                // the worker sees only an error that leaves a composition of Next itself
                if next {
                    self.b.composed_since(first);
                }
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
                self.no_let_effects(def)?;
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
        self.either(
            (c, then.id()),
            |s, k, st| s.act(then, env, k, st),
            |s, k, st| match els {
                Some(els) => s.act(els, env, k, st),
                None => s.next_conj(k, st),
            },
            k,
            st,
        )
    }

    /// Walks `then` where `c` holds and `els` elsewhere. `site` names the conditional
    fn either(
        &mut self,
        (c, site): (CoreVal, ExprId),
        then: impl Fn(&mut Self, Rc<Cont<'a>>, St<'a>) -> A,
        els: impl Fn(&mut Self, Rc<Cont<'a>>, St<'a>) -> A,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        match static_bool(&c) {
            Some(true) => then(self, k, st),
            Some(false) => els(self, k, st),
            None => self.branches(c, site, &k, &st, then, els),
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
            Some(v) if st.primed[v.index()].is_none() => {
                if let Some(shared) = self.handed_on(rhs, env, &st)? {
                    let mut st = st;
                    st.primed[v.index()] = Some(shared);
                    return self.next_conj(k, st);
                }
                let x = self.assigned_value(rhs, env, &st)?;
                let binding = self.value_binding(&x, rhs, env, &st);
                self.assign(v, x, &binding, k, st)
            }
            Some(_) | None => self.guard_value(e, env, k, st),
        }
    }

    /// What `rhs` holds where it names a variable the path gave a set that may repeat members:
    /// TLC hands that set on, so whatever builds it for one of the two builds it for both
    fn handed_on(
        &self,
        rhs: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Option<super::Assignment<'a>>> {
        let Some(v) = self.target(rhs, env, st)? else {
            return Ok(None);
        };
        let given = st.primed[v.index()].as_ref();
        Ok(given.filter(|x| x.facts.repeats.is_some()).cloned())
    }

    /// What `x' = rhs` leaves in `x'`. TLC evaluates `rhs` and builds its sets only once it
    /// fingerprints the successor, so where building can fail the path goes on without the value
    fn assigned_value(&mut self, rhs: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<SlotValue> {
        if !matches!(st.mode, Mode::Init | Mode::Next)
            || self.facts.effects.at(rhs.id()).any()
            || self.computed(st, rhs, env)
        {
            return self.value(rhs, env, st).map(SlotValue::Built);
        }
        let evaluated = self.trial(|s| s.stops(|s| s.value_by(rhs, env, st, Demand::Evaluated)));
        let evaluated = match evaluated? {
            Some(stops) => stops,
            None => return self.value(rhs, env, st).map(SlotValue::Built),
        };
        let built = self.probe(|s| {
            let first = s.b.sites().len();
            let v = s.value(rhs, env, st)?;
            let as_evaluated = s.b.sites()[first..].iter().all(|site| {
                (evaluated.iter())
                    .any(|e| (&e.cause, &e.label, e.expr) == (&site.cause, &site.label, site.expr))
            });
            Ok(match as_evaluated {
                true => Trial::Kept(Some(v)),
                false => Trial::Proof(None),
            })
        });
        match built {
            Ok(Some(v)) => return Ok(SlotValue::Built(v)),
            Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => {}
            Err(h @ Halt::Halted(_)) => return Err(h),
        }
        self.value_by(rhs, env, st, Demand::Evaluated)?;
        self.sources.push(Rc::new(AssignedFrom {
            value: Scoped {
                expr: rhs,
                env: env.clone(),
            },
            before: st.clone(),
        }));
        Ok(SlotValue::Unbuilt(SourceId(self.sources.len() - 1)))
    }

    /// The faults and traps `f` can stop at, none where it always stops
    fn stops<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<Option<Vec<FaultSite>>> {
        let first = self.b.sites().len();
        match f(self) {
            Ok(_) => Ok(Some(self.b.sites()[first..].to_vec())),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            Err(h @ Halt::Halted(_)) => Err(h),
        }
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
                let set = Walked::new(set, env, &st);
                self.assign_from(v, set, k, st)
            }
            Some(_) | None => self.guard_value(e, env, k, st),
        }
    }

    /// Gives `v` each member of `set`. Where the set may repeat members, TLC walks the one an IF
    /// or a CASE chooses as it is written
    fn assign_from(&mut self, v: VarId, set: Walked<'a>, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        if !self.enumerates_distinct(&set.st, set.expr, &set.env) {
            let written = self.walked_set(&set)?;
            match &written.expr.kind {
                ExprKind::If(c, a, b) => {
                    let c = self.truth(c, &written.env, &written.st, "an IF condition")?;
                    let arm = |x| {
                        let set = written.part(x);
                        move |s: &mut Self, k, st| s.assign_from(v, set.clone(), k, st)
                    };
                    return self.either((c, a.id()), arm(a), arm(b), k, st);
                }
                ExprKind::Case(arms, other) => {
                    return self.assign_case(v, arms, other.as_deref(), &written, k, st);
                }
                ExprKind::Call(_, args) if !args.is_empty() => {
                    if let Application::Operator(OperatorCall::Global(op, args)) =
                        application(self.input, written.expr, Entry::Value)?
                    {
                        let Walked { env, st: at, .. } = &written;
                        return self.called(
                            &Callable::Global(op),
                            args,
                            env,
                            at,
                            |s, body, env| s.assign_from(v, Walked::new(body, env, at), k, st),
                        );
                    }
                }
                _ => {}
            }
        }
        let members = self.stream(set.expr, &set.env, &set.st)?;
        let binding = self.binding(Given::Part, set.expr, &set.env, &set.st);
        self.assign_in(v, members, &binding, k, st)
    }

    fn assign_case(
        &mut self,
        v: VarId,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
        case: &Walked<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        let Some(((p, x), rest)) = arms.split_first() else {
            return match other {
                Some(o) => self.assign_from(v, case.part(o), k, st),
                None => self.no_case(case.expr),
            };
        };
        let c = self.truth(p, &case.env, &case.st, "a CASE guard")?;
        self.either(
            (c, x.id()),
            |s, k, st| s.assign_from(v, case.part(x), k, st),
            |s, k, st| s.assign_case(v, rest, other, case, k, st),
            k,
            st,
        )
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
            Mode::Next | Mode::Collect | Mode::Witness => Assignment::Next {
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

    /// `A \cdot B` walked as an action from `st`, then the conjuncts of `k`, as
    /// `Tool.getNextStates` and `Tool.enabled` do. A starts towards a copy of the state the step
    /// starts from in which the variables the path has assigned hold their values there. B goes
    /// from each state A reaches towards the successor of `st`
    fn compose(&mut self, [a, b]: [&'a Expr; 2], env: &Env<'a>, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        // an ENABLED's witness holds the variables of its instances past the state's own
        let primed = (0..st.primed.len())
            .map(|i| match &st.primed[i] {
                Some(_) => self.carried(VarId::from_index(i), &st),
                None => None,
            })
            .collect::<Vec<_>>();
        let mode = match st.mode {
            Mode::Next => Mode::Next,
            Mode::Collect | Mode::Witness => Mode::Collect,
            Mode::Init
            | Mode::State
            | Mode::View
            | Mode::Candidate
            | Mode::Step
            | Mode::Primed
            | Mode::WitnessPrime
            | Mode::Atom
            | Mode::Edge
            | Mode::Post => {
                return unsupported(
                    DeclineRule::IntermediateState,
                    "composition outside a successor walk",
                );
            }
        };
        let seed = St {
            entered: mode == Mode::Collect && primed.iter().all(Option::is_some),
            before: st.before.clone(),
            ..St::new(mode, primed)
        };
        // TLC counts the states of a composition the worker meets, and hands the one inside it
        // another functor
        let counted = matches!(k.terminal(), Cont::Done) && matches!(st.before, Before::Stored);
        let searching = st.mode == Mode::Witness;
        let second = Cont::Compose(b, env.clone(), st, k.clone());
        self.composed(a, env, seed, counted, second, |end| match searching {
            // Tool.enabled leaves the conjuncts after the composition to B
            true => Ok(end),
            false => k.ending(end),
        })
    }

    /// TLC's error for a composition it was not started to evaluate
    fn cdot_enabled(&mut self, id: Option<ExprId>) -> R<()> {
        match self.input.jvm.cdot_disabled() {
            Some(why) => self.fail(FaultCause::EvalError, why, id),
            None => Ok(()),
        }
    }

    /// Whether `A \cdot B` holds of the step `st`, as `Tool.eval` tests it: A is walked towards
    /// a state with no variable assigned, and B is a Boolean on each step it leaves
    pub(super) fn composed_value(
        &mut self,
        [a, b]: [&'a Expr; 2],
        env: &Env<'a>,
        st: &St<'_>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.cdot_enabled(id)?;
        let seed = St {
            before: st.before.detached(),
            ..St::new(Mode::Collect, vec![None; self.vars()])
        };
        let second = Cont::Test(b, env.clone(), st.detached());
        let search = self.region(|s| s.composed(a, env, seed, false, second, Ok))?;
        Ok(self.witness(Seek::Any, search))
    }

    /// The first action of a composition walked from `seed`, going on from each state it
    /// reaches with `second`. TLC keeps those states in a vector before it looks at the first,
    /// so an error in any path of `a` comes before all that `second` does. The walk is repeated
    /// in the same order instead
    fn composed(
        &mut self,
        a: &'a Expr,
        env: &Env<'a>,
        seed: St<'a>,
        counted: bool,
        second: Cont<'a>,
        ending: impl Fn(Rc<Cont<'a>>) -> R<Rc<Cont<'a>>>,
    ) -> A {
        let first = |s: &mut Self, end| s.scoped(a, env, ending(Rc::new(end))?, seed.clone());
        let mut walks = Vec::new();
        let preflight = self.trial(|s| {
            let collect = first(s, Cont::Collect)?;
            Ok(action_raises(&collect) && !one_path(&collect))
        })?;
        if preflight {
            walks.push(first(self, Cont::Collect)?);
        }
        if counted {
            walks.push(first(self, Cont::Count)?);
        }
        walks.push(first(self, second)?);
        Ok(choose(walks))
    }

    /// The step `output` starting instead from the state the path `walked` assigned
    fn resume_from(&mut self, walked: St<'a>, output: &St<'a>) -> R<St<'a>> {
        if (walked.primed.iter().flatten()).any(|x| x.held.built().is_none()) {
            return unsupported(
                DeclineRule::IntermediateState,
                "an intermediate state holding a set TLC has not built",
            );
        }
        Ok(St {
            before: Before::Walked {
                id: self.frames.next(),
                state: walked.primed.into(),
            },
            ..output.clone()
        })
    }

    /// The value `v` has in the state `st` starts from, as an assignment of its successor.
    /// None where the first action of a composition left it unassigned
    fn carried(&mut self, v: VarId, st: &St<'a>) -> Option<super::Assignment<'a>> {
        if let Before::Walked { state, .. } = &st.before {
            return state[v.index()].clone();
        }
        if v.index() >= self.vars() {
            return None;
        }
        let now = match self.fixed.get(&v) {
            Some(x) => CoreVal::Static(x.clone()),
            None => self.read_state(v, st),
        };
        let binding = match st.mode.keeps_forms() {
            true => Binding::witness(self.facts.forms.current(v)),
            false => Binding::default(),
        };
        Some(binding.bind(now))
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
        self.either(
            (c, x.id()),
            |s, k, st| s.act(x, env, k, st),
            |s, k, st| s.act_case(rest, other, env, k, st, e),
            k,
            st,
        )
    }

    /// The rest of the path, run only where `ok` holds
    fn guarded(&mut self, ok: CoreVal, k: Rc<Cont<'a>>, st: St<'a>) -> A {
        self.guarded_by(ok, |s| s.next_conj(k, st))
    }

    /// `rest`, run only where `ok` holds
    pub(super) fn guarded_by(&mut self, ok: CoreVal, rest: impl FnOnce(&mut Self) -> A) -> A {
        match static_bool(&ok) {
            Some(true) => rest(self),
            Some(false) => Ok(Action::Disabled),
            None => {
                let then = self.branch(rest)?;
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
        let Some(result) = at
            .and_then(|f| f.id())
            .and_then(|frame| self.cached_name(NameId::Local(frame, slot.idx), &st, Demand::Value))
        else {
            if self.repeatable_guard(arg.expr, &arg.env, &st)? {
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
        let form = st.mode.keeps_forms().then(|| {
            let scope = self.form_scope(st);
            Rc::new(scope.assignment(self.input, self.active_frozen(), given, rhs, env))
        });
        Binding {
            form,
            repeats: None,
        }
    }

    /// [`Self::binding`] of `held`, the value of `rhs`
    fn value_binding(
        &self,
        held: &SlotValue,
        rhs: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> Binding<'a> {
        let set = (held.built())
            .is_none_or(|v| matches!(sorts::of(v), Sort::Set(_) | Sort::Dynamic | Sort::Bottom));
        let repeats = if set {
            self.repeating(rhs, env, st)
        } else {
            None
        };
        Binding {
            repeats,
            ..self.binding(Given::Value, rhs, env, st)
        }
    }

    /// How a later walk lists the value of `rhs`, where it may be a set that repeats members
    fn repeating(&self, rhs: &'a Expr, env: &Env<'a>, st: &St<'a>) -> Option<Rc<Repeating<'a>>> {
        let class = self.walk_class(st, rhs, env);
        let listed_once = class.reduces() == Some(true)
            || class == SetClass::Lazy(LazyForm::Infinite)
            || self.enumerates_distinct(st, rhs, env);
        (!listed_once).then(|| {
            Rc::new(Repeating {
                source: AssignedFrom {
                    value: Scoped {
                        expr: rhs,
                        env: env.clone(),
                    },
                    before: st.clone(),
                },
                class,
                loops: self.loops,
                built: Rc::default(),
            })
        })
    }

    fn assign(
        &mut self,
        v: VarId,
        x: impl Into<SlotValue>,
        binding: &Binding<'a>,
        k: Rc<Cont<'a>>,
        mut st: St<'a>,
    ) -> A {
        st.primed[v.index()] = Some(binding.bind(x));
        self.next_conj(k, st)
    }

    /// `x' \in S` for an unassigned `x'`: each member of S's stream in turn
    fn assign_in(
        &mut self,
        v: VarId,
        s: Stream<'a>,
        binding: &Binding<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        let assign = |s: &mut Self, x| s.assign(v, x, binding, k.clone(), st.clone());
        let Stream::Static(ms) = &s else {
            return self.each(s, &st, &assign);
        };
        if st.mode != Mode::Init {
            return self.each(s, &st, &assign);
        }
        if binding.form.is_none()
            && binding.repeats.is_none()
            && match self.init_expansion {
                InitExpansion::UnrollOnly => false,
                InitExpansion::ShareStored => ms.len() > 1 && !k.mentions(self, v)?,
                InitExpansion::Standard | InitExpansion::CanShare => ms.len() > LOOPED,
            }
            && let Some(each) = self.init_trial(|s| s.assign_each(v, ms, &k, &st))?
        {
            return Ok(each);
        }
        let can_loop = (2..=LOOPED).contains(&ms.len());
        let each = self.each(s, &st, &assign);
        if can_loop
            && self.init_expansion == InitExpansion::Standard
            && let Err(Halt::Decline(d)) = &each
            && d.ran_out()
            && !k.mentions(self, v)?
        {
            self.init_expansion = InitExpansion::CanShare;
        }
        each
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
        let body = self.region(|s| s.assign(v, x, &Binding::default(), k.clone(), st.clone()))?;
        let mut plain = true;
        each_action_stmt(&body, &mut |_| plain = false);
        if !plain && ms.len() <= MAX_UNROLL {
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
            match self.attempt(|s| s.bind_domains(binds, env, &st, id)) {
                // TLC lists the set before it binds a member
                Err(Halt::Decline(whole)) if let [bind] = binds => {
                    let listed = self.attempt(|s| s.listed_stream(&bind.set, env, &st));
                    return match listed {
                        Ok(Some((stream, _))) => self.each(stream, &st, &|s, x| {
                            let benv = s.bind_loop(binds, vec![x], TupleWidth::Exact, env, id)?;
                            s.act(body, &benv, k.clone(), st.clone())
                        }),
                        Ok(None) | Err(Halt::Decline(_)) => Err(Halt::Decline(whole)),
                        Err(h @ (Halt::Fails(_) | Halt::Halted(_))) => Err(h),
                    };
                }
                domains => domains?,
            }
        } else {
            // Init runs over listed members alone
            self.listed_walks(binds, env, &st, id)?
        };
        let statics = if st.mode.action() {
            self.unrolled(&domains)
        } else {
            static_domains(&domains).filter(|sets| {
                let sizes = sets
                    .iter()
                    .map(|s| super::members(s).map_or(0, |xs| xs.len()));
                sizes.fold(1, usize::saturating_mul) <= MAX_UNROLL
            })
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
            // the test of each member would come before the action TLC enters
            None if !st.entered
                && let ([bind], [BoundWalk::Each(Domain::Set(set))]) =
                    (binds, domains.as_slice())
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
                let (plan, members) = self.walk_plan(domains);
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
        let domains = if st.mode.action() {
            self.bind_domains(binds, env, &st, id)?
        } else {
            // Init runs over listed members alone
            self.listed_walks(binds, env, &st, id)?
        };
        let Some(statics) = static_domains(&domains) else {
            let contexts = Contexts {
                binds,
                domains,
                walked: None,
                id,
            };
            return self.forall_over(contexts, body, env, k, st);
        };
        let contexts = self.contexts(&statics)?;
        let mut envs = Vec::with_capacity(contexts.len());
        for ctx in &contexts {
            envs.push(self.bind_context(binds, ctx, env, id)?);
        }
        let Some((first, rest)) = envs.split_first() else {
            return self.next_conj(k, st);
        };
        if let Some(factors) = self.guard_factors(body, first, rest, &st)? {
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
        self.act(body, first, k, st)
    }

    /// What `body` does in any one of `contexts`, seen without running it
    fn survey(
        &mut self,
        contexts: &Contexts<'a>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Survey> {
        let id = contexts.id;
        let more = Rc::new(Cell::new(false));
        let assigned = st.primed.iter().flatten().count();
        let done = Rc::new(Cont::Assigned(assigned, more.clone()));
        let walk = self.trial(|s| {
            let (_, members) = s.walk_plan(contexts.domains.clone());
            s.looped(|s| {
                s.region(|s| {
                    let benv = s.bind_members(contexts.binds, members, env, id)?;
                    s.act(body, &benv, done, st.clone())
                })
            })
        })?;
        Ok(Survey {
            single: one_path(&walk),
            ordered: action_raises(&walk) || action_needs_runtime(&walk),
            assigns: more.get(),
        })
    }

    /// Takes the members of the tuple bounds of every context apart, as TLC does before it
    /// walks the first context
    fn take_apart(&mut self, contexts: &Contexts<'a>, env: &Env<'a>) -> R<()> {
        let id = contexts.id;
        if contexts.binds.iter().all(|b| !b.tuple) {
            return Ok(());
        }
        let (plan, members) = self.walk_plan(contexts.domains.clone());
        let body = self.looped(|s| {
            s.block(|s| {
                s.bind_members(contexts.binds, members, env, id)?;
                Ok(s.bool(true))
            })
        })?;
        if !stmts_pure(&body.stmts) {
            let acc = self.b.fresh_temp(Sort::Bool);
            self.b.push(Stmt::quantifier(acc, true, plan, body));
        }
        Ok(())
    }

    /// Whether `walks` have a context
    fn inhabited(&mut self, walks: &[BoundWalk], id: Option<ExprId>) -> R<CoreVal> {
        let mut domains = walks.iter().flat_map(BoundWalk::domains);
        domains.try_fold(self.bool(true), |acc, domain| {
            self.short(true, acc, |s| match domain {
                Domain::Set(set) => {
                    let empty = s.is_empty_set(set, id)?;
                    Ok(s.not(empty))
                }
                Domain::Interval { lo, hi } => s.compare(CoreBinOp::Le, lo.clone(), hi.clone(), id),
            })
        })
    }

    /// The first context of `walks`, which have one
    fn first_context(&mut self, walks: &[BoundWalk], id: Option<ExprId>) -> R<Vec<BoundMember>> {
        let mut first = |domain: &Domain| match domain {
            Domain::Set(set) => self.least(set.clone(), id),
            Domain::Interval { lo, .. } => Ok(lo.clone()),
        };
        (walks.iter())
            .map(|walk| match walk {
                BoundWalk::Each(domain) => first(domain).map(BoundMember::Whole),
                BoundWalk::Joined(parts, join) => {
                    let parts = parts.iter().map(&mut first).collect::<R<_>>()?;
                    Ok(BoundMember::Parts(parts, join.clone()))
                }
            })
            .collect()
    }

    /// A universal action over domains known only at run time. Where its body assigns, the
    /// path walks the first context as an action, and the others test what it assigned. Where
    /// the body assigns nothing, all of them are one test
    fn forall_over(
        &mut self,
        contexts: Contexts<'a>,
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        let id = contexts.id;
        if !st.mode.action() {
            return unsupported(
                DeclineRule::RuntimeOperand,
                "a universal action over a set known only at run time in Init",
            );
        }
        self.take_apart(&contexts, env)?;
        if !self.survey(&contexts, body, env, &st)?.assigns {
            return self.forall_test(&contexts, body, env, k, st);
        }
        let inhabited = self.inhabited(&contexts.domains, id)?;
        let none = k.clone();
        let walk = |s: &mut Self, st: St<'a>| {
            let first = s.first_context(&contexts.domains, id)?;
            let benv = s.bind_members(contexts.binds, first.clone(), env, id)?;
            let rest = Rc::new(Cont::ForallTail {
                rest: Contexts {
                    walked: Some(first),
                    ..contexts
                },
                body,
                env: env.clone(),
                next: k,
            });
            s.act(body, &benv, rest, st)
        };
        match static_bool(&inhabited) {
            Some(true) => walk(self, st),
            Some(false) => self.next_conj(none, st),
            None => {
                let then = self.branch(|s| walk(s, st.clone()))?;
                let els = self.branch(|s| s.next_conj(none, st))?;
                Ok(Action::If {
                    cond: inhabited,
                    then: Box::new(then),
                    els: Box::new(els),
                })
            }
        }
    }

    /// Goes on with the path once for each way `contexts` hold together, which assign nothing
    fn forall_test(
        &mut self,
        contexts: &Contexts<'a>,
        body: &'a Expr,
        env: &Env<'a>,
        k: Rc<Cont<'a>>,
        st: St<'a>,
    ) -> A {
        let id = contexts.id;
        let survey = self.survey(contexts, body, env, &st)?;
        // TLC goes down the first path of each context before it takes up another, so this walk
        // meets the errors TLC meets on the way to the first path through all of them
        let holds = match survey.ordered {
            true => Some(self.holds_in_order(contexts, body, env, &st)?),
            false => None,
        };
        if survey.single {
            let holds = match holds {
                Some(holds) => holds,
                None => self.holds_in_any_order(contexts, body, env, &st)?,
            };
            return self.guarded(holds, k, st);
        }
        // whether TLC meets an error on a later path depends on what follows the first
        let ways = self.order_free(false, id, |s| s.ways(contexts, body, env, &st))?;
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

    /// Looks for paths through `body` in the context of `members`. The one the path has walked
    /// already counts as one path
    fn in_context(
        &mut self,
        seek: Seek,
        contexts: &Contexts<'a>,
        members: Vec<BoundMember>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<CoreVal> {
        let id = contexts.id;
        let skipped = match seek {
            Seek::Any => self.bool(true),
            Seek::Count => CoreVal::Static(self.tree.int(1)),
        };
        let mut again = self.bool(contexts.walked.is_some());
        let parts = members.iter().flat_map(BoundMember::parts);
        let walked = contexts
            .walked
            .iter()
            .flatten()
            .flat_map(BoundMember::parts);
        for (x, first) in parts.zip(walked) {
            again = self.short(true, again, |s| s.eq(x.clone(), first.clone(), id))?;
        }
        self.cond(
            again,
            |_| Ok(skipped),
            |s| {
                let benv = s.bind_members(contexts.binds, members, env, id)?;
                let done = Rc::new(Cont::Passed(st.primed.iter().flatten().count()));
                let search = s.region(|s| s.act(body, &benv, done, st.clone()))?;
                Ok(s.witness(seek, search))
            },
        )
    }

    /// Whether `body` has a path in every one of `contexts`, where no order of them shows
    fn holds_in_any_order(
        &mut self,
        contexts: &Contexts<'a>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<CoreVal> {
        let (plan, members) = self.walk_plan(contexts.domains.clone());
        let acc = self.b.fresh_temp(Sort::Bool);
        let body = self
            .looped(|s| s.block(|s| s.in_context(Seek::Any, contexts, members, body, env, st)))?;
        self.b.push(Stmt::quantifier(acc, true, plan, body));
        Ok(CoreVal::Dynamic(acc, Sort::Bool))
    }

    /// Whether `body` has a path in every one of `contexts`, walked in TLC's order: the first,
    /// then the last to the second
    fn holds_in_order(
        &mut self,
        contexts: &Contexts<'a>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<CoreVal> {
        let id = contexts.id;
        if contexts.walked.is_none() {
            let inhabited = self.inhabited(&contexts.domains, id)?;
            let none = self.bool(true);
            return self.cond(
                inhabited,
                |s| {
                    let first = s.first_context(&contexts.domains, id)?;
                    let rest = Contexts {
                        walked: Some(first.clone()),
                        ..contexts.clone()
                    };
                    let holds = s.in_context(Seek::Any, contexts, first, body, env, st)?;
                    s.short(true, holds, |s| s.holds_in_order(&rest, body, env, st))
                },
                |_| Ok(none),
            );
        }
        let (plan, members) = self.walk_plan(contexts.domains.clone());
        let seed = self.bool(true);
        self.fold_loop(seed, FoldSource::Backward(plan), id, |s, acc| {
            s.short(true, acc, |s| {
                s.in_context(Seek::Any, contexts, members.clone(), body, env, st)
            })
        })
    }

    /// The number of paths through `body` in all of `contexts`, one after another
    fn ways(
        &mut self,
        contexts: &Contexts<'a>,
        body: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<CoreVal> {
        let id = contexts.id;
        let (plan, members) = self.walk_plan(contexts.domains.clone());
        let one = CoreVal::Static(self.tree.int(1));
        self.fold_loop(one, FoldSource::Members(plan), id, |s, acc| {
            let zero = CoreVal::Static(s.tree.int(0));
            let none = s.eq(acc.clone(), zero.clone(), id)?;
            s.cond(
                none,
                |_| Ok(zero),
                |s| {
                    let members = members.clone();
                    let ways = s.in_context(Seek::Count, contexts, members, body, env, st)?;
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
        let mut parts = Vec::new();
        let mut host = UnchangedHost {
            loops: self.loops,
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
                Part::Variable(v) => (*v, self.carried(*v, &st)),
                Part::Apart(f, env) => {
                    let now = self.value(f.sub, env, &st)?.into();
                    let now = self.value_binding(&now, f.sub, env, &st).bind(now);
                    (VarId::from_index(f.slot as usize), Some(now))
                }
                Part::Whole(x, env) => {
                    let same = self.action_comparison(x, env, &st)?;
                    let k = Rc::new(Cont::Unchanged(parts.clone(), i + 1, e, k));
                    return self.guarded(same, k, st);
                }
            };
            match (st.primed[slot.index()].clone(), now) {
                // Tool.enabled evaluates the variable, where Tool.getNextStates looks it up
                (_, None) if st.mode == Mode::Witness => {
                    return self.unassigned(slot, e);
                }
                (None, now) => st.primed[slot.index()] = now,
                // TLC compares with no value at all
                (Some(_), None) => {
                    return unsupported(
                        DeclineRule::IntermediateState,
                        "UNCHANGED of a variable the first action of a composition leaves \
                         unassigned",
                    );
                }
                // a variable assigned earlier on the path compares its value with the
                // current one
                (Some(x), Some(now)) => {
                    let (x, now) = (self.read_assignment(&x), self.read_assignment(&now));
                    let x = self.held_value(x, Demand::Normalized)?;
                    let now = self.held_value(now, Demand::Normalized)?;
                    let same = self.eq(x, now, Some(e.id()))?;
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
        // TLC builds every set of a state it fingerprints
        for x in st.primed.iter().flatten() {
            self.read_assignment(x);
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
                | Mode::Collect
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
            let assigned = st.primed.into_iter().map(|a| match a.map(|x| x.held) {
                None => Ok(None),
                Some(SlotValue::Built(v)) => Ok(Some(v)),
                Some(SlotValue::Unbuilt(_)) => unsupported(
                    DeclineRule::LazyValue,
                    "an incomplete state holding a set TLC has not built",
                ),
            });
            return Ok(Action::Generate(Generated::Incomplete {
                assigned: assigned.collect::<R<_>>()?,
                site,
            }));
        }
        self.open();
        let state: Vec<SlotValue> = (st.primed.into_iter().flatten().enumerate())
            .map(|(i, x)| match x.held {
                SlotValue::Built(v) => SlotValue::Built(self.stored_form(VarId::from_index(i), v)),
                unbuilt @ SlotValue::Unbuilt(_) => unbuilt,
            })
            .collect();
        let stmts = self.close();
        let checks = &self.input.checks;
        let mut cs: Vec<(&'a Expr, FaultStage, Mode)> = checks
            .constraints
            .iter()
            .map(|c| (c.expr, FaultStage::Constraint, Mode::Candidate))
            .collect();
        let phase = match st.mode {
            Mode::Init => EffectPhase::InitCheck,
            Mode::Next
            | Mode::Collect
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
                        .map(|c| (c.expr, FaultStage::ActionConstraint, Mode::Step)),
                );
                EffectPhase::Successor
            }
        };
        let before = std::mem::replace(&mut self.phase, phase);
        let judge = self.judge(&cs, &state);
        self.phase = before;
        let judge = judge?;
        let state = state.iter().map(|x| x.built().cloned()).collect();
        Ok(prefix(
            stmts,
            Action::Generate(Generated::Complete { state, judge }),
        ))
    }

    /// `x` as a register holds it, in the stored form of variable `v`
    fn stored_form(&mut self, v: VarId, x: CoreVal) -> CoreVal {
        match self.has_arena() {
            true => {
                let sort = self.var_sort(v);
                self.convert(x, &sort, None)
            }
            false => x,
        }
    }

    /// The constraints hold, so TLC fingerprints the candidate `state`, which sorts the sets it
    /// holds and lists those it left unbuilt, in the variables' order. Under a VIEW it lists
    /// none, and on a random walk it does neither
    fn kept(&mut self, state: &[SlotValue]) -> R<Judge> {
        let walks = self.input.config.admission == StateAdmission::RandomWalk;
        let lists = !walks && self.input.plan.view.is_none();
        let raising = |raises| match raises {
            true => Raising::Own,
            false => Raising::Entry,
        };
        let mut open = Vec::new();
        for (v, held) in slots(state) {
            match held {
                SlotValue::Built(x) if self.always_sorted(x) => {}
                SlotValue::Built(_) => open.push((v, held.clone(), raising(!walks))),
                SlotValue::Unbuilt(_) => open.push((v, held.clone(), raising(lists))),
            }
        }
        if open.is_empty() {
            return Ok(Judge::Keep(Vec::new()));
        }
        let before = std::mem::replace(&mut self.stage, FaultStage::Fingerprint);
        let judge = self.late(open, Judge::Keep);
        self.stage = before;
        Ok(Judge::Fingerprint(Box::new(judge?)))
    }

    /// A constraint is false, and TLC checks the candidate `state` before it drops it. What such
    /// a check reads is built where nothing can fail, and elsewhere stops the run
    fn dropped(&mut self, state: &[SlotValue]) -> R<Judge> {
        let mut read = Vec::new();
        for (v, held) in slots(state) {
            if matches!(held, SlotValue::Unbuilt(_)) && self.checks_read(v)? {
                read.push((v, held.clone(), Raising::Entry));
            }
        }
        if read.is_empty() {
            return Ok(Judge::Prune(Vec::new()));
        }
        self.late(read, Judge::Prune)
    }

    /// Sorts the built values of `open` and builds the others, in order
    fn late(&mut self, open: Vec<(VarId, SlotValue, Raising)>, end: fn(Late) -> Judge) -> R<Judge> {
        self.open();
        let mut late = Late::new();
        let built = open.into_iter().try_for_each(|(v, held, raising)| {
            self.raising(raising, |s| match held {
                SlotValue::Built(x) => s.sort_whole(&x),
                unbuilt @ SlotValue::Unbuilt(_) => {
                    let x = s.held_value(unbuilt, Demand::Fingerprinted)?;
                    late.push((v, s.stored_form(v, x)));
                    Ok(())
                }
            })
        });
        let judge = match built {
            Ok(()) => Ok(end(late)),
            Err(h) => self.closed(h).map(Fails::judge),
        };
        let stmts = self.close();
        Ok(judge_prefix(stmts, judge?))
    }

    /// Whether a check TLC makes of a candidate it drops may read `v`
    fn checks_read(&self, v: VarId) -> R<bool> {
        let checks = &self.input.checks;
        let of = (checks.invariants.iter())
            .chain(&checks.init)
            .chain(&checks.action)
            .map(|c| c.expr);
        mentions(self, of.collect(), v)
    }

    /// The constraints `cs` on the candidate `state`, in order: a false one prunes it with no
    /// later one evaluated
    fn judge(&mut self, cs: &[(&'a Expr, FaultStage, Mode)], state: &[SlotValue]) -> R<Judge> {
        let Some(((c, stage, mode), rest)) = cs.split_first() else {
            return self.kept(state);
        };
        let values = state.iter().cloned();
        let st = St::new(
            *mode,
            values.map(|v| Some(Binding::default().bind(v))).collect(),
        );
        let entries = self.entries;
        self.open();
        let before = std::mem::replace(&mut self.stage, *stage);
        // a path that stops belongs to the constraint's stage, so its site is made in it
        let r = match self.truth(c, &None, &st, "a constraint") {
            Ok(v) => Ok(v),
            Err(h) => Err(self.closed(h)),
        };
        self.stage = before;
        let check_stmts = self.close();
        let guarded = stmts_may_raise(&check_stmts);
        let dropped = |s: &mut Self| {
            let before = std::mem::replace(&mut s.stage, *stage);
            let judge = s.conditional(|s| s.dropped(state));
            s.stage = before;
            judge
        };
        // successful constant predicates disappear, so the residual tree cannot
        // recover a raising predicate's place by counting preceding checks
        let init_check = self.phase == EffectPhase::InitCheck
            && (guarded || r.is_err() || state.iter().any(|x| x.built().is_none()));
        let j = match r {
            Ok(v) => match static_bool(&v) {
                Some(true) if guarded => self.conditional(|s| s.judge(rest, state)),
                Some(true) => self.judge(rest, state),
                Some(false) => dropped(self),
                None => {
                    self.open();
                    let then = self.conditional(|s| s.judge(rest, state));
                    let stmts = self.close();
                    let then = judge_prefix(stmts, then?);
                    Ok(Judge::If {
                        cond: v,
                        then: Box::new(then),
                        els: Box::new(dropped(self)?),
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

/// Each variable of `state` with what it holds, in order
fn slots(state: &[SlotValue]) -> impl Iterator<Item = (VarId, &SlotValue)> {
    (state.iter().enumerate()).map(|(i, x)| (VarId::from_index(i), x))
}

/// Whether evaluating one of `exprs` may read `v`, through the definitions they name
fn mentions<'a>(spec: &Spec<'a>, mut pending: Vec<&'a Expr>, v: VarId) -> R<bool> {
    let mut seen = HashSet::new();
    while let Some(e) = pending.pop() {
        spec.control.tick()?;
        if matches!(e.kind, ExprKind::Var(id) | ExprKind::Primed(id) if id == v) {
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
