//! Guards with several branches, whose continuation would otherwise be written once for each,
//! plus primed-variable dependency analysis for cached local names
//!
//! TLC walks a disjunction in an action as alternatives and goes on with the rest of the path
//! from each that holds. Where the guard only tests the state every one of them goes on alike,
//! so what matters is how many hold: one at most, or, for an ENABLED, whether any does

#![deny(clippy::wildcard_enum_match_arm)]

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use warpspec_sema::evaluation::OperatorSource;
use warpspec_sema::hir::{
    Expr, ExprId, ExprKind, LetDef, LetGroup, LocalSlot, OpDef, OpId, PathEl,
};
use warpspec_sema::startup::CompilerInput;

use super::action::{Cont, one_path};
use super::env::{Bound, Callable, Env, FrameId, PrimedDeps, lookup};
use super::{Halt, Mode, R, Spec, St};
use crate::pipeline::core_ir::{Action, CoreVal, Seek, action_needs_runtime, action_raises};

/// Upper bound on AST nodes visited during one primed-dependency walk before falling back to
/// [`PrimedDeps::All`]
const PRIMED_WALK_LIMIT: usize = 4096;

/// Upper bound on AST nodes visited while summarizing one global operator before marking
/// `reads_all = true`
const SUMMARY_STEP_LIMIT: usize = 8192;

/// Maximum iterative fixpoint rounds over a recursive global-operator SCC before marking
/// `reads_all = true`
const MAX_FIXPOINT_ITERS: usize = 32;

/// Maximum nesting depth of parameterized local-LET or higher-order calls to the same body
/// before falling back conservatively to `reads_all` / [`PrimedDeps::All`]
const MAX_LOCAL_CALL_NESTING: usize = 4;

/// Cached primed-read summary of a first-order global operator under a fixed `in_prime` flag
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct OpPrimedSummary {
    /// Sorted, deduplicated `st.primed` variable indices read by the operator body
    pub direct_slots: Vec<usize>,
    /// Bitmask of value parameters read with `in_prime = false`
    pub param_unprimed: u64,
    /// Bitmask of value parameters read with `in_prime = true`
    pub param_primed: u64,
    /// Conservative fallback when primed dependence cannot be bounded statically
    pub reads_all: bool,
}

impl OpPrimedSummary {
    fn all() -> Self {
        Self {
            direct_slots: Vec::new(),
            param_unprimed: 0,
            param_primed: 0,
            reads_all: true,
        }
    }
}

fn first_order_summarizable(op: &OpDef) -> bool {
    op.params.len() <= 64 && op.params.iter().all(|&arity| arity == 0)
}

impl<'a> Spec<'a> {
    /// The truth of the guard `e`, tested once before the conjuncts of `k` where that is all
    /// the path from it needs, or none where the walk has to go on from each of its branches
    pub(super) fn guard_test(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        k: &Cont<'a>,
        st: &St,
    ) -> R<Option<CoreVal>> {
        let branches = matches!(
            e.kind,
            ExprKind::Or(_)
                | ExprKind::Implies(..)
                | ExprKind::If(..)
                | ExprKind::Case(..)
                | ExprKind::Quant(..)
        );
        // the end of a search is as short as the test of its witness
        let short = matches!(k, Cont::Found | Cont::Passed(_));
        if !branches
            || short
            || st.mode != Mode::Next
            || self.branching.contains(&e.id())
            || !self.only_tests(e, env)
        {
            return Ok(None);
        }
        let mark = self.b.mark();
        let assigned = st.primed.iter().flatten().count();
        let done = Rc::new(Cont::Passed(assigned));
        match self.scoped(e, env, done, st.clone()) {
            Ok(search) if self.one_test(&search) => {
                return Ok(Some(self.witness(Seek::Any, search)));
            }
            Err(h @ Halt::Halted(_)) => return Err(h),
            Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => {}
        }
        self.forget(mark);
        self.branching.insert(e.id());
        Ok(None)
    }

    /// Whether the rest of a path runs as TLC runs it when it follows one test of whether
    /// `search` finds a witness
    fn one_test(&self, search: &Action) -> bool {
        // past the first alternative that holds, TLC evaluates another only where the rest
        // failed after it, so an error in one shows only then
        ends(search) > 1
            && !action_needs_runtime(search)
            && (one_path(search) || self.searching && !action_raises(search))
    }

    /// Whether `e` reads no part of a successor, so it assigns no variable: false also where
    /// what a name stands for is not followed
    fn only_tests(&self, e: &'a Expr, env: &Env<'a>) -> bool {
        let mut seen = Seen::default();
        self.unprimed(e, &mut seen) && self.unprimed_names(env, &mut seen)
    }

    fn unprimed(&self, e: &'a Expr, seen: &mut Seen) -> bool {
        let op = |op: OpId, seen: &mut Seen| {
            !seen.ops.insert(op)
                || (self.input.program.ops.get(op)).is_some_and(|op| self.unprimed(&op.body, seen))
        };
        match &e.kind {
            ExprKind::Primed(_)
            | ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => return false,
            ExprKind::Call(id, _) | ExprKind::OpRef(id) if !op(*id, seen) => return false,
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Var(_)
            | ExprKind::Local(_)
            | ExprKind::Call(..)
            | ExprKind::CallLocal(..)
            | ExprKind::App(..)
            | ExprKind::Builtin(..)
            | ExprKind::Label(_)
            | ExprKind::Let(..)
            | ExprKind::If(..)
            | ExprKind::Case(..)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..)
            | ExprKind::Choose(..)
            | ExprKind::SetEnum(_)
            | ExprKind::SetFilter(..)
            | ExprKind::SetMap(..)
            | ExprKind::FuncCons(..)
            | ExprKind::Tuple(_)
            | ExprKind::Record(_)
            | ExprKind::Except(..)
            | ExprKind::Field(..)
            | ExprKind::FuncSet(..)
            | ExprKind::RecordSet(_)
            | ExprKind::Product(_)
            | ExprKind::Lambda(_)
            | ExprKind::OpRef(_) => {}
        }
        let mut plain = true;
        e.each_child(&mut |x| plain = plain && self.unprimed(x, seen));
        plain
    }

    /// Whether no name `env` holds stands for a part of a successor
    fn unprimed_names(&self, env: &Env<'a>, seen: &mut Seen) -> bool {
        let mut at = env.as_ref();
        while let Some(frame) = at {
            if let Some(id) = frame.id()
                && !seen.frames.insert(id)
            {
                return true;
            }
            for slot in &frame.slots {
                let plain = match slot {
                    // a value was read before, by the conjunct that bound the name
                    Bound::Val(_) => true,
                    Bound::Lazy(scoped) => {
                        self.unprimed(scoped.expr, seen) && self.unprimed_names(&scoped.env, seen)
                    }
                    Bound::Let(def) => self.unprimed(&def.body, seen),
                    Bound::Op(Callable::Global(id)) => {
                        !seen.ops.insert(*id)
                            || (self.input.program.ops.get(*id))
                                .is_some_and(|op| self.unprimed(&op.body, seen))
                    }
                    Bound::Op(Callable::Lambda(l, lenv)) => {
                        self.unprimed(&l.body, seen) && self.unprimed_names(lenv, seen)
                    }
                    Bound::Op(Callable::Let(def, denv)) => {
                        self.unprimed(&def.body, seen) && self.unprimed_names(denv, seen)
                    }
                };
                if !plain {
                    return false;
                }
            }
            at = frame.next.as_ref();
        }
        true
    }

    /// Cached primed-read summary for first-order global operator `op` under `in_prime`
    pub(super) fn op_primed_summary(&mut self, op: OpId, in_prime: bool) -> OpPrimedSummary {
        if let Some(cached) = self.op_primed.get(&(op, in_prime)) {
            return cached.clone();
        }
        let mut solver = SummarySolver {
            input: self.input,
            cache: &mut self.op_primed,
            tentative: HashMap::new(),
            order: Vec::new(),
            stack: Vec::new(),
            saw_cycle: false,
        };
        solver.solve(op, in_prime)
    }

    /// Which primed variable slots `expr` in `env` can read under `st.mode`, so cached locals
    /// that read no primed variables stay valid across unrelated primed assignments and
    /// `self.changing` transitions
    pub(super) fn primed_deps(&mut self, expr: &'a Expr, env: &Env<'a>, st: &St) -> PrimedDeps {
        let in_prime = match st.mode {
            Mode::State | Mode::View | Mode::Atom | Mode::Edge | Mode::Post => {
                return PrimedDeps::None;
            }
            Mode::Init | Mode::Candidate | Mode::Primed => true,
            Mode::Next | Mode::Step => false,
        };
        let mut walk = PrimedWalk {
            spec: self,
            primed_len: st.primed.len(),
            slots: Vec::new(),
            visited: HashSet::new(),
            active_calls: Vec::new(),
            next_local: 1,
            steps: 0,
            opaque: false,
        };
        let root_env = WalkEnv::Spec(env.clone());
        walk.visit(expr, &root_env, in_prime);
        if walk.opaque {
            return PrimedDeps::All {
                primed: st.primed.clone(),
                changing: self.changing,
            };
        }
        if walk.slots.is_empty() {
            return PrimedDeps::None;
        }
        walk.slots.sort_unstable();
        walk.slots.dedup();
        let slots = walk
            .slots
            .into_iter()
            .map(|idx| (idx, st.primed.get(idx).cloned().flatten()))
            .collect();
        PrimedDeps::Slots {
            slots,
            changing: self.changing,
        }
    }
}

/// Computes and caches [`OpPrimedSummary`] entries for global first-order operators, solving
/// recursive operator cycles with a monotone least fixpoint before committing to `cache`
struct SummarySolver<'a, 'b> {
    input: &'a CompilerInput<'a>,
    cache: &'b mut HashMap<(OpId, bool), OpPrimedSummary>,
    tentative: HashMap<(OpId, bool), OpPrimedSummary>,
    order: Vec<(OpId, bool)>,
    stack: Vec<(OpId, bool)>,
    saw_cycle: bool,
}

impl<'a> SummarySolver<'a, '_> {
    fn solve(&mut self, root_op: OpId, root_ip: bool) -> OpPrimedSummary {
        self.discover(root_op, root_ip);
        if self.saw_cycle {
            let mut converged = false;
            for _ in 0..MAX_FIXPOINT_ITERS {
                let mut changed = false;
                let mut idx = 0;
                while idx < self.order.len() {
                    let key = self.order[idx];
                    idx += 1;
                    let updated = self.eval_one(key.0, key.1, false);
                    let prev = self.tentative.get(&key);
                    if prev != Some(&updated) {
                        self.tentative.insert(key, updated);
                        changed = true;
                    }
                }
                if !changed {
                    converged = true;
                    break;
                }
            }
            if !converged {
                for &key in &self.order {
                    self.tentative.insert(key, OpPrimedSummary::all());
                }
            }
        }
        let result = self
            .tentative
            .get(&(root_op, root_ip))
            .cloned()
            .unwrap_or_else(OpPrimedSummary::all);
        for (k, v) in self.tentative.drain() {
            self.cache.insert(k, v);
        }
        result
    }

    fn discover(&mut self, op: OpId, in_prime: bool) -> OpPrimedSummary {
        let key = (op, in_prime);
        if let Some(s) = self.cache.get(&key) {
            return s.clone();
        }
        if let Some(s) = self.tentative.get(&key) {
            if self.stack.contains(&key) {
                self.saw_cycle = true;
            }
            return s.clone();
        }
        self.tentative.insert(key, OpPrimedSummary::default());
        self.order.push(key);
        self.stack.push(key);
        let summary = self.eval_one(op, in_prime, true);
        self.stack.pop();
        self.tentative.insert(key, summary.clone());
        summary
    }

    fn callee_summary(&mut self, op: OpId, in_prime: bool, discovering: bool) -> OpPrimedSummary {
        let key = (op, in_prime);
        if let Some(s) = self.cache.get(&key) {
            return s.clone();
        }
        if discovering {
            return self.discover(op, in_prime);
        }
        if let Some(s) = self.tentative.get(&key) {
            return s.clone();
        }
        // a newly reachable callee uncovered during fixpoint iteration joins `order` so the
        // outer fixpoint loop solves it before committing
        self.tentative.insert(key, OpPrimedSummary::default());
        self.order.push(key);
        OpPrimedSummary::default()
    }

    fn eval_one(&mut self, op: OpId, in_prime: bool, discovering: bool) -> OpPrimedSummary {
        let Some(def) = self.input.program.ops.get(op) else {
            return OpPrimedSummary::all();
        };
        if !first_order_summarizable(def) {
            return OpPrimedSummary::all();
        }
        let params: Vec<_> = (0..def.params.len())
            .map(|i| SummaryBound::Param(i as u8))
            .collect();
        let root_env = if params.is_empty() {
            None
        } else {
            Some(Rc::new(SummaryFrame {
                id: 1,
                slots: params,
                next: None,
            }))
        };
        let mut walk = SummaryWalk {
            solver: self,
            discovering,
            direct_slots: BTreeSet::new(),
            param_unprimed: 0,
            param_primed: 0,
            reads_all: false,
            visited: HashSet::new(),
            active_calls: Vec::new(),
            next_id: 2,
            steps: 0,
        };
        walk.visit(&def.body, &root_env, in_prime);
        if walk.reads_all {
            OpPrimedSummary::all()
        } else {
            OpPrimedSummary {
                direct_slots: walk.direct_slots.into_iter().collect(),
                param_unprimed: walk.param_unprimed,
                param_primed: walk.param_primed,
                reads_all: false,
            }
        }
    }
}

type SummaryEnv<'a> = Option<Rc<SummaryFrame<'a>>>;

struct SummaryFrame<'a> {
    id: u32,
    slots: Vec<SummaryBound<'a>>,
    next: SummaryEnv<'a>,
}

#[derive(Clone)]
enum SummaryBound<'a> {
    Param(u8),
    Dummy,
    Lazy(&'a Expr, SummaryEnv<'a>),
    Let(&'a LetDef),
    Op(SummaryCallable<'a>),
}

#[derive(Clone)]
enum SummaryCallable<'a> {
    Global(OpId),
    Lambda(&'a warpspec_sema::hir::Lambda, SummaryEnv<'a>),
    Let(&'a LetDef, SummaryEnv<'a>),
}

fn summary_lookup<'a>(
    env: &SummaryEnv<'a>,
    slot: LocalSlot,
) -> Option<(SummaryBound<'a>, SummaryEnv<'a>)> {
    let mut at = env.clone();
    for _ in 0..slot.depth {
        at = at?.next.clone();
    }
    let frame = at.clone()?;
    let b = frame.slots.get(slot.idx as usize)?.clone();
    Some((b, at))
}

struct SummaryWalk<'a, 'b, 'c> {
    solver: &'c mut SummarySolver<'a, 'b>,
    discovering: bool,
    direct_slots: BTreeSet<usize>,
    param_unprimed: u64,
    param_primed: u64,
    reads_all: bool,
    visited: HashSet<(ExprId, u32, bool)>,
    active_calls: Vec<(ExprId, bool)>,
    next_id: u32,
    steps: usize,
}

impl<'a> SummaryWalk<'a, '_, '_> {
    fn push(&mut self, env: &SummaryEnv<'a>, slots: Vec<SummaryBound<'a>>) -> SummaryEnv<'a> {
        let id = self.next_id;
        self.next_id = self.next_id.wrapping_add(1).max(1);
        Some(Rc::new(SummaryFrame {
            id,
            slots,
            next: env.clone(),
        }))
    }

    fn visit(&mut self, e: &'a Expr, env: &SummaryEnv<'a>, in_prime: bool) {
        if self.reads_all {
            return;
        }
        self.steps += 1;
        if self.steps > SUMMARY_STEP_LIMIT {
            self.reads_all = true;
            return;
        }
        let env_id = env.as_ref().map_or(0, |f| f.id);
        if !self.visited.insert((e.id(), env_id, in_prime)) {
            return;
        }
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Enabled(_) => {}
            ExprKind::Var(v) => {
                if in_prime {
                    self.direct_slots.insert(v.index());
                }
            }
            ExprKind::Primed(v) => {
                self.direct_slots.insert(v.index());
            }
            ExprKind::Fresh(f) => {
                if in_prime {
                    self.direct_slots.insert(f.slot as usize);
                }
                self.visit(&f.sub, env, in_prime);
            }
            ExprKind::Prime(x) | ExprKind::Unchanged(x) => {
                self.visit(x, env, true);
            }
            ExprKind::SquareAct(a, v) | ExprKind::AngleAct(a, v) => {
                self.visit(a, env, in_prime);
                self.visit(v, env, true);
            }
            ExprKind::Label(x) | ExprKind::Not(x) | ExprKind::Field(x, _) => {
                self.visit(x, env, in_prime);
            }
            ExprKind::If(c, a, b) => {
                self.visit(c, env, in_prime);
                self.visit(a, env, in_prime);
                self.visit(b, env, in_prime);
            }
            ExprKind::Case(arms, other) => {
                for (g, v) in arms {
                    self.visit(g, env, in_prime);
                    self.visit(v, env, in_prime);
                }
                if let Some(o) = other {
                    self.visit(o, env, in_prime);
                }
            }
            ExprKind::And(xs)
            | ExprKind::Or(xs)
            | ExprKind::SetEnum(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Product(xs)
            | ExprKind::Builtin(_, xs) => {
                for x in xs {
                    self.visit(x, env, in_prime);
                }
            }
            ExprKind::Implies(a, b)
            | ExprKind::Equiv(a, b)
            | ExprKind::Eq(a, b)
            | ExprKind::Neq(a, b)
            | ExprKind::In(a, b)
            | ExprKind::NotIn(a, b)
            | ExprKind::FuncSet(a, b) => {
                self.visit(a, env, in_prime);
                self.visit(b, env, in_prime);
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
                for (_, x) in fs {
                    self.visit(x, env, in_prime);
                }
            }
            ExprKind::App(f, args) => {
                self.visit(f, env, in_prime);
                for a in args {
                    self.visit(a, env, in_prime);
                }
            }
            ExprKind::Let(g, body) => {
                let inner = self.push(env, g.defs.iter().map(SummaryBound::Let).collect());
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Quant(_, binds, body)
            | ExprKind::SetMap(body, binds)
            | ExprKind::FuncCons(binds, body) => {
                let mut inner = env.clone();
                for b in binds {
                    self.visit(&b.set, env, in_prime);
                    let count = if b.tuple { b.n as usize } else { 1 };
                    inner = self.push(&inner, vec![SummaryBound::Dummy; count]);
                }
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.visit(&b.set, env, in_prime);
                let count = if b.tuple { b.n as usize } else { 1 };
                let inner = self.push(env, vec![SummaryBound::Dummy; count]);
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Except(f, ups) => {
                self.visit(f, env, in_prime);
                let inner = self.push(env, vec![SummaryBound::Dummy]);
                for (path, x) in ups {
                    for el in path {
                        if let PathEl::Idx(ix) = el {
                            for a in ix {
                                self.visit(a, env, in_prime);
                            }
                        }
                    }
                    self.visit(x, &inner, in_prime);
                }
            }
            ExprKind::Local(slot) => match summary_lookup(env, *slot) {
                None => self.reads_all = true,
                Some((SummaryBound::Dummy, _)) => {}
                Some((SummaryBound::Param(i), _)) => {
                    if in_prime {
                        self.param_primed |= 1u64 << i;
                    } else {
                        self.param_unprimed |= 1u64 << i;
                    }
                }
                Some((SummaryBound::Lazy(x, x_env), _)) => {
                    self.visit(x, &x_env, in_prime);
                }
                Some((SummaryBound::Let(def), at)) if def.params.is_empty() => {
                    self.visit(&def.body, &at, in_prime);
                }
                Some((SummaryBound::Let(def), at)) => {
                    let inner = self.push(&at, vec![SummaryBound::Dummy; def.params.len()]);
                    self.visit_nested(&def.body, &inner, in_prime);
                }
                Some((SummaryBound::Op(c), _)) => {
                    self.visit_callable_unknown_args(&c, in_prime);
                }
            },
            ExprKind::Call(op, args) => {
                self.visit_global_call(*op, args, env, in_prime);
            }
            ExprKind::CallLocal(slot, args) => match summary_lookup(env, *slot) {
                Some((SummaryBound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                    self.visit(&def.body, &at, in_prime);
                }
                Some((SummaryBound::Let(def), at)) => {
                    self.visit_call(&SummaryCallable::Let(def, at), args, env, in_prime);
                }
                Some((SummaryBound::Op(c), _)) => {
                    self.visit_call(&c, args, env, in_prime);
                }
                Some((SummaryBound::Lazy(x, x_env), _)) if args.is_empty() => {
                    self.visit(x, &x_env, in_prime);
                }
                Some((SummaryBound::Param(i), _)) if args.is_empty() => {
                    if in_prime {
                        self.param_primed |= 1u64 << i;
                    } else {
                        self.param_unprimed |= 1u64 << i;
                    }
                }
                Some((SummaryBound::Dummy, _)) if args.is_empty() => {}
                Some((
                    SummaryBound::Lazy(..) | SummaryBound::Param(_) | SummaryBound::Dummy,
                    _,
                ))
                | None => self.reads_all = true,
            },
            ExprKind::Lambda(l) => {
                let inner = self.push(env, vec![SummaryBound::Dummy; l.params as usize]);
                self.visit_nested(&l.body, &inner, in_prime);
            }
            ExprKind::OpRef(id) => {
                let is_first_order = self
                    .solver
                    .input
                    .program
                    .ops
                    .get(*id)
                    .is_some_and(first_order_summarizable);
                if is_first_order {
                    let s = self.solver.callee_summary(*id, in_prime, self.discovering);
                    if s.reads_all {
                        self.reads_all = true;
                    } else {
                        self.direct_slots.extend(s.direct_slots);
                    }
                } else {
                    self.visit_callable_unknown_args(&SummaryCallable::Global(*id), in_prime);
                }
            }
            ExprKind::Compose(..) | ExprKind::Temporal(..) => {
                self.reads_all = true;
            }
        }
    }

    fn visit_global_call(
        &mut self,
        op: OpId,
        args: &'a [Expr],
        env: &SummaryEnv<'a>,
        in_prime: bool,
    ) {
        let Some(def) = self.solver.input.program.ops.get(op) else {
            self.reads_all = true;
            return;
        };
        if args.len() != def.params.len() {
            self.reads_all = true;
            return;
        }
        if first_order_summarizable(def) {
            let s = self.solver.callee_summary(op, in_prime, self.discovering);
            if s.reads_all {
                self.reads_all = true;
                return;
            }
            self.direct_slots.extend(s.direct_slots);
            for (i, a) in args.iter().enumerate() {
                if (s.param_unprimed >> i) & 1 != 0 {
                    self.visit(a, env, false);
                }
                if (s.param_primed >> i) & 1 != 0 {
                    self.visit(a, env, true);
                }
            }
            return;
        }
        self.visit_call(&SummaryCallable::Global(op), args, env, in_prime);
    }

    fn visit_nested(&mut self, body: &'a Expr, body_env: &SummaryEnv<'a>, in_prime: bool) {
        let depth = self
            .active_calls
            .iter()
            .filter(|&&k| k == (body.id(), in_prime))
            .count();
        if depth >= MAX_LOCAL_CALL_NESTING {
            self.reads_all = true;
            return;
        }
        self.active_calls.push((body.id(), in_prime));
        self.visit(body, body_env, in_prime);
        self.active_calls.pop();
    }

    fn visit_callable_unknown_args(&mut self, c: &SummaryCallable<'a>, in_prime: bool) {
        let (arity, body, outer) = match c {
            SummaryCallable::Global(id) => match self.solver.input.program.ops.get(*id) {
                Some(op) => (op.params.len(), &op.body, None),
                None => {
                    self.reads_all = true;
                    return;
                }
            },
            SummaryCallable::Lambda(l, lenv) => (l.params as usize, &l.body, lenv.clone()),
            SummaryCallable::Let(def, denv) => (def.params.len(), &def.body, denv.clone()),
        };
        let inner = self.push(&outer, vec![SummaryBound::Dummy; arity]);
        self.visit_nested(body, &inner, in_prime);
    }

    fn visit_call(
        &mut self,
        c: &SummaryCallable<'a>,
        args: &'a [Expr],
        env: &SummaryEnv<'a>,
        in_prime: bool,
    ) {
        let (params, body, outer): (&[u32], &'a Expr, SummaryEnv<'a>) = match c {
            SummaryCallable::Global(id) => match self.solver.input.program.ops.get(*id) {
                Some(op) => (&op.params, &op.body, None),
                None => {
                    self.reads_all = true;
                    return;
                }
            },
            SummaryCallable::Lambda(l, lenv) => {
                if args.len() != l.params as usize {
                    self.reads_all = true;
                    return;
                }
                let slots = args
                    .iter()
                    .map(|a| SummaryBound::Lazy(a, env.clone()))
                    .collect();
                let inner = self.push(lenv, slots);
                self.visit_nested(&l.body, &inner, in_prime);
                return;
            }
            SummaryCallable::Let(def, denv) => (&def.params, &def.body, denv.clone()),
        };
        if args.len() != params.len() {
            self.reads_all = true;
            return;
        }
        let mut slots = Vec::with_capacity(args.len());
        for (&arity, a) in params.iter().zip(args) {
            if arity == 0 {
                slots.push(SummaryBound::Lazy(a, env.clone()));
            } else {
                let Some(op) = Self::resolve_callable(a, env) else {
                    self.reads_all = true;
                    return;
                };
                slots.push(SummaryBound::Op(op));
            }
        }
        let inner = self.push(&outer, slots);
        self.visit_nested(body, &inner, in_prime);
    }

    fn resolve_callable(a: &'a Expr, env: &SummaryEnv<'a>) -> Option<SummaryCallable<'a>> {
        match OperatorSource::of(a)? {
            OperatorSource::Global(id) => Some(SummaryCallable::Global(id)),
            OperatorSource::Lambda(l) => Some(SummaryCallable::Lambda(l, env.clone())),
            OperatorSource::Local(slot) => match summary_lookup(env, slot)? {
                (SummaryBound::Op(c), _) => Some(c),
                (SummaryBound::Let(def), at) => Some(SummaryCallable::Let(def, at)),
                (SummaryBound::Dummy | SummaryBound::Param(_) | SummaryBound::Lazy(..), _) => None,
            },
        }
    }
}

/// Unique memoization identity for frames inside [`PrimedWalk`]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum EnvKey {
    Empty,
    Spec(FrameId),
    Local(u64),
}

/// Lexical environment walked by [`PrimedWalk`]: either an existing `Spec` frame chain or a
/// synthetic frame with a unique local id for memoization
#[derive(Clone)]
enum WalkEnv<'a> {
    Spec(Env<'a>),
    Local(Rc<LocalFrame<'a>>),
}

struct LocalFrame<'a> {
    id: u64,
    slots: Vec<WalkBound<'a>>,
    next: WalkEnv<'a>,
}

#[derive(Clone)]
enum WalkBound<'a> {
    Dummy,
    Lazy(&'a Expr, WalkEnv<'a>),
    Let(&'a LetDef),
    Op(WalkCallable<'a>),
}

#[derive(Clone)]
enum WalkCallable<'a> {
    Global(OpId),
    Lambda(&'a warpspec_sema::hir::Lambda, WalkEnv<'a>),
    Let(&'a LetDef, WalkEnv<'a>),
}

impl<'a> WalkEnv<'a> {
    fn key(&self) -> Option<EnvKey> {
        match self {
            WalkEnv::Spec(None) => Some(EnvKey::Empty),
            WalkEnv::Spec(Some(f)) => f.id().map(EnvKey::Spec),
            WalkEnv::Local(f) => Some(EnvKey::Local(f.id)),
        }
    }

    fn lookup(&self, slot: LocalSlot) -> Option<(WalkBound<'a>, WalkEnv<'a>)> {
        let mut at = self.clone();
        let mut depth = slot.depth;
        loop {
            match at {
                WalkEnv::Spec(env) => {
                    let (b, frame_env) = lookup(
                        &env,
                        LocalSlot {
                            depth,
                            idx: slot.idx,
                        },
                    )?;
                    let wb = match b {
                        Bound::Val(_) => WalkBound::Dummy,
                        Bound::Lazy(scoped) => {
                            WalkBound::Lazy(scoped.expr, WalkEnv::Spec(scoped.env))
                        }
                        Bound::Let(def) => WalkBound::Let(def),
                        Bound::Op(Callable::Global(id)) => WalkBound::Op(WalkCallable::Global(id)),
                        Bound::Op(Callable::Lambda(l, lenv)) => {
                            WalkBound::Op(WalkCallable::Lambda(l, WalkEnv::Spec(lenv)))
                        }
                        Bound::Op(Callable::Let(def, denv)) => {
                            WalkBound::Op(WalkCallable::Let(def, WalkEnv::Spec(denv)))
                        }
                    };
                    return Some((wb, WalkEnv::Spec(frame_env)));
                }
                WalkEnv::Local(frame) => {
                    if depth == 0 {
                        let b = frame.slots.get(slot.idx as usize)?.clone();
                        return Some((b, WalkEnv::Local(frame)));
                    }
                    depth -= 1;
                    at = frame.next.clone();
                }
            }
        }
    }
}

/// Expression-directed walk computing which `st.primed` slots a cached local can observe,
/// applying cached [`OpPrimedSummary`] entries in O(arity) for global first-order calls
struct PrimedWalk<'a, 'b> {
    spec: &'b mut Spec<'a>,
    primed_len: usize,
    slots: Vec<usize>,
    visited: HashSet<(ExprId, EnvKey, bool)>,
    active_calls: Vec<(ExprId, bool)>,
    next_local: u64,
    steps: usize,
    opaque: bool,
}

impl<'a> PrimedWalk<'a, '_> {
    fn push(&mut self, env: &WalkEnv<'a>, slots: Vec<WalkBound<'a>>) -> WalkEnv<'a> {
        let id = self.next_local;
        self.next_local = self.next_local.checked_add(1).expect("walk frame overflow");
        WalkEnv::Local(Rc::new(LocalFrame {
            id,
            slots,
            next: env.clone(),
        }))
    }

    fn let_frame(&mut self, g: &'a LetGroup, env: &WalkEnv<'a>) -> WalkEnv<'a> {
        self.push(env, g.defs.iter().map(WalkBound::Let).collect())
    }

    fn visit(&mut self, e: &'a Expr, env: &WalkEnv<'a>, in_prime: bool) {
        if self.opaque {
            return;
        }
        self.steps += 1;
        if self.steps > PRIMED_WALK_LIMIT {
            self.opaque = true;
            return;
        }
        if let Some(key) = env.key()
            && !self.visited.insert((e.id(), key, in_prime))
        {
            return;
        }
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_)
            | ExprKind::Enabled(_) => {}
            ExprKind::Var(v) => {
                if in_prime {
                    self.slots.push(v.index());
                }
            }
            ExprKind::Primed(v) => {
                self.slots.push(v.index());
            }
            ExprKind::Fresh(f) => {
                if in_prime && (f.slot as usize) < self.primed_len {
                    self.slots.push(f.slot as usize);
                }
                self.visit(&f.sub, env, in_prime);
            }
            ExprKind::Prime(x) | ExprKind::Unchanged(x) => {
                self.visit(x, env, true);
            }
            ExprKind::SquareAct(a, v) | ExprKind::AngleAct(a, v) => {
                self.visit(a, env, in_prime);
                self.visit(v, env, true);
            }
            ExprKind::Label(x) | ExprKind::Not(x) | ExprKind::Field(x, _) => {
                self.visit(x, env, in_prime);
            }
            ExprKind::If(c, a, b) => {
                self.visit(c, env, in_prime);
                self.visit(a, env, in_prime);
                self.visit(b, env, in_prime);
            }
            ExprKind::Case(arms, other) => {
                for (g, v) in arms {
                    self.visit(g, env, in_prime);
                    self.visit(v, env, in_prime);
                }
                if let Some(o) = other {
                    self.visit(o, env, in_prime);
                }
            }
            ExprKind::And(xs)
            | ExprKind::Or(xs)
            | ExprKind::SetEnum(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Product(xs)
            | ExprKind::Builtin(_, xs) => {
                for x in xs {
                    self.visit(x, env, in_prime);
                }
            }
            ExprKind::Implies(a, b)
            | ExprKind::Equiv(a, b)
            | ExprKind::Eq(a, b)
            | ExprKind::Neq(a, b)
            | ExprKind::In(a, b)
            | ExprKind::NotIn(a, b)
            | ExprKind::FuncSet(a, b) => {
                self.visit(a, env, in_prime);
                self.visit(b, env, in_prime);
            }
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => {
                for (_, x) in fs {
                    self.visit(x, env, in_prime);
                }
            }
            ExprKind::App(f, args) => {
                self.visit(f, env, in_prime);
                for a in args {
                    self.visit(a, env, in_prime);
                }
            }
            ExprKind::Let(g, body) => {
                let inner = self.let_frame(g, env);
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Quant(_, binds, body)
            | ExprKind::SetMap(body, binds)
            | ExprKind::FuncCons(binds, body) => {
                let mut inner = env.clone();
                for b in binds {
                    self.visit(&b.set, env, in_prime);
                    let count = if b.tuple { b.n as usize } else { 1 };
                    inner = self.push(&inner, vec![WalkBound::Dummy; count]);
                }
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.visit(&b.set, env, in_prime);
                let count = if b.tuple { b.n as usize } else { 1 };
                let inner = self.push(env, vec![WalkBound::Dummy; count]);
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Except(f, ups) => {
                self.visit(f, env, in_prime);
                let inner = self.push(env, vec![WalkBound::Dummy]);
                for (path, x) in ups {
                    for el in path {
                        if let PathEl::Idx(ix) = el {
                            for a in ix {
                                self.visit(a, env, in_prime);
                            }
                        }
                    }
                    self.visit(x, &inner, in_prime);
                }
            }
            ExprKind::Local(slot) => match env.lookup(*slot) {
                None => self.opaque = true,
                Some((WalkBound::Dummy, _)) => {}
                Some((WalkBound::Lazy(x, x_env), _)) => {
                    self.visit(x, &x_env, in_prime);
                }
                Some((WalkBound::Let(def), at)) if def.params.is_empty() => {
                    self.visit(&def.body, &at, in_prime);
                }
                Some((WalkBound::Let(def), at)) => {
                    let inner = self.push(&at, vec![WalkBound::Dummy; def.params.len()]);
                    self.visit_nested(&def.body, &inner, in_prime);
                }
                Some((WalkBound::Op(c), _)) => {
                    self.visit_callable_unknown_args(&c, in_prime);
                }
            },
            ExprKind::Call(op, args) => {
                self.visit_global_call(*op, args, env, in_prime);
            }
            ExprKind::CallLocal(slot, args) => match env.lookup(*slot) {
                Some((WalkBound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                    self.visit(&def.body, &at, in_prime);
                }
                Some((WalkBound::Let(def), at)) => {
                    self.visit_call(&WalkCallable::Let(def, at), args, env, in_prime);
                }
                Some((WalkBound::Op(c), _)) => {
                    self.visit_call(&c, args, env, in_prime);
                }
                Some((WalkBound::Lazy(x, x_env), _)) if args.is_empty() => {
                    self.visit(x, &x_env, in_prime);
                }
                Some((WalkBound::Dummy, _)) if args.is_empty() => {}
                Some((WalkBound::Lazy(..) | WalkBound::Dummy, _)) | None => self.opaque = true,
            },
            ExprKind::Lambda(l) => {
                let inner = self.push(env, vec![WalkBound::Dummy; l.params as usize]);
                self.visit_nested(&l.body, &inner, in_prime);
            }
            ExprKind::OpRef(id) => {
                let is_first_order = self
                    .spec
                    .input
                    .program
                    .ops
                    .get(*id)
                    .is_some_and(first_order_summarizable);
                if is_first_order {
                    let s = self.spec.op_primed_summary(*id, in_prime);
                    if s.reads_all {
                        self.opaque = true;
                    } else {
                        self.slots.extend(s.direct_slots);
                    }
                } else {
                    self.visit_callable_unknown_args(&WalkCallable::Global(*id), in_prime);
                }
            }
            ExprKind::Compose(..) | ExprKind::Temporal(..) => {
                self.opaque = true;
            }
        }
    }

    fn visit_global_call(&mut self, op: OpId, args: &'a [Expr], env: &WalkEnv<'a>, in_prime: bool) {
        let Some(def) = self.spec.input.program.ops.get(op) else {
            self.opaque = true;
            return;
        };
        if args.len() != def.params.len() {
            self.opaque = true;
            return;
        }
        if first_order_summarizable(def) {
            let s = self.spec.op_primed_summary(op, in_prime);
            if s.reads_all {
                self.opaque = true;
                return;
            }
            self.slots.extend(s.direct_slots);
            for (i, a) in args.iter().enumerate() {
                if (s.param_unprimed >> i) & 1 != 0 {
                    self.visit(a, env, false);
                }
                if (s.param_primed >> i) & 1 != 0 {
                    self.visit(a, env, true);
                }
            }
            return;
        }
        self.visit_call(&WalkCallable::Global(op), args, env, in_prime);
    }

    fn visit_nested(&mut self, body: &'a Expr, body_env: &WalkEnv<'a>, in_prime: bool) {
        let depth = self
            .active_calls
            .iter()
            .filter(|&&k| k == (body.id(), in_prime))
            .count();
        if depth >= MAX_LOCAL_CALL_NESTING {
            self.opaque = true;
            return;
        }
        self.active_calls.push((body.id(), in_prime));
        self.visit(body, body_env, in_prime);
        self.active_calls.pop();
    }

    fn visit_callable_unknown_args(&mut self, c: &WalkCallable<'a>, in_prime: bool) {
        let (arity, body, outer) = match c {
            WalkCallable::Global(id) => match self.spec.input.program.ops.get(*id) {
                Some(op) => (op.params.len(), &op.body, WalkEnv::Spec(None)),
                None => {
                    self.opaque = true;
                    return;
                }
            },
            WalkCallable::Lambda(l, lenv) => (l.params as usize, &l.body, lenv.clone()),
            WalkCallable::Let(def, denv) => (def.params.len(), &def.body, denv.clone()),
        };
        let inner = self.push(&outer, vec![WalkBound::Dummy; arity]);
        self.visit_nested(body, &inner, in_prime);
    }

    fn visit_call(
        &mut self,
        c: &WalkCallable<'a>,
        args: &'a [Expr],
        env: &WalkEnv<'a>,
        in_prime: bool,
    ) {
        let (params, body, outer): (&[u32], &'a Expr, WalkEnv<'a>) = match c {
            WalkCallable::Global(id) => match self.spec.input.program.ops.get(*id) {
                Some(op) => (&op.params, &op.body, WalkEnv::Spec(None)),
                None => {
                    self.opaque = true;
                    return;
                }
            },
            WalkCallable::Lambda(l, lenv) => {
                if args.len() != l.params as usize {
                    self.opaque = true;
                    return;
                }
                let slots = args
                    .iter()
                    .map(|a| WalkBound::Lazy(a, env.clone()))
                    .collect();
                let inner = self.push(lenv, slots);
                self.visit_nested(&l.body, &inner, in_prime);
                return;
            }
            WalkCallable::Let(def, denv) => (&def.params, &def.body, denv.clone()),
        };
        if args.len() != params.len() {
            self.opaque = true;
            return;
        }
        let mut slots = Vec::with_capacity(args.len());
        for (&arity, a) in params.iter().zip(args) {
            if arity == 0 {
                slots.push(WalkBound::Lazy(a, env.clone()));
            } else {
                let Some(op) = Self::resolve_callable(a, env) else {
                    self.opaque = true;
                    return;
                };
                slots.push(WalkBound::Op(op));
            }
        }
        let inner = self.push(&outer, slots);
        self.visit_nested(body, &inner, in_prime);
    }

    fn resolve_callable(a: &'a Expr, env: &WalkEnv<'a>) -> Option<WalkCallable<'a>> {
        match OperatorSource::of(a)? {
            OperatorSource::Global(id) => Some(WalkCallable::Global(id)),
            OperatorSource::Lambda(l) => Some(WalkCallable::Lambda(l, env.clone())),
            OperatorSource::Local(slot) => match env.lookup(slot)? {
                (WalkBound::Op(c), _) => Some(c),
                (WalkBound::Let(def), at) => Some(WalkCallable::Let(def, at)),
                (WalkBound::Dummy | WalkBound::Lazy(..), _) => None,
            },
        }
    }
}

/// The operators and frames one walk has followed
#[derive(Default)]
struct Seen {
    ops: HashSet<OpId>,
    frames: HashSet<FrameId>,
}

/// How many places of `a` go on with the rest of the path
fn ends(a: &Action) -> usize {
    match a {
        Action::Disabled | Action::Raise(_) | Action::Generate(_) => 0,
        Action::Found => 1,
        Action::Do(_, rest) => ends(rest),
        Action::If { then, els, .. } => ends(then).saturating_add(ends(els)),
        Action::Choose(xs) => xs.iter().map(ends).fold(0, usize::saturating_add),
        Action::ForEach { body, .. } => ends(body),
    }
}

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::Arc;

    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
    use warpspec_sema::hir::ExprKind;

    use super::OpPrimedSummary;
    use crate::pipeline::analysis::analyze;
    use crate::pipeline::control::{PollState, Polling, Unbounded};
    use crate::pipeline::schema::infer_schema;
    use crate::pipeline::specialize::env::{Bound, PrimedDeps, Scoped};
    use crate::pipeline::specialize::{MAX_UNROLL, Mode, Spec, St};
    use crate::pipeline::types::{
        CompileOptions, CompileRequest, CompileTarget, CoreVal, EffectGrant,
    };

    fn run_with_spec<R>(
        name: &str,
        tla: &str,
        cfg: &str,
        f: impl for<'a> FnOnce(&mut Spec<'a>) -> R,
    ) -> R {
        let dir = tempfile::tempdir().unwrap();
        let tla_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        fs::write(&tla_path, tla).unwrap();
        fs::write(&cfg_path, cfg).unwrap();
        let snap = startup(
            &tla_path,
            &cfg_path,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| {
                Ok(match outcome {
                    StartupOutcome::Ready(ready) => Arc::clone(ready.snapshot().unwrap()),
                    StartupOutcome::Settled(report) => {
                        panic!("expected Ready startup, got settled: {:?}", report.verdict)
                    }
                })
            },
        )
        .unwrap();
        let req = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let input = snap.compiler_input(req).expect("compiler input");
        let facts = analyze(&input, CompileOptions::default()).expect("analyze");
        let laid = infer_schema(facts).expect("infer_schema");
        let state = PollState::default();
        let control = Polling::new(&Unbounded, &state);
        let mut spec = Spec::new(laid.program(), laid.plan(), MAX_UNROLL, control);
        f(&mut spec)
    }

    #[test]
    fn nested_same_operator_call_outer_outer_x_prime_tracks_primed_slot() {
        let tla = r#"---- MODULE NestedOuter ----
EXTENDS Naturals
VARIABLES x, y
Inner(a) == LET d == a + 1 IN d + d
Outer(e) == Inner(e)
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = Outer(Outer(x'))
====
"#;
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        run_with_spec("NestedOuter", tla, cfg, |spec| {
            let inner_id = spec
                .input
                .program
                .ops
                .iter()
                .find(|(_, op)| op.name == "Inner")
                .map(|(id, _)| id)
                .unwrap();
            let outer_id = spec
                .input
                .program
                .ops
                .iter()
                .find(|(_, op)| op.name == "Outer")
                .map(|(id, _)| id)
                .unwrap();
            let next_id = spec
                .input
                .program
                .ops
                .iter()
                .find(|(_, op)| op.name == "Next")
                .map(|(id, _)| id)
                .unwrap();

            // extract `Outer(x')` from `y' = Outer(Outer(x'))`
            let ExprKind::And(conjuncts) = &spec.input.program.ops[next_id].body.kind else {
                panic!("expected Next conjunction");
            };
            let ExprKind::Eq(_, outer_call) = &conjuncts[1].kind else {
                panic!("expected y' = Outer(Outer(x'))");
            };
            let ExprKind::Call(_, outer_args) = &outer_call.kind else {
                panic!("expected outer Call");
            };
            let inner_outer_call = &outer_args[0];

            // build the exact lexical frame of `LET d == a + 1` inside the outer `Outer(Outer(x'))`
            let outer_env = spec.push_env(
                &None,
                vec![Bound::Lazy(Scoped {
                    expr: inner_outer_call,
                    env: None,
                })],
            );
            let ExprKind::Call(_, inner_args) = &spec.input.program.ops[outer_id].body.kind else {
                panic!("expected Outer -> Inner call");
            };
            let inner_env = spec.push_env(
                &None,
                vec![Bound::Lazy(Scoped {
                    expr: &inner_args[0],
                    env: outer_env,
                })],
            );
            let ExprKind::Let(group, _) = &spec.input.program.ops[inner_id].body.kind else {
                panic!("expected LET d in Inner");
            };
            let d_env = spec.let_env(group, &inner_env);
            let d_body = &group.defs[0].body;

            let one = CoreVal::Static(spec.tree.int(1));
            let st = St {
                mode: Mode::Next,
                primed: vec![Some(one.clone()), None],
            };
            let deps = spec.primed_deps(d_body, &d_env, &st);
            assert_eq!(
                deps,
                PrimedDeps::Slots {
                    slots: vec![(0, Some(one))],
                    changing: false,
                }
            );
        });
    }

    #[test]
    fn recursive_operator_summaries_distinguish_unprimed_and_primed_reads() {
        let tla = r#"---- MODULE RecSummary ----
EXTENDS Naturals
VARIABLES x, y
RECURSIVE Rec(_), RecPrimed(_)
Rec(n) == IF n = 0 THEN 0 ELSE Rec(n - 1)
RecPrimed(n) == IF n = 0 THEN x' ELSE RecPrimed(n - 1)
PrimeArg(a, b) == a' + b
Init == x = 0 /\ y = 0
Next == x' = 1 - x /\ y' = Rec(2) + RecPrimed(1) + PrimeArg(x, y)
====
"#;
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        run_with_spec("RecSummary", tla, cfg, |spec| {
            let rec_id = spec
                .input
                .program
                .ops
                .iter()
                .find(|(_, op)| op.name == "Rec")
                .map(|(id, _)| id)
                .unwrap();
            let rec_primed_id = spec
                .input
                .program
                .ops
                .iter()
                .find(|(_, op)| op.name == "RecPrimed")
                .map(|(id, _)| id)
                .unwrap();
            let prime_arg_id = spec
                .input
                .program
                .ops
                .iter()
                .find(|(_, op)| op.name == "PrimeArg")
                .map(|(id, _)| id)
                .unwrap();

            assert_eq!(
                spec.op_primed_summary(rec_id, false),
                OpPrimedSummary {
                    direct_slots: Vec::new(),
                    param_unprimed: 0b1,
                    param_primed: 0,
                    reads_all: false,
                }
            );
            assert_eq!(
                spec.op_primed_summary(rec_primed_id, false),
                OpPrimedSummary {
                    direct_slots: vec![0],
                    param_unprimed: 0b1,
                    param_primed: 0,
                    reads_all: false,
                }
            );
            assert_eq!(
                spec.op_primed_summary(prime_arg_id, false),
                OpPrimedSummary {
                    direct_slots: Vec::new(),
                    param_unprimed: 0b10,
                    param_primed: 0b01,
                    reads_all: false,
                }
            );
        });
    }
}
