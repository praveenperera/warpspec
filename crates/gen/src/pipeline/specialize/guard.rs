//! Guards with several branches, whose continuation would otherwise be written once for each
//!
//! TLC walks a disjunction in an action as alternatives and goes on with the rest of the path
//! from each that holds. Where the guard only tests the state every one of them goes on alike,
//! so what matters is how many hold: one at most, or, for an ENABLED, whether any does

use std::collections::HashSet;
use std::rc::Rc;

use warpspec_sema::evaluation::OperatorSource;
use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpId, PathEl};

use super::action::{Cont, one_path};
use super::env::{
    Bound, Callable, Env, FrameId, PrimedDeps, Scoped, let_frame_untracked, lookup, push_untracked,
};
use super::{Halt, Mode, R, Spec, St};
use crate::pipeline::core_ir::{Action, CoreVal, Seek, action_needs_runtime, action_raises};

/// Upper bound on AST nodes visited while determining a cached local's primed dependencies
const PRIMED_WALK_LIMIT: usize = 4096;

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
            ExprKind::Call(id, _) if !op(*id, seen) => return false,
            ExprKind::OpRef(id) if !op(*id, seen) => return false,
            _ => {}
        }
        let mut plain = true;
        e.each_child(&mut |x| plain = plain && self.unprimed(x, seen));
        plain
    }

    /// Whether no name `env` holds stands for a part of a successor
    fn unprimed_names(&self, env: &Env<'a>, seen: &mut Seen) -> bool {
        let mut at = env.as_ref();
        while let Some(frame) = at {
            if let Some(id) = frame.id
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

    /// Which primed variable slots `expr` in `env` can read under `st.mode`, so cached locals
    /// that read no primed variables stay valid across unrelated primed assignments and
    /// `self.changing` transitions
    pub(super) fn primed_deps(&self, expr: &'a Expr, env: &Env<'a>, st: &St) -> PrimedDeps {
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
            active: Vec::new(),
            steps: 0,
            saw_primed_form: false,
            saw_cycle: false,
            opaque: false,
            dummy: Bound::Val(CoreVal::Static(self.tree.bool(false))),
        };
        walk.visit(expr, env, in_prime);
        if walk.opaque || (walk.saw_cycle && (walk.saw_primed_form || !walk.slots.is_empty())) {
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

/// Expression-directed walk computing which `st.primed` slots a cached local can observe
struct PrimedWalk<'a, 'b> {
    spec: &'b Spec<'a>,
    primed_len: usize,
    slots: Vec<usize>,
    visited: HashSet<(ExprId, Option<FrameId>, bool)>,
    active: Vec<(ExprId, bool)>,
    steps: usize,
    saw_primed_form: bool,
    saw_cycle: bool,
    opaque: bool,
    dummy: Bound<'a>,
}

impl<'a> PrimedWalk<'a, '_> {
    fn visit(&mut self, e: &'a Expr, env: &Env<'a>, in_prime: bool) {
        if self.opaque {
            return;
        }
        self.steps += 1;
        if self.steps > PRIMED_WALK_LIMIT {
            self.opaque = true;
            return;
        }
        // memoize only when the innermost frame is tracked (or empty), since synthetic call
        // frames created during this walk share `id == None` across distinct argument bindings
        let tracked = match env {
            None => Some(None),
            Some(f) => f.id.map(Some),
        };
        if let Some(frame_id) = tracked
            && !self.visited.insert((e.id(), frame_id, in_prime))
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
                    self.saw_primed_form = true;
                    self.slots.push(v.index());
                }
            }
            ExprKind::Primed(v) => {
                self.saw_primed_form = true;
                self.slots.push(v.index());
            }
            ExprKind::Fresh(f) => {
                if in_prime {
                    self.saw_primed_form = true;
                    if (f.slot as usize) < self.primed_len {
                        self.slots.push(f.slot as usize);
                    }
                }
                self.visit(&f.sub, env, in_prime);
            }
            ExprKind::Prime(x) | ExprKind::Unchanged(x) => {
                self.saw_primed_form = true;
                self.visit(x, env, true);
            }
            ExprKind::SquareAct(a, v) | ExprKind::AngleAct(a, v) => {
                self.saw_primed_form = true;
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
                let inner = let_frame_untracked(g, env);
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Quant(_, binds, body)
            | ExprKind::SetMap(body, binds)
            | ExprKind::FuncCons(binds, body) => {
                let mut inner = env.clone();
                for b in binds {
                    self.visit(&b.set, env, in_prime);
                    let count = if b.tuple { b.n as usize } else { 1 };
                    inner = push_untracked(&inner, vec![self.dummy.clone(); count]);
                }
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.visit(&b.set, env, in_prime);
                let count = if b.tuple { b.n as usize } else { 1 };
                let inner = push_untracked(env, vec![self.dummy.clone(); count]);
                self.visit(body, &inner, in_prime);
            }
            ExprKind::Except(f, ups) => {
                self.visit(f, env, in_prime);
                let inner = push_untracked(env, vec![self.dummy.clone()]);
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
            ExprKind::Local(slot) => match lookup(env, *slot) {
                None => self.opaque = true,
                Some((Bound::Val(_), _)) => {}
                Some((Bound::Lazy(scoped), _)) => {
                    self.visit_body(scoped.expr, &scoped.env, &[], env, in_prime);
                }
                Some((Bound::Let(def), at)) if def.params.is_empty() => {
                    self.visit_body(&def.body, &at, &[], env, in_prime);
                }
                Some((Bound::Let(def), at)) => {
                    let inner = push_untracked(&at, vec![self.dummy.clone(); def.params.len()]);
                    self.visit_body(&def.body, &inner, &[], env, in_prime);
                }
                Some((Bound::Op(c), _)) => {
                    self.visit_callable_unknown_args(&c, in_prime);
                }
            },
            ExprKind::Call(op, args) => {
                self.visit_call(&Callable::Global(*op), args, env, in_prime);
            }
            ExprKind::CallLocal(slot, args) => match lookup(env, *slot) {
                Some((Bound::Let(def), at)) if def.params.is_empty() && args.is_empty() => {
                    self.visit_body(&def.body, &at, &[], env, in_prime);
                }
                Some((Bound::Let(def), at)) => {
                    self.visit_call(&Callable::Let(def, at), args, env, in_prime);
                }
                Some((Bound::Op(c), _)) => {
                    self.visit_call(&c, args, env, in_prime);
                }
                Some((Bound::Lazy(scoped), _)) if args.is_empty() => {
                    self.visit_body(scoped.expr, &scoped.env, &[], env, in_prime);
                }
                Some((Bound::Val(_), _)) if args.is_empty() => {}
                Some((Bound::Lazy(_) | Bound::Val(_), _)) | None => self.opaque = true,
            },
            ExprKind::Lambda(l) => {
                let inner = push_untracked(env, vec![self.dummy.clone(); l.params as usize]);
                self.visit_body(&l.body, &inner, &[], env, in_prime);
            }
            ExprKind::OpRef(id) => {
                self.visit_callable_unknown_args(&Callable::Global(*id), in_prime);
            }
            ExprKind::Compose(..) | ExprKind::Temporal(..) => {
                self.opaque = true;
            }
        }
    }

    fn visit_body(
        &mut self,
        body: &'a Expr,
        body_env: &Env<'a>,
        call_args: &'a [Expr],
        call_env: &Env<'a>,
        in_prime: bool,
    ) {
        if self.active.contains(&(body.id(), in_prime)) {
            self.saw_cycle = true;
            for a in call_args {
                self.visit(a, call_env, in_prime);
            }
            return;
        }
        self.active.push((body.id(), in_prime));
        self.visit(body, body_env, in_prime);
        self.active.pop();
    }

    fn visit_callable_unknown_args(&mut self, c: &Callable<'a>, in_prime: bool) {
        let (arity, body, outer) = match c {
            Callable::Global(id) => match self.spec.input.program.ops.get(*id) {
                Some(op) => (op.params.len(), &op.body, None),
                None => {
                    self.opaque = true;
                    return;
                }
            },
            Callable::Lambda(l, lenv) => (l.params as usize, &l.body, lenv.clone()),
            Callable::Let(def, denv) => (def.params.len(), &def.body, denv.clone()),
        };
        let inner = push_untracked(&outer, vec![self.dummy.clone(); arity]);
        self.visit_body(body, &inner, &[], &outer, in_prime);
    }

    fn visit_call(&mut self, c: &Callable<'a>, args: &'a [Expr], env: &Env<'a>, in_prime: bool) {
        let (params, body, outer): (&[u32], &'a Expr, Env<'a>) = match c {
            Callable::Global(id) => match self.spec.input.program.ops.get(*id) {
                Some(op) => (&op.params, &op.body, None),
                None => {
                    self.opaque = true;
                    return;
                }
            },
            Callable::Lambda(l, lenv) => {
                if args.len() != l.params as usize {
                    self.opaque = true;
                    return;
                }
                let slots = args
                    .iter()
                    .map(|a| {
                        Bound::Lazy(Scoped {
                            expr: a,
                            env: env.clone(),
                        })
                    })
                    .collect();
                let inner = push_untracked(lenv, slots);
                self.visit_body(&l.body, &inner, args, env, in_prime);
                return;
            }
            Callable::Let(def, denv) => (&def.params, &def.body, denv.clone()),
        };
        if args.len() != params.len() {
            self.opaque = true;
            return;
        }
        let mut slots = Vec::with_capacity(args.len());
        for (&arity, a) in params.iter().zip(args) {
            if arity == 0 {
                slots.push(Bound::Lazy(Scoped {
                    expr: a,
                    env: env.clone(),
                }));
            } else {
                let Some(op) = Self::resolve_callable(a, env) else {
                    self.opaque = true;
                    return;
                };
                slots.push(Bound::Op(op));
            }
        }
        let inner = push_untracked(&outer, slots);
        self.visit_body(body, &inner, args, env, in_prime);
    }

    fn resolve_callable(a: &'a Expr, env: &Env<'a>) -> Option<Callable<'a>> {
        match OperatorSource::of(a)? {
            OperatorSource::Global(id) => Some(Callable::Global(id)),
            OperatorSource::Lambda(l) => Some(Callable::Lambda(l, env.clone())),
            OperatorSource::Local(slot) => match lookup(env, slot)? {
                (Bound::Op(c), _) => Some(c),
                (Bound::Let(def), at) => Some(Callable::Let(def, at)),
                (Bound::Val(_) | Bound::Lazy(_), _) => None,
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
