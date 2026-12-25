//! Guesses the [`Shape`] of every state variable by running Init and Next over shapes until
//! nothing grows
//!
//! The run follows the resolved program, not TLC's evaluation order: an argument is read once
//! before its call, the alternatives of a disjunction are joined, and a failed test only
//! narrows what the names in it may hold. A wrong guess costs a run its answer, never the
//! answer its truth (see [`super::shape`])

use std::collections::HashMap;
use std::rc::Rc;

use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, Lambda, LetDef, LetGroup, Literal, LocalSlot, OpId,
    PathEl, VarId,
};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::{CanonValue, Node};

use super::callgraph::kept;
use super::search::{Capture, SearchPlan};
use super::shape::{MAX_SET_BITS, Shape, ShapeId, Shapes, Span};
use super::{FoldMethod, LayoutHints};
use crate::pipeline::control::{Halt, Polling};
use crate::pipeline::symmetry::Group;

/// Rounds over Next before a growing range is moved out to a constant the model names
const EXACT_ROUNDS: usize = 4;

/// Rounds over Next before a growing range is left open
const STEP_ROUNDS: usize = 16;

/// Rounds over Next before the shapes are taken as they are
const MAX_ROUNDS: usize = 48;

/// Rounds that narrow what widening overshot
const NARROW_ROUNDS: usize = 3;

/// Members of a known set a body is run for one at a time
const EACH_MEMBER: usize = 256;

/// Calls nested before their arguments lose their known values
const EXACT_DEPTH: u32 = 24;

/// Calls nested before their result is given up on
const MAX_DEPTH: u32 = 64;

/// The place of a frame of local names in [`Infer::frames`]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct EnvId(u32);

/// What a local name stands for
#[derive(Clone)]
enum Slot<'a> {
    Shape(ShapeId),
    /// An argument that reads a next state, read again at each use
    Lazy(&'a Expr, EnvId),
    Let(&'a LetDef),
    Op(Callee<'a>),
}

#[derive(Clone, Copy)]
enum Callee<'a> {
    Global(OpId),
    Lambda(&'a Lambda, EnvId),
    Let(&'a LetDef, EnvId),
}

/// What identifies a slot, so equal frames are one frame
#[derive(Clone, PartialEq, Eq, Hash)]
enum SlotKey {
    Shape(ShapeId),
    Expr(ExprId, EnvId),
    Let(ExprId),
    Global(OpId),
}

struct Frame<'a> {
    slots: Rc<[Slot<'a>]>,
    next: EnvId,
}

/// Where an expression is read: its names, and the shapes of the variables in the current
/// and the next state, each a tuple shape
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Cx {
    env: EnvId,
    now: ShapeId,
    next: ShapeId,
    init: bool,
}

/// Domain a universally quantified bound ranges over while `assume` walks its body
#[derive(Clone)]
enum UnivDomain<'a> {
    Set(Vec<CanonValue>),
    IntRange(i64, i64),
    DomainOf(&'a Expr),
}

#[derive(Clone)]
struct UnivBind<'a> {
    env: EnvId,
    idx: u32,
    domain: Option<UnivDomain<'a>>,
    may_be_empty: bool,
}

pub(super) struct Infer<'a, 'c> {
    input: &'a CompilerInput<'a>,
    s: Shapes<'a>,
    control: Polling<'c>,
    /// The stop the control asked for, after which every result is thrown away
    halted: Option<Halt>,
    frames: Vec<Frame<'a>>,
    env_ids: HashMap<(EnvId, Option<ExprId>, Vec<SlotKey>), EnvId>,
    memo: HashMap<(ExprId, Cx), ShapeId>,
    acted: HashMap<(ExprId, Cx), Option<ShapeId>>,
    /// The keys of `memo` in the order they were added, so a round of a recursion can be undone
    log: Vec<(ExprId, Cx)>,
    /// Bodies being read, each with the result its recursive uses are given
    active: HashMap<(ExprId, Cx), (ShapeId, bool)>,
    /// Universally quantified bindings in scope during `assume`, each recording whether its
    /// domain may be empty
    univ: Vec<UnivBind<'a>>,
    depth: u32,
    steps: Vec<i64>,
}

const ROOT: EnvId = EnvId(0);

/// The shapes of the state variables `input`'s search generates
pub(super) fn infer<'a>(
    input: &'a CompilerInput<'a>,
    search: &SearchPlan<'a>,
    symmetry: Option<&Group>,
    control: Polling<'_>,
) -> Result<LayoutHints<'a>, Halt> {
    let mut run = Infer {
        input,
        s: Shapes::new(&input.startup.tree),
        control,
        halted: None,
        frames: vec![Frame {
            slots: Rc::new([]),
            next: ROOT,
        }],
        env_ids: HashMap::new(),
        memo: HashMap::new(),
        acted: HashMap::new(),
        log: Vec::new(),
        active: HashMap::new(),
        univ: Vec::new(),
        depth: 0,
        steps: steps(input),
    };
    let (states, exact_states) = run.search(search);
    let mut vars = run.parts(states);
    let mut exact_vars = run.parts(exact_states);
    if let Some(group) = symmetry {
        vars = vars.into_iter().map(|v| run.s.closed(v, group)).collect();
        exact_vars = exact_vars
            .into_iter()
            .map(|v| run.s.closed(v, group))
            .collect();
    }
    let states = run.state(vars.clone());
    let view = input.plan.view.as_ref().map(|view| {
        let read = Cx {
            env: ROOT,
            now: states,
            next: states,
            init: false,
        };
        run.eval(view, read)
    });
    match run.halted {
        Some(halt) => Err(halt),
        None => Ok(LayoutHints {
            shapes: run.s,
            vars,
            exact_vars,
            view,
        }),
    }
}

/// The integers the model names, with their neighbors: where a growing count is likely to end
fn steps(input: &CompilerInput<'_>) -> Vec<i64> {
    fn visit(e: &Expr, out: &mut Vec<i64>) {
        if let ExprKind::Lit(Literal::Int(i)) = e.kind {
            out.extend([i.saturating_sub(1), i, i.saturating_add(1)]);
        }
        e.each_child(&mut |c| visit(c, out));
    }
    let mut out = vec![-1, 0, 1];
    for (_, op) in input.program.ops.iter().filter(|(_, op)| !op.library) {
        visit(&op.body, &mut out);
    }
    for v in input.startup.cfg.iter().flatten() {
        match v.node() {
            Node::Int(i) => out.extend([i64::from(i) - 1, i64::from(i), i64::from(i) + 1]),
            Node::Set(xs) => out.push(i64::try_from(xs.len()).unwrap_or(i64::MAX)),
            _ => {}
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

impl<'a> Infer<'a, '_> {
    /// Every state the search generates, paired with the states observed before widening
    fn search(&mut self, search: &SearchPlan<'a>) -> (ShapeId, ShapeId) {
        let vars = self.input.program.vars.len();
        let none = self.state(vec![Shapes::BOTTOM; vars]);
        let start = Cx {
            env: ROOT,
            now: none,
            next: none,
            init: true,
        };
        let first = self.act(search.init, start).unwrap_or(none);
        let first_kept = self.kept(first, none);
        let actions: Vec<(&'a Expr, EnvId)> = (search.actions.iter())
            .map(|a| (a.root.expr, self.captured(&a.frames)))
            .collect();
        let (mut all, mut kept) = (first, first_kept);
        let mut exact = first;
        for round in 0..MAX_ROUNDS {
            let made = self.round(&actions, kept, none);
            all = self.join_states(all, made);
            if round < EXACT_ROUNDS {
                exact = self.cover_states(exact, made);
            }
            let reached = self.kept(made, kept);
            let grown = self.widened(kept, reached, round);
            if grown == kept || self.halted.is_some() {
                break;
            }
            kept = grown;
        }
        // widening jumps past a bound a guard holds, which one more look from inside it finds
        for _ in 0..NARROW_ROUNDS {
            let made = self.round(&actions, kept, none);
            let reached = self.kept(made, kept);
            let narrowed = self.join_states(first_kept, reached);
            all = self.join_states(first, made);
            if narrowed == kept || self.halted.is_some() {
                break;
            }
            kept = narrowed;
        }
        (all, exact)
    }

    fn round(&mut self, actions: &[(&'a Expr, EnvId)], now: ShapeId, none: ShapeId) -> ShapeId {
        let mut made = none;
        for (e, env) in actions {
            let cx = Cx {
                env: *env,
                now,
                next: none,
                init: false,
            };
            if let Some(next) = self.act(e, cx) {
                made = self.join_states(made, next);
            }
        }
        made
    }

    /// The states of `made` the search goes on from: the constraints keep them, and no
    /// invariant stops at them
    fn kept(&mut self, made: ShapeId, from: ShapeId) -> ShapeId {
        let checks = &self.input.checks;
        let mut cx = Cx {
            env: ROOT,
            now: made,
            next: made,
            init: true,
        };
        let kept = checks.constraints.iter().map(|c| c.expr);
        for e in kept.chain(checks.invariants.iter().map(|c| c.expr)) {
            match self.assume(e, true, cx, 0) {
                Some(within) => cx = within,
                None => return made,
            }
        }
        let mut step = Cx {
            env: ROOT,
            now: from,
            next: cx.next,
            init: false,
        };
        for c in &checks.action_constraints {
            match self.assume(c.expr, true, step, 0) {
                Some(within) => step = within,
                None => return made,
            }
        }
        step.next
    }

    fn widened(&mut self, old: ShapeId, new: ShapeId, round: usize) -> ShapeId {
        if round < EXACT_ROUNDS {
            return self.join_states(old, new);
        }
        let steps = match round < STEP_ROUNDS {
            true => self.steps.clone(),
            false => Vec::new(),
        };
        let (old, new) = (self.parts(old), self.parts(new));
        let parts = old
            .iter()
            .zip(new)
            .map(|(o, n)| self.s.widen(*o, n, &steps))
            .collect();
        self.state(parts)
    }

    // states

    fn state(&mut self, vars: Vec<ShapeId>) -> ShapeId {
        self.s.add(Shape::Tuple(vars.into()))
    }

    fn parts(&self, state: ShapeId) -> Vec<ShapeId> {
        match self.s.get(state) {
            Shape::Tuple(xs) => xs.to_vec(),
            _ => Vec::new(),
        }
    }

    fn var(&self, state: ShapeId, v: VarId) -> ShapeId {
        match self.s.get(state) {
            Shape::Tuple(xs) => xs.get(v.index()).copied().unwrap_or(Shapes::DYNAMIC),
            _ => Shapes::DYNAMIC,
        }
    }

    fn set_var(&mut self, state: ShapeId, v: VarId, shape: ShapeId) -> ShapeId {
        let mut parts = self.parts(state);
        if let Some(slot) = parts.get_mut(v.index()) {
            *slot = shape;
        }
        self.state(parts)
    }

    fn join_states(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
        if a == b {
            return a;
        }
        let (xs, ys) = (self.parts(a), self.parts(b));
        let parts = xs.iter().zip(ys).map(|(x, y)| self.s.join(*x, y)).collect();
        self.state(parts)
    }

    fn cover_states(&mut self, a: ShapeId, b: ShapeId) -> ShapeId {
        if a == b {
            return a;
        }
        let (xs, ys) = (self.parts(a), self.parts(b));
        let parts = xs
            .iter()
            .zip(ys)
            .map(|(x, y)| self.s.cover(*x, y))
            .collect();
        self.state(parts)
    }

    /// The state an assignment writes
    fn read(&self, v: VarId, cx: Cx) -> ShapeId {
        self.var(if cx.init { cx.next } else { cx.now }, v)
    }

    // names

    fn push(&mut self, next: EnvId, slots: Vec<Slot<'a>>) -> EnvId {
        self.push_tagged(next, None, slots)
    }

    fn push_tagged(&mut self, next: EnvId, tag: Option<ExprId>, slots: Vec<Slot<'a>>) -> EnvId {
        let keys: Vec<SlotKey> = slots
            .iter()
            .map(|s| match s {
                Slot::Shape(id) => SlotKey::Shape(*id),
                Slot::Lazy(e, env) => SlotKey::Expr(e.id(), *env),
                Slot::Let(d) => SlotKey::Let(d.body.id()),
                Slot::Op(Callee::Global(op)) => SlotKey::Global(*op),
                Slot::Op(Callee::Lambda(l, env)) => SlotKey::Expr(l.body.id(), *env),
                Slot::Op(Callee::Let(d, env)) => SlotKey::Expr(d.body.id(), *env),
            })
            .collect();
        if let Some(id) = self.env_ids.get(&(next, tag, keys.clone())) {
            return *id;
        }
        let id = EnvId(u32::try_from(self.frames.len()).unwrap_or(ROOT.0));
        self.frames.push(Frame {
            slots: slots.into(),
            next,
        });
        self.env_ids.insert((next, tag, keys), id);
        id
    }

    fn let_frame(&mut self, g: &'a LetGroup, env: EnvId) -> EnvId {
        self.push(env, g.defs.iter().map(Slot::Let).collect())
    }

    fn captured(&mut self, frames: &[Capture<'a>]) -> EnvId {
        frames.iter().fold(ROOT, |env, frame| match frame {
            Capture::Values(vs) => {
                let slots = vs
                    .iter()
                    .map(|v| Slot::Shape(self.s.value((*v).clone())))
                    .collect();
                self.push(env, slots)
            }
            Capture::Definitions(g) => self.let_frame(g, env),
        })
    }

    fn lookup(&self, env: EnvId, slot: LocalSlot) -> Option<(Slot<'a>, EnvId)> {
        let mut at = env;
        for _ in 0..slot.depth {
            at = self.frames.get(at.0 as usize)?.next;
        }
        let frame = self.frames.get(at.0 as usize)?;
        Some((frame.slots.get(slot.idx as usize)?.clone(), at))
    }

    /// `env` with the shape `slot` holds replaced
    fn replaced(&mut self, env: EnvId, slot: LocalSlot, shape: ShapeId) -> EnvId {
        let Some(frame) = self.frames.get(env.0 as usize) else {
            return env;
        };
        let (mut slots, next) = (frame.slots.to_vec(), frame.next);
        match slot.depth.checked_sub(1) {
            Some(depth) => {
                let next = self.replaced(next, LocalSlot { depth, ..slot }, shape);
                self.push(next, slots)
            }
            None => {
                if let Some(at) = slots.get_mut(slot.idx as usize) {
                    *at = Slot::Shape(shape);
                }
                self.push(next, slots)
            }
        }
    }

    fn callee(&self, e: &'a Expr, env: EnvId) -> Option<Callee<'a>> {
        match &e.kind {
            ExprKind::OpRef(op) => Some(Callee::Global(*op)),
            ExprKind::Lambda(l) => Some(Callee::Lambda(l, env)),
            ExprKind::Local(slot) => match self.lookup(env, *slot)? {
                (Slot::Op(c), _) => Some(c),
                (Slot::Let(d), at) => Some(Callee::Let(d, at)),
                (Slot::Shape(_) | Slot::Lazy(..), _) => None,
            },
            _ => None,
        }
    }

    /// The body of `c` and the frames it reads its arguments in
    fn enter(&mut self, c: Callee<'a>, args: &'a [Expr], cx: Cx) -> Option<(&'a Expr, Cx)> {
        let (body, arities, outer): (&'a Expr, Vec<u32>, EnvId) = match c {
            Callee::Global(id) => {
                let op = &self.input.program.ops[id];
                (&op.body, op.params.clone(), ROOT)
            }
            Callee::Lambda(l, env) => (&l.body, vec![0; l.params as usize], env),
            Callee::Let(d, env) => (&d.body, d.params.clone(), env),
        };
        if arities.len() != args.len() {
            return None;
        }
        // a name for a variable, which the definition may prime
        let named = |s: &mut Self, a| s.target(a, Cx { init: true, ..cx }, 0).is_some();
        let mut slots = Vec::with_capacity(args.len());
        for (arity, a) in arities.into_iter().zip(args) {
            slots.push(if arity > 0 {
                Slot::Op(self.callee(a, cx.env)?)
            } else if named(self, a) || reads_next(a, cx.init) {
                Slot::Lazy(a, cx.env)
            } else {
                let mut shape = self.eval(a, cx);
                if self.depth > EXACT_DEPTH {
                    shape = self.s.open(shape);
                }
                Slot::Shape(shape)
            });
        }
        let env = match slots.is_empty() {
            true => outer,
            false => self.push(outer, slots),
        };
        Some((body, Cx { env, ..cx }))
    }

    fn enter_shapes(&mut self, c: Callee<'a>, args: Vec<ShapeId>) -> (&'a Expr, EnvId) {
        let (body, outer): (&'a Expr, EnvId) = match c {
            Callee::Global(id) => (&self.input.program.ops[id].body, ROOT),
            Callee::Lambda(l, env) => (&l.body, env),
            Callee::Let(d, env) => (&d.body, env),
        };
        (
            body,
            self.push(outer, args.into_iter().map(Slot::Shape).collect()),
        )
    }

    // values

    /// The result of a definition's body, a recursive one read until its result settles
    fn body(&mut self, e: &'a Expr, cx: Cx) -> ShapeId {
        let key = (e.id(), cx);
        if let Some(id) = self.memo.get(&key) {
            return *id;
        }
        if let Some((assumed, used)) = self.active.get_mut(&key) {
            *used = true;
            return *assumed;
        }
        if self.depth >= MAX_DEPTH {
            return Shapes::DYNAMIC;
        }
        self.depth += 1;
        let mut assumed = Shapes::BOTTOM;
        let start = self.log.len();
        for _ in 0..8 {
            self.active.insert(key, (assumed, false));
            let got = self.eval(e, cx);
            let used = self.active.remove(&key).is_some_and(|(_, used)| used);
            let grown = self.s.join(assumed, got);
            if !used || grown == assumed {
                assumed = grown;
                break;
            }
            assumed = grown;
            for stale in self.log.split_off(start) {
                self.memo.remove(&stale);
            }
        }
        self.depth -= 1;
        self.memo.insert(key, assumed);
        self.log.push(key);
        assumed
    }

    fn eval(&mut self, e: &'a Expr, cx: Cx) -> ShapeId {
        if self.halted.is_some() {
            return Shapes::BOTTOM;
        }
        if let Err(halt) = self.control.tick() {
            self.halted = Some(halt);
            return Shapes::BOTTOM;
        }
        let key = (e.id(), cx);
        if let Some(id) = self.memo.get(&key) {
            return *id;
        }
        let out = self.eval_kind(e, cx);
        self.memo.insert(key, out);
        self.log.push(key);
        out
    }

    fn eval_kind(&mut self, e: &'a Expr, cx: Cx) -> ShapeId {
        match &e.kind {
            ExprKind::Lit(Literal::Bool(b)) => self.s.bool(*b),
            ExprKind::Lit(Literal::Int(i)) => self.s.int(Span::new(*i, *i)),
            ExprKind::Lit(Literal::Str(n)) => self.string(self.input.program.names.text(*n)),
            ExprKind::Const(c) => match self.input.startup.cfg.get(c.index()) {
                Some(Ok(v)) => self.s.value(v.clone()),
                Some(Err(_)) | None => Shapes::DYNAMIC,
            },
            ExprKind::EvalError(_) => Shapes::BOTTOM,
            ExprKind::Unsupported(_) | ExprKind::Lambda(_) | ExprKind::OpRef(_) => Shapes::DYNAMIC,
            ExprKind::Fresh(f) => self.eval(&f.sub, cx),
            ExprKind::Label(x) => self.eval(x, cx),
            ExprKind::Local(slot) | ExprKind::CallLocal(slot, _) => {
                let args: &'a [Expr] = match &e.kind {
                    ExprKind::CallLocal(_, args) => args,
                    _ => &[],
                };
                match self.lookup(cx.env, *slot) {
                    Some((Slot::Shape(s), _)) => s,
                    Some((Slot::Lazy(x, env), _)) => self.eval(x, Cx { env, ..cx }),
                    Some((Slot::Let(d), at)) => self.call(Callee::Let(d, at), args, cx),
                    Some((Slot::Op(c), _)) => self.call(c, args, cx),
                    None => Shapes::DYNAMIC,
                }
            }
            ExprKind::Var(v) => self.read(*v, cx),
            ExprKind::Primed(v) => self.var(cx.next, *v),
            ExprKind::Prime(x) => self.eval(x, Cx { now: cx.next, ..cx }),
            ExprKind::Call(op, args) => {
                if kept(self.input, *op)
                    && let Some(Some(Ok(v))) = self.input.startup.memos.get(op.index())
                {
                    return self.s.value(v.clone());
                }
                self.call(Callee::Global(*op), args, cx)
            }
            ExprKind::Builtin(b, args) => self.builtin(*b, args, cx),
            ExprKind::And(xs) => self.junction(true, xs, cx),
            ExprKind::Or(xs) => self.junction(false, xs, cx),
            ExprKind::Not(x) => {
                let x = self.eval(x, cx);
                match self.s.truth(x) {
                    Some(b) => self.s.bool(!b),
                    None => self.s.booleans(),
                }
            }
            ExprKind::Eq(a, b) | ExprKind::Neq(a, b) => {
                let (a, b) = (self.eval(a, cx), self.eval(b, cx));
                let known = match (self.s.known(a), self.s.known(b)) {
                    (Some(x), Some(y)) => Some(x == y),
                    _ => None,
                };
                let same = match known {
                    Some(same) => Some(same),
                    None if a != Shapes::BOTTOM
                        && b != Shapes::BOTTOM
                        && self.s.meet(a, b) == Shapes::BOTTOM =>
                    {
                        Some(false)
                    }
                    None => None,
                };
                self.maybe(same.map(|s| s == matches!(e.kind, ExprKind::Eq(..))))
            }
            ExprKind::In(x, set) | ExprKind::NotIn(x, set) => {
                let (x, set) = (self.eval(x, cx), self.eval(set, cx));
                let inside = match (self.s.known(x), self.s.known(set).map(CanonValue::node)) {
                    (Some(x), Some(Node::Set(xs))) => Some(xs.contains(x)),
                    _ => None,
                };
                self.maybe(inside.map(|b| b == matches!(e.kind, ExprKind::In(..))))
            }
            ExprKind::If(c, a, b) => {
                let taken = self.eval(c, cx);
                let taken = self.s.truth(taken);
                let mut out = Shapes::BOTTOM;
                for (arm, holds) in [(a, true), (b, false)] {
                    if taken != Some(!holds)
                        && let Some(cx) = self.assume(c, holds, cx, 0)
                    {
                        let v = self.eval(arm, cx);
                        out = self.s.join(out, v);
                    }
                }
                out
            }
            ExprKind::Case(arms, other) => {
                let mut out = Shapes::BOTTOM;
                for (p, x) in arms {
                    let taken = self.eval(p, cx);
                    let taken = self.s.truth(taken);
                    if taken != Some(false)
                        && let Some(cx) = self.assume(p, true, cx, 0)
                    {
                        let v = self.eval(x, cx);
                        out = self.s.join(out, v);
                    }
                    if taken == Some(true) {
                        return out;
                    }
                }
                match other {
                    Some(o) => {
                        let v = self.eval(o, cx);
                        self.s.join(out, v)
                    }
                    None => out,
                }
            }
            ExprKind::Let(g, body) => {
                let env = self.let_frame(g, cx.env);
                self.eval(body, Cx { env, ..cx })
            }
            ExprKind::Quant(forall, binds, body) => self.quant(*forall, binds, body, cx),
            ExprKind::Choose(b, body) => self.choose(b, body, cx),
            ExprKind::SetEnum(xs) => {
                let xs: Vec<ShapeId> = xs.iter().map(|x| self.eval(x, cx)).collect();
                self.enumeration(xs)
            }
            ExprKind::SetFilter(b, p) => self.filter(b, p, cx),
            ExprKind::SetMap(body, binds) => match self.contexts(binds, cx) {
                Some(envs) => {
                    let xs = envs
                        .into_iter()
                        .map(|env| self.eval(body, Cx { env, ..cx }))
                        .collect();
                    self.enumeration(xs)
                }
                None => {
                    let env = self.bind(binds, cx);
                    let elem = self.eval(body, Cx { env, ..cx });
                    self.s.set(elem, None)
                }
            },
            ExprKind::FuncCons(binds, body) => self.function(binds, body, cx),
            ExprKind::FuncSet(d, r) => {
                let (d, r) = (self.eval(d, cx), self.eval(r, cx));
                let r = self.s.elem(r);
                let f = match self.members(d) {
                    Some(keys) if self.s.known(d).is_some() => {
                        let vals = vec![r; keys.len()];
                        self.s.function(keys, vals)
                    }
                    Some(keys) => self.s.map(keys, r),
                    None => Shapes::DYNAMIC,
                };
                self.s.set(f, None)
            }
            ExprKind::Record(fs) => {
                let fields: Vec<_> = fs.iter().map(|(n, x)| (*n, self.eval(x, cx))).collect();
                self.record(fields)
            }
            ExprKind::RecordSet(fs) => {
                let mut fields = Vec::with_capacity(fs.len());
                for (n, x) in fs {
                    let set = self.eval(x, cx);
                    fields.push((*n, self.s.elem(set)));
                }
                let r = self.record(fields);
                self.s.set(r, None)
            }
            ExprKind::Except(f, ups) => {
                let mut f = self.eval(f, cx);
                for (path, x) in ups {
                    f = self.except(f, path, x, cx);
                }
                f
            }
            ExprKind::App(f, args) => self.app(f, args, cx),
            ExprKind::Field(r, n) => {
                let r = self.eval(r, cx);
                let key = self.string(self.input.program.names.text(*n));
                self.s.apply(r, key)
            }
            ExprKind::Tuple(xs) => {
                let xs = xs.iter().map(|x| self.eval(x, cx)).collect();
                self.tuple(xs)
            }
            ExprKind::Product(xs) => {
                let mut parts = Vec::with_capacity(xs.len());
                for x in xs {
                    let set = self.eval(x, cx);
                    parts.push(self.s.elem(set));
                }
                let t = self.tuple(parts);
                self.s.set(t, None)
            }
            ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Enabled(_)
            | ExprKind::Temporal(..) => self.s.booleans(),
        }
    }

    fn string(&mut self, text: &str) -> ShapeId {
        let tree = self.s.tree;
        match tree.names().get(text).map(|n| tree.str(n)) {
            Some(Ok(v)) => self.s.value(v),
            Some(Err(_)) | None => Shapes::DYNAMIC,
        }
    }

    fn maybe(&mut self, b: Option<bool>) -> ShapeId {
        match b {
            Some(b) => self.s.bool(b),
            None => self.s.booleans(),
        }
    }

    fn record(&mut self, fields: Vec<(warpspec_sema::hir::Name, ShapeId)>) -> ShapeId {
        let row = fields
            .into_iter()
            .map(|(n, s)| (Rc::from(self.input.program.names.text(n)), s))
            .collect();
        self.s.record(row)
    }

    fn tuple(&mut self, xs: Vec<ShapeId>) -> ShapeId {
        if xs.contains(&Shapes::BOTTOM) {
            return Shapes::BOTTOM;
        }
        if let Some(vs) = self.known_all(&xs)
            && let Ok(v) = self.s.tree.seq(vs)
        {
            return self.s.value(v);
        }
        self.s.add(Shape::Tuple(xs.into()))
    }

    fn known_all(&self, xs: &[ShapeId]) -> Option<Vec<CanonValue>> {
        xs.iter().map(|x| self.s.known(*x).cloned()).collect()
    }

    fn enumeration(&mut self, xs: Vec<ShapeId>) -> ShapeId {
        if let Some(vs) = self.known_all(&xs)
            && let Ok(v) = self.s.tree.set(vs)
        {
            return self.s.value(v);
        }
        let card = u32::try_from(xs.len()).ok();
        let elem = self.s.join_all(xs);
        self.s.set(elem, card)
    }

    /// The members of a set, its own where it is known and all it may have elsewhere
    fn members(&mut self, set: ShapeId) -> Option<Vec<CanonValue>> {
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node) {
            return Some(xs.to_vec());
        }
        let elem = self.s.elem(set);
        let listed = self.s.list(elem, MAX_SET_BITS)?;
        self.s.sorted(listed)
    }

    fn call(&mut self, c: Callee<'a>, args: &'a [Expr], cx: Cx) -> ShapeId {
        match self.enter(c, args, cx) {
            Some((body, cx)) => self.body(body, cx),
            None => Shapes::DYNAMIC,
        }
    }

    fn junction(&mut self, and: bool, xs: &'a [Expr], cx: Cx) -> ShapeId {
        let mut cx = cx;
        let mut known = true;
        for x in xs {
            let v = self.eval(x, cx);
            if !self.s.may_be_bool(v) {
                return Shapes::BOTTOM;
            }
            match self.s.truth(v) {
                Some(b) if b != and => return self.s.bool(b),
                Some(_) => {}
                None => known = false,
            }
            match self.assume(x, and, cx, 0) {
                Some(within) => cx = within,
                None => return self.s.bool(!and),
            }
        }
        self.maybe(known.then_some(and))
    }

    /// The frames of each context of `binds`, where every domain is known and small
    fn contexts(&mut self, binds: &'a [Bind], cx: Cx) -> Option<Vec<EnvId>> {
        let mut envs = vec![cx.env];
        let mut prev = None;
        for b in binds {
            let set = match prev {
                Some(set) if b.shares_set => set,
                _ => self.eval(&b.set, cx),
            };
            prev = Some(set);
            let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node) else {
                return None;
            };
            let xs = xs.to_vec();
            if envs.len().saturating_mul(xs.len()) > EACH_MEMBER {
                return None;
            }
            let mut inner = Vec::with_capacity(envs.len() * xs.len());
            for env in envs {
                for x in &xs {
                    let x = self.s.value(x.clone());
                    inner.push(self.bind_one(b, x, env));
                }
            }
            envs = inner;
        }
        Some(envs)
    }

    fn bind(&mut self, binds: &'a [Bind], cx: Cx) -> EnvId {
        let mut env = cx.env;
        let mut prev = None;
        for b in binds {
            let set = match prev {
                Some(set) if b.shares_set => set,
                _ => self.eval(&b.set, cx),
            };
            prev = Some(set);
            let x = self.s.elem(set);
            env = self.bind_one(b, x, env);
        }
        env
    }

    fn bind_one(&mut self, b: &Bind, x: ShapeId, env: EnvId) -> EnvId {
        self.bind_one_tagged(b, x, env, None)
    }

    fn bind_one_tagged(&mut self, b: &Bind, x: ShapeId, env: EnvId, tag: Option<ExprId>) -> EnvId {
        if !b.tuple {
            return self.push_tagged(env, tag, vec![Slot::Shape(x)]);
        }
        let slots = (1..=b.n)
            .map(|i| {
                let key = self.s.int(Span::new(i.into(), i.into()));
                Slot::Shape(self.s.apply(x, key))
            })
            .collect();
        self.push_tagged(env, tag, slots)
    }

    fn quant(&mut self, forall: bool, binds: &'a [Bind], body: &'a Expr, cx: Cx) -> ShapeId {
        let Some(envs) = self.contexts(binds, cx) else {
            return self.s.booleans();
        };
        let mut known = true;
        for env in envs {
            let v = self.eval(body, Cx { env, ..cx });
            match self.s.truth(v) {
                Some(b) if b != forall => return self.s.bool(b),
                Some(_) => {}
                None => known = false,
            }
        }
        self.maybe(known.then_some(forall))
    }

    /// The shape the one name `b` binds has where `p` holds, none where it never does
    fn admitted(&mut self, b: &Bind, x: ShapeId, p: &'a Expr, cx: Cx) -> Option<(ShapeId, bool)> {
        let env = self.bind_one(b, x, cx.env);
        let v = self.eval(p, Cx { env, ..cx });
        let sure = self.s.truth(v);
        if sure == Some(false) {
            return None;
        }
        let within = self.assume(p, true, Cx { env, ..cx }, 0)?;
        let x = match (b.tuple, self.frames.get(within.env.0 as usize)) {
            (false, Some(f)) => match f.slots.first() {
                Some(Slot::Shape(s)) => *s,
                _ => x,
            },
            _ => x,
        };
        Some((x, sure == Some(true)))
    }

    fn choose(&mut self, b: &'a Bind, body: &'a Expr, cx: Cx) -> ShapeId {
        let set = self.eval(&b.set, cx);
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node)
            && xs.len() <= EACH_MEMBER
        {
            let xs = xs.to_vec();
            let mut out = Shapes::BOTTOM;
            for x in xs {
                let x = self.s.value(x);
                if let Some((x, sure)) = self.admitted(b, x, body, cx) {
                    out = self.s.join(out, x);
                    if sure {
                        break;
                    }
                }
            }
            return out;
        }
        let elem = self.s.elem(set);
        self.admitted(b, elem, body, cx)
            .map_or(Shapes::BOTTOM, |(x, _)| x)
    }

    fn filter(&mut self, b: &'a Bind, p: &'a Expr, cx: Cx) -> ShapeId {
        let set = self.eval(&b.set, cx);
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node)
            && xs.len() <= EACH_MEMBER
        {
            let xs = xs.to_vec();
            let (mut held, mut all_sure) = (Vec::new(), true);
            for x in xs {
                let v = self.s.value(x);
                if let Some((x, sure)) = self.admitted(b, v, p, cx) {
                    held.push(x);
                    all_sure &= sure;
                }
            }
            if all_sure {
                return self.enumeration(held);
            }
            let card = u32::try_from(held.len()).ok();
            let elem = self.s.join_all(held);
            return self.s.set(elem, card);
        }
        let opened = self.s.open(set);
        let card = match self.s.get(opened) {
            Shape::Set { card, .. } => *card,
            _ => None,
        };
        let elem = self.s.elem(set);
        let elem = self
            .admitted(b, elem, p, cx)
            .map_or(Shapes::BOTTOM, |(x, _)| x);
        self.s.set(elem, card)
    }

    fn function(&mut self, binds: &'a [Bind], body: &'a Expr, cx: Cx) -> ShapeId {
        if let Some(envs) = self.contexts(binds, cx) {
            let keys = self.keys(binds, cx);
            let vals: Vec<ShapeId> = envs
                .into_iter()
                .map(|env| self.eval(body, Cx { env, ..cx }))
                .collect();
            return match keys {
                Some(keys) if keys.len() == vals.len() => self.s.function(keys, vals),
                _ => Shapes::DYNAMIC,
            };
        }
        let env = self.bind(binds, cx);
        let val = self.eval(body, Cx { env, ..cx });
        if let [b] = binds
            && let ExprKind::Builtin(BuiltinId::Range, ends) = &b.set.kind
            && let [lo, hi] = ends.as_slice()
            && matches!(lo.kind, ExprKind::Lit(Literal::Int(1)))
        {
            let hi = self.eval(hi, cx);
            let len = self.s.span(hi).and_then(|s| s.hi);
            return self.s.add(Shape::Seq {
                elem: val,
                len: len.map(|n| u32::try_from(n.max(0)).unwrap_or(u32::MAX)),
            });
        }
        let fixed = binds.iter().all(|b| {
            let set = self.eval(&b.set, cx);
            self.s.known(set).is_some()
        });
        match self.keys(binds, cx) {
            Some(keys) if fixed => {
                let vals = vec![val; keys.len()];
                self.s.function(keys, vals)
            }
            Some(keys) => self.s.map(keys, val),
            None => Shapes::DYNAMIC,
        }
    }

    /// The keys of a constructor over `binds`, the first bound varying slowest as
    /// [`Self::contexts`] lists them
    fn keys(&mut self, binds: &'a [Bind], cx: Cx) -> Option<Vec<CanonValue>> {
        let mut rows: Vec<Vec<CanonValue>> = vec![Vec::new()];
        for b in binds {
            let set = self.eval(&b.set, cx);
            let xs = self.members(set)?;
            if rows.len().saturating_mul(xs.len()) > MAX_SET_BITS {
                return None;
            }
            rows = rows
                .iter()
                .flat_map(|row| {
                    xs.iter().map(move |x| {
                        let mut row = row.clone();
                        row.push(x.clone());
                        row
                    })
                })
                .collect();
        }
        rows.into_iter()
            .map(|mut row| match row.len() {
                1 => row.pop(),
                _ => self.s.tree.seq(row).ok(),
            })
            .collect()
    }

    fn key(&mut self, args: &'a [Expr], cx: Cx) -> ShapeId {
        let mut keys: Vec<ShapeId> = args.iter().map(|a| self.eval(a, cx)).collect();
        match keys.len() {
            1 => keys.remove(0),
            _ => self.tuple(keys),
        }
    }

    /// `f[args]`, a constructor's body read for the key alone, as TLC reads it
    fn app(&mut self, f: &'a Expr, args: &'a [Expr], cx: Cx) -> ShapeId {
        let key = self.key(args, cx);
        if let Some((bind, body, env)) = self.constructor(f, cx.env, 32)
            && let Some(env) = self.bind_key(bind, key, env, args.len())
        {
            return self.body(body, Cx { env, ..cx });
        }
        let f = self.eval(f, cx);
        self.s.apply(f, key)
    }

    fn bind_key(
        &mut self,
        binds: &'a [Bind],
        key: ShapeId,
        env: EnvId,
        args: usize,
    ) -> Option<EnvId> {
        if let [b] = binds {
            return Some(self.bind_one(b, key, env));
        }
        if binds.len() != args {
            return None;
        }
        let mut env = env;
        for (i, b) in (1i64..).zip(binds) {
            let at = self.s.int(Span::new(i, i));
            let x = self.s.apply(key, at);
            env = self.bind_one(b, x, env);
        }
        Some(env)
    }

    /// The constructor `f` is written as, with the frames it is written in
    fn constructor(
        &mut self,
        f: &'a Expr,
        env: EnvId,
        depth: u32,
    ) -> Option<(&'a [Bind], &'a Expr, EnvId)> {
        let depth = depth.checked_sub(1)?;
        match &f.kind {
            ExprKind::FuncCons(binds, body) => Some((binds, body, env)),
            ExprKind::Label(x) => self.constructor(x, env, depth),
            ExprKind::Let(g, body) => {
                let env = self.let_frame(g, env);
                self.constructor(body, env, depth)
            }
            ExprKind::Local(slot) => match self.lookup(env, *slot)? {
                (Slot::Let(d), at) if d.params.is_empty() => self.constructor(&d.body, at, depth),
                (Slot::Lazy(x, env), _) => self.constructor(x, env, depth),
                (Slot::Let(_) | Slot::Shape(_) | Slot::Op(_), _) => None,
            },
            ExprKind::Call(op, args) if args.is_empty() && !kept(self.input, *op) => {
                self.constructor(&self.input.program.ops[*op].body, ROOT, depth)
            }
            _ => None,
        }
    }

    fn except(&mut self, f: ShapeId, path: &'a [PathEl], x: &'a Expr, cx: Cx) -> ShapeId {
        let Some((el, rest)) = path.split_first() else {
            let env = self.push(cx.env, vec![Slot::Shape(f)]);
            return self.eval(x, Cx { env, ..cx });
        };
        let key = match el {
            PathEl::Field(n) => self.string(self.input.program.names.text(*n)),
            PathEl::Idx(ix) => self.key(ix, cx),
        };
        let old = self.s.apply(f, key);
        let new = self.except(old, rest, x, cx);
        self.s.updated(f, key, new)
    }

    fn builtin(&mut self, b: BuiltinId, args: &'a [Expr], cx: Cx) -> ShapeId {
        use BuiltinId as B;
        if let Some(method) = FoldMethod::of(b) {
            return self.fold(method, args, cx);
        }
        if let (B::SelectSeq, [s, _]) = (b, args) {
            let s = self.eval(s, cx);
            let (elem, len) = self.s.run(s);
            return self.s.add(Shape::Seq { elem, len });
        }
        if let (B::BagMethod(BagCheck::Union), [operand, _]) = (b, args) {
            let op_shape = self.eval(operand, cx);
            if let Some(Node::Set(bags)) = self.s.known(op_shape).map(CanonValue::node)
                && bags.len() >= 2
                && bag_union_has_non_int_overlap(self.s.tree, bags)
            {
                return Shapes::BOTTOM;
            }
        }
        let xs: Vec<ShapeId> = args.iter().map(|a| self.eval(a, cx)).collect();
        self.s.builtin(b, &xs)
    }

    fn fold(&mut self, method: FoldMethod, args: &'a [Expr], cx: Cx) -> ShapeId {
        let Some((op, rest)) = args.split_first() else {
            return Shapes::DYNAMIC;
        };
        let Some(op) = self.callee(op, cx.env) else {
            return Shapes::DYNAMIC;
        };
        let xs: Vec<ShapeId> = rest.iter().map(|a| self.eval(a, cx)).collect();
        let Some((base, over, _)) = method.operands(&xs) else {
            return Shapes::DYNAMIC;
        };
        let over = self.s.open(*over);
        let item = match self.s.get(over).clone() {
            Shape::Set { elem, .. } => elem,
            Shape::Fun { range, .. } | Shape::Map { range, .. } => range,
            _ => self.s.run(over).0,
        };
        let mut acc = *base;
        for round in 0..STEP_ROUNDS {
            let args = method.arguments(acc, item);
            let (body, env) = self.enter_shapes(op, args);
            let got = self.body(body, Cx { env, ..cx });
            let steps = match round < EXACT_ROUNDS {
                true => self.steps.clone(),
                false => Vec::new(),
            };
            let grown = self.s.widen(acc, got, &steps);
            if grown == acc {
                break;
            }
            acc = grown;
        }
        acc
    }

    // what a test says of the names in it

    /// `cx` where `e` is `holds`, none where it cannot be
    fn assume(&mut self, e: &'a Expr, holds: bool, cx: Cx, depth: u32) -> Option<Cx> {
        if depth > 16 {
            return Some(cx);
        }
        let within = |this: &mut Self, e: &'a Expr, inner: Cx| {
            this.assume(e, holds, inner, depth + 1).map(|got| Cx {
                now: got.now,
                next: got.next,
                ..cx
            })
        };
        match (&e.kind, holds) {
            (ExprKind::Label(x), _) => self.assume(x, holds, cx, depth + 1),
            (ExprKind::Not(x), _) => self.assume(x, !holds, cx, depth + 1),
            (ExprKind::And(xs), true) | (ExprKind::Or(xs), false) => {
                (xs.iter()).try_fold(cx, |cx, x| self.assume(x, holds, cx, depth + 1))
            }
            (ExprKind::Quant(forall, binds, body), _) if *forall == holds => {
                let mut env = cx.env;
                let mut prev: Option<(ShapeId, &'a Expr, EnvId)> = None;
                let mut non_empty = true;
                let saved = self.univ.len();
                for b in binds {
                    let (set, set_expr, set_env) = match prev {
                        Some(p) if b.shares_set => p,
                        _ => (self.eval(&b.set, Cx { env, ..cx }), &b.set, env),
                    };
                    prev = Some((set, set_expr, set_env));
                    let set_cx = Cx { env: set_env, ..cx };
                    let bind_non_empty = self.is_non_empty(set, set_expr, set_cx);
                    non_empty &= bind_non_empty;
                    let domain = (!b.tuple)
                        .then(|| self.univ_domain(set, set_expr, set_cx))
                        .flatten();
                    let x = self.s.elem(set);
                    // tag quantifier frames with the quantifier expression id so an operator
                    // call frame with matching slot shapes never aliases a quantified binder
                    env = self.bind_one_tagged(b, x, env, Some(e.id()));
                    self.univ.push(UnivBind {
                        env,
                        idx: 0,
                        domain,
                        may_be_empty: !bind_non_empty,
                    });
                }
                let res = self.assume(body, holds, Cx { env, ..cx }, depth + 1);
                self.univ.truncate(saved);
                match res {
                    Some(got) => Some(Cx {
                        now: got.now,
                        next: got.next,
                        ..cx
                    }),
                    None if non_empty => None,
                    None => Some(cx),
                }
            }
            (ExprKind::Let(g, body), _) => {
                let env = self.let_frame(g, cx.env);
                let got = self.assume(body, holds, Cx { env, ..cx }, depth + 1)?;
                // the group's own frame is dropped, what the test said of outer names kept
                let env = self
                    .frames
                    .get(got.env.0 as usize)
                    .map_or(cx.env, |f| f.next);
                Some(Cx { env, ..got })
            }
            (ExprKind::Local(slot) | ExprKind::CallLocal(slot, _), _) => {
                match self.lookup(cx.env, *slot) {
                    Some((Slot::Let(d), at)) if d.params.is_empty() && !d.recursive => {
                        within(self, &d.body, Cx { env: at, ..cx })
                    }
                    Some((Slot::Lazy(x, env), _)) => within(self, x, Cx { env, ..cx }),
                    _ => Some(cx),
                }
            }
            (ExprKind::Call(op, args), _)
                if !self.input.program.ops[*op].recursive && !kept(self.input, *op) =>
            {
                match self.enter(Callee::Global(*op), args, cx) {
                    Some((body, inner)) => within(self, body, inner),
                    None => Some(cx),
                }
            }
            (ExprKind::Eq(a, b), true) | (ExprKind::Neq(a, b), false) => {
                let (x, y) = (self.eval(a, cx), self.eval(b, cx));
                let cx = self.narrow(a, y, cx, 0)?;
                self.narrow(b, x, cx, 0)
            }
            (ExprKind::Eq(a, b), false) | (ExprKind::Neq(a, b), true) => {
                let (x, y) = (self.eval(a, cx), self.eval(b, cx));
                let cx = self.without(a, x, y, cx)?;
                self.without(b, y, x, cx)
            }
            (ExprKind::In(a, set), true) | (ExprKind::NotIn(a, set), false) => {
                let set = self.eval(set, cx);
                let elem = self.s.elem(set);
                self.narrow(a, elem, cx, 0)
            }
            (ExprKind::Builtin(b, args), _) => {
                let [x, y] = args.as_slice() else {
                    return Some(cx);
                };
                // `x` below `y`, by at least `gap`
                let (x, y, gap) = match (b, holds) {
                    (BuiltinId::Lt, true) | (BuiltinId::Ge, false) => (x, y, 1),
                    (BuiltinId::Le, true) | (BuiltinId::Gt, false) => (x, y, 0),
                    (BuiltinId::Gt, true) | (BuiltinId::Le, false) => (y, x, 1),
                    (BuiltinId::Ge, true) | (BuiltinId::Lt, false) => (y, x, 0),
                    _ => return Some(cx),
                };
                let (low, high) = (self.eval(x, cx), self.eval(y, cx));
                let (Some(l), Some(h)) = (self.s.span(low), self.s.span(high)) else {
                    return Some(cx);
                };
                let below = self.s.add(Shape::Int(Span {
                    lo: None,
                    hi: h.hi.and_then(|h| h.checked_sub(gap)),
                }));
                let above = self.s.add(Shape::Int(Span {
                    lo: l.lo.and_then(|l| l.checked_add(gap)),
                    hi: None,
                }));
                let cx = self.narrow(x, below, cx, 0)?;
                self.narrow(y, above, cx, 0)
            }
            _ => Some(cx),
        }
    }

    /// `cx` where the name `e` reads is no value `other` is, of the values `mine` it may be
    fn without(&mut self, e: &'a Expr, mine: ShapeId, other: ShapeId, cx: Cx) -> Option<Cx> {
        let Some(v) = self.s.known(other).cloned() else {
            return Some(cx);
        };
        let kept = match (self.s.get(mine).clone(), v.node()) {
            (Shape::Atoms(xs), _) => {
                let kept = xs.iter().filter(|x| **x != v).cloned().collect();
                self.s.atoms(kept)
            }
            // a range loses a value only at its end, as a counter's test of its last value does
            (Shape::Int(Span { lo, hi }), Node::Int(i)) => {
                let i = i64::from(i);
                self.s.int(Span {
                    lo: lo.map(|l| if l == i { l + 1 } else { l }),
                    hi: hi.map(|h| if h == i { h - 1 } else { h }),
                })
            }
            _ => return Some(cx),
        };
        self.narrow(e, kept, cx, 0)
    }

    /// `cx` where the name or part of one `e` reads has only values of `to`
    fn narrow(&mut self, e: &'a Expr, to: ShapeId, cx: Cx, depth: u32) -> Option<Cx> {
        if depth > 16 || to == Shapes::DYNAMIC {
            return Some(cx);
        }
        let old = self.eval(e, cx);
        if old == Shapes::BOTTOM {
            return Some(cx);
        }
        let new = self.s.meet(old, to);
        if new == Shapes::BOTTOM {
            return None;
        }
        if new == old {
            return Some(cx);
        }
        self.hold(e, new, cx, depth)
    }

    /// `cx` where the name or part of one `e` reads holds `new`, a part of what it held
    fn hold(&mut self, e: &'a Expr, new: ShapeId, cx: Cx, depth: u32) -> Option<Cx> {
        if depth > 16 {
            return Some(cx);
        }
        let depth = depth + 1;
        Some(match &e.kind {
            ExprKind::Label(x) => return self.hold(x, new, cx, depth),
            ExprKind::Local(slot) => {
                if self.has_empty_univ() {
                    return Some(cx);
                }
                match self.lookup(cx.env, *slot) {
                    Some((Slot::Shape(_), _)) => Cx {
                        env: self.replaced(cx.env, *slot, new),
                        ..cx
                    },
                    Some((Slot::Lazy(x, env), _)) => {
                        let got = self.hold(x, new, Cx { env, ..cx }, depth)?;
                        Cx { env: cx.env, ..got }
                    }
                    _ => cx,
                }
            }
            ExprKind::Var(v) if !cx.init => {
                if self.has_empty_univ() {
                    return Some(cx);
                }
                Cx {
                    now: self.set_var(cx.now, *v, new),
                    ..cx
                }
            }
            ExprKind::Var(v) | ExprKind::Primed(v) => {
                if self.has_empty_univ() {
                    return Some(cx);
                }
                Cx {
                    next: self.set_var(cx.next, *v, new),
                    ..cx
                }
            }
            ExprKind::App(f, args) => {
                return self.hold_app(f, args, new, cx, depth);
            }
            ExprKind::Field(r, n) => {
                let held = self.eval(r, cx);
                let held = self.s.open(held);
                let Shape::Records(rows) = self.s.get(held).clone() else {
                    return Some(cx);
                };
                let name = self.input.program.names.text(*n);
                let mut kept = Vec::new();
                for row in rows.iter() {
                    // a record without the field stops the run where it is read
                    let Some(at) = row.field(name) else { continue };
                    let at = self.s.meet(at, new);
                    if at != Shapes::BOTTOM {
                        kept.push(super::shape::Row(
                            (row.0.iter())
                                .map(|(m, s)| (m.clone(), if **m == *name { at } else { *s }))
                                .collect(),
                        ));
                    }
                }
                if kept.is_empty() {
                    return None;
                }
                let kept = self.s.add(Shape::Records(kept.into()));
                return self.hold(r, kept, cx, depth);
            }
            ExprKind::Builtin(BuiltinId::Len | BuiltinId::Cardinality, args) => {
                let [x] = args.as_slice() else {
                    return Some(cx);
                };
                let held = self.eval(x, cx);
                let held = self.s.open(held);
                let most = (self.s.span(new).and_then(|s| s.hi)).and_then(|h| h.try_into().ok());
                let less = |n: Option<u32>| n.into_iter().chain(most).min();
                let shape = match *self.s.get(held) {
                    Shape::Seq { elem, len } => {
                        let next_len = less(len);
                        if next_len == len {
                            return Some(cx);
                        }
                        Shape::Seq {
                            elem,
                            len: next_len,
                        }
                    }
                    Shape::Set { elem, card } => {
                        let next_card = less(card);
                        if next_card == card {
                            return Some(cx);
                        }
                        Shape::Set {
                            elem,
                            card: next_card,
                        }
                    }
                    _ => return Some(cx),
                };
                let shape = self.s.add(shape);
                return self.hold(x, shape, cx, depth);
            }
            _ => cx,
        })
    }

    fn is_non_empty(&mut self, set: ShapeId, set_expr: &'a Expr, cx: Cx) -> bool {
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node) {
            return !xs.is_empty();
        }
        if let ExprKind::Builtin(BuiltinId::Range, args) = &strip_label(set_expr).kind
            && let [lo, hi] = args.as_slice()
        {
            let lo_s = self.eval(lo, cx);
            let hi_s = self.eval(hi, cx);
            if let (Some(l), Some(h)) = (
                self.s.span(lo_s).and_then(|s| s.hi),
                self.s.span(hi_s).and_then(|s| s.lo),
            ) {
                return l <= h;
            }
        }
        false
    }

    fn univ_domain(&mut self, set: ShapeId, set_expr: &'a Expr, cx: Cx) -> Option<UnivDomain<'a>> {
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node) {
            return Some(UnivDomain::Set(xs.to_vec()));
        }
        match &strip_label(set_expr).kind {
            ExprKind::Builtin(BuiltinId::Domain, args) if args.len() == 1 => {
                Some(UnivDomain::DomainOf(&args[0]))
            }
            ExprKind::Builtin(BuiltinId::Range, args) if args.len() == 2 => {
                let [lo, hi] = args.as_slice() else {
                    return None;
                };
                if matches!(strip_label(lo).kind, ExprKind::Lit(Literal::Int(1)))
                    && let ExprKind::Builtin(BuiltinId::Len, len_args) = &strip_label(hi).kind
                    && len_args.len() == 1
                {
                    return Some(UnivDomain::DomainOf(&len_args[0]));
                }
                let lo_s = self.eval(lo, cx);
                let hi_s = self.eval(hi, cx);
                let l = self.s.span(lo_s)?;
                let h = self.s.span(hi_s)?;
                match (l.lo, l.hi, h.lo, h.hi) {
                    (Some(a), Some(b), Some(c), Some(d)) if a == b && c == d && a <= c => {
                        Some(UnivDomain::IntRange(a, c))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn has_empty_univ(&self) -> bool {
        self.univ.iter().any(|u| u.may_be_empty)
    }

    fn slot_mentions_local(
        &self,
        slot: LocalSlot,
        env: EnvId,
        extra: u32,
        target_env: EnvId,
        target_idx: u32,
        next: u32,
    ) -> bool {
        let Some(rel) = slot.depth.checked_sub(extra) else {
            return false;
        };
        let Some((bound, at)) = self.lookup(
            env,
            LocalSlot {
                depth: rel,
                idx: slot.idx,
            },
        ) else {
            return false;
        };
        if at == target_env && slot.idx == target_idx {
            return true;
        }
        match bound {
            Slot::Lazy(x, xenv) => {
                self.expr_mentions_local(x, xenv, 0, target_env, target_idx, next)
            }
            Slot::Let(def) => {
                let def_extra = u32::from(!def.params.is_empty());
                self.expr_mentions_local(&def.body, at, def_extra, target_env, target_idx, next)
            }
            Slot::Op(Callee::Lambda(l, lenv)) => {
                self.expr_mentions_local(&l.body, lenv, 1, target_env, target_idx, next)
            }
            Slot::Op(Callee::Let(def, denv)) => {
                let def_extra = u32::from(!def.params.is_empty());
                self.expr_mentions_local(&def.body, denv, def_extra, target_env, target_idx, next)
            }
            Slot::Shape(_) | Slot::Op(Callee::Global(_)) => false,
        }
    }

    /// Whether `e` (evaluated in `env` plus `extra` inner binder frames) references the
    /// local slot `(target_env, target_idx)`
    fn expr_mentions_local(
        &self,
        e: &'a Expr,
        env: EnvId,
        extra: u32,
        target_env: EnvId,
        target_idx: u32,
        fuel: u32,
    ) -> bool {
        if fuel == 0 {
            // conservatively assume mention if recursion fuel runs out
            return true;
        }
        let next = fuel - 1;
        match &e.kind {
            ExprKind::Local(slot) => {
                self.slot_mentions_local(*slot, env, extra, target_env, target_idx, next)
            }
            ExprKind::CallLocal(slot, args) => {
                self.slot_mentions_local(*slot, env, extra, target_env, target_idx, next)
                    || args.iter().any(|a| {
                        self.expr_mentions_local(a, env, extra, target_env, target_idx, next)
                    })
            }
            ExprKind::Let(g, body) => {
                g.defs.iter().any(|d| {
                    let def_extra = extra + 1 + u32::from(!d.params.is_empty());
                    self.expr_mentions_local(&d.body, env, def_extra, target_env, target_idx, next)
                }) || self.expr_mentions_local(body, env, extra + 1, target_env, target_idx, next)
            }
            ExprKind::Quant(_, binds, body)
            | ExprKind::FuncCons(binds, body)
            | ExprKind::SetMap(body, binds) => {
                binds.iter().any(|b| {
                    self.expr_mentions_local(&b.set, env, extra, target_env, target_idx, next)
                }) || self.expr_mentions_local(
                    body,
                    env,
                    extra + binds.len() as u32,
                    target_env,
                    target_idx,
                    next,
                )
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.expr_mentions_local(&b.set, env, extra, target_env, target_idx, next)
                    || self.expr_mentions_local(body, env, extra + 1, target_env, target_idx, next)
            }
            ExprKind::Lambda(l) => {
                self.expr_mentions_local(&l.body, env, extra + 1, target_env, target_idx, next)
            }
            ExprKind::Except(base, ups) => {
                self.expr_mentions_local(base, env, extra, target_env, target_idx, next)
                    || ups.iter().any(|(path, val)| {
                        path.iter().any(|step| match step {
                            warpspec_sema::hir::PathEl::Idx(args) => args.iter().any(|a| {
                                self.expr_mentions_local(
                                    a, env, extra, target_env, target_idx, next,
                                )
                            }),
                            warpspec_sema::hir::PathEl::Field(_) => false,
                        }) || self.expr_mentions_local(
                            val,
                            env,
                            extra + 1,
                            target_env,
                            target_idx,
                            next,
                        )
                    })
            }
            _ => {
                let mut found = false;
                e.each_child(&mut |c| {
                    found = found
                        || self.expr_mentions_local(c, env, extra, target_env, target_idx, next);
                });
                found
            }
        }
    }

    fn arg_domain_of(&self, args: &'a [Expr], f: &'a Expr, cx: Cx) -> Option<usize> {
        let [arg] = args else {
            return None;
        };
        let ExprKind::Local(slot) = strip_label(arg).kind else {
            return None;
        };
        let (_, at) = self.lookup(cx.env, slot)?;
        if self.expr_mentions_local(f, cx.env, 0, at, slot.idx, 32) {
            return None;
        }
        self.univ.iter().position(|u| {
            u.env == at
                && u.idx == slot.idx
                && matches!(u.domain, Some(UnivDomain::DomainOf(g)) if same_place(f, g))
        })
    }

    fn single_arg_covers(&mut self, arg: &'a Expr, val: &CanonValue, f: &'a Expr, cx: Cx) -> bool {
        let arg = strip_label(arg);
        if let ExprKind::Local(slot) = arg.kind
            && let Some((_, at)) = self.lookup(cx.env, slot)
            && !self.expr_mentions_local(f, cx.env, 0, at, slot.idx, 32)
            && let Some(u) = self.univ.iter().find(|u| u.env == at && u.idx == slot.idx)
            && let Some(domain) = &u.domain
        {
            return match domain {
                UnivDomain::Set(xs) => xs.contains(val),
                UnivDomain::IntRange(lo, hi) => {
                    matches!(val.node(), Node::Int(i) if i64::from(i) >= *lo && i64::from(i) <= *hi)
                }
                UnivDomain::DomainOf(g) => same_place(f, g),
            };
        }
        let v = self.eval(arg, cx);
        self.s.known(v).is_some_and(|v| v == val)
    }

    fn args_cover(&mut self, args: &'a [Expr], key: &CanonValue, f: &'a Expr, cx: Cx) -> bool {
        match args {
            [arg] => self.single_arg_covers(arg, key, f, cx),
            _ => {
                let Node::Seq(ks) = key.node() else {
                    return false;
                };
                if ks.len() != args.len() {
                    return false;
                }
                // a quantified variable may cover at most one coordinate (reject `m[p, p]`)
                let mut seen: Vec<(EnvId, u32)> = Vec::new();
                for arg in args {
                    if let ExprKind::Local(slot) = strip_label(arg).kind
                        && let Some((_, at)) = self.lookup(cx.env, slot)
                        && self.univ.iter().any(|u| u.env == at && u.idx == slot.idx)
                    {
                        if seen.contains(&(at, slot.idx)) {
                            return false;
                        }
                        seen.push((at, slot.idx));
                    }
                }
                args.iter()
                    .zip(ks.iter())
                    .all(|(a, k)| self.single_arg_covers(a, k, f, cx))
            }
        }
    }

    fn hold_app(
        &mut self,
        f: &'a Expr,
        args: &'a [Expr],
        new: ShapeId,
        cx: Cx,
        depth: u32,
    ) -> Option<Cx> {
        let held = self.eval(f, cx);
        let held = self.s.open(held);
        let domain_bind = self.arg_domain_of(args, f, cx);
        let domain_of = domain_bind.is_some();
        let propagate = |this: &mut Self, next_f: ShapeId| {
            let prev = domain_bind.map(|idx| {
                let was = this.univ[idx].may_be_empty;
                this.univ[idx].may_be_empty = false;
                (idx, was)
            });
            let out = this.hold(f, next_f, cx, depth);
            if let Some((idx, was)) = prev {
                this.univ[idx].may_be_empty = was;
            }
            out
        };
        match self.s.get(held).clone() {
            Shape::Fun { keys, range } => {
                if keys.is_empty()
                    || (!domain_of && !keys.iter().all(|k| self.args_cover(args, k, f, cx)))
                {
                    return Some(cx);
                }
                let next_range = self.s.meet(range, new);
                if next_range == Shapes::BOTTOM {
                    return None;
                }
                if next_range == range {
                    return Some(cx);
                }
                let next_f = self.s.add(Shape::Fun {
                    keys,
                    range: next_range,
                });
                propagate(self, next_f)
            }
            Shape::Map { keys, range } => {
                if keys.is_empty()
                    || (!domain_of && !keys.iter().all(|k| self.args_cover(args, k, f, cx)))
                {
                    return Some(cx);
                }
                let next_range = self.s.meet(range, new);
                if next_range == range {
                    return Some(cx);
                }
                let next_f = if next_range == Shapes::BOTTOM {
                    self.s.empty_seq()
                } else {
                    self.s.add(Shape::Map {
                        keys,
                        range: next_range,
                    })
                };
                propagate(self, next_f)
            }
            Shape::Tuple(xs) => {
                let mut next = xs.to_vec();
                let mut changed = false;
                for (i, slot) in next.iter_mut().enumerate() {
                    let Ok(pos) = i32::try_from(i + 1) else {
                        continue;
                    };
                    let key = self.s.tree.int(pos);
                    if domain_of || self.args_cover(args, &key, f, cx) {
                        let met = self.s.meet(*slot, new);
                        if met == Shapes::BOTTOM {
                            return None;
                        }
                        if met != *slot {
                            *slot = met;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    return Some(cx);
                }
                let next_f = self.s.add(Shape::Tuple(next.into()));
                propagate(self, next_f)
            }
            Shape::Seq { elem, len } => {
                let covers = domain_of
                    || len.is_some_and(|n| {
                        (1..=n).all(|i| {
                            i32::try_from(i).ok().is_some_and(|k| {
                                let key = self.s.tree.int(k);
                                self.args_cover(args, &key, f, cx)
                            })
                        })
                    });
                if !covers {
                    return Some(cx);
                }
                let next_elem = self.s.meet(elem, new);
                let next_len = if next_elem == Shapes::BOTTOM {
                    Some(0)
                } else {
                    len
                };
                if next_elem == elem && next_len == len {
                    return Some(cx);
                }
                let next_f = self.s.add(Shape::Seq {
                    elem: next_elem,
                    len: next_len,
                });
                propagate(self, next_f)
            }
            Shape::Records(rows) => {
                let mut kept = Vec::new();
                let mut changed = false;
                for row in rows.iter() {
                    let mut fields = Vec::with_capacity(row.0.len());
                    let mut ok = true;
                    for (n, s) in row.0.iter() {
                        let covered = domain_of
                            || self
                                .s
                                .tree
                                .names()
                                .get(n)
                                .and_then(|name| self.s.tree.str(name).ok())
                                .is_some_and(|key| self.args_cover(args, &key, f, cx));
                        if covered {
                            let met = self.s.meet(*s, new);
                            if met == Shapes::BOTTOM {
                                ok = false;
                                break;
                            }
                            if met != *s {
                                changed = true;
                            }
                            fields.push((n.clone(), met));
                        } else {
                            fields.push((n.clone(), *s));
                        }
                    }
                    if ok {
                        kept.push(super::shape::Row(fields.into()));
                    } else {
                        changed = true;
                    }
                }
                if kept.is_empty() {
                    return None;
                }
                if !changed {
                    return Some(cx);
                }
                let next_f = self.s.add(Shape::Records(kept.into()));
                propagate(self, next_f)
            }
            _ => Some(cx),
        }
    }

    // actions

    /// The next state after the action `e`, none where it takes no step
    fn act(&mut self, e: &'a Expr, cx: Cx) -> Option<ShapeId> {
        self.step(e, cx).map(|cx| cx.next)
    }

    /// Where the conjuncts after the action `e` are read
    fn step(&mut self, e: &'a Expr, cx: Cx) -> Option<Cx> {
        if self.halted.is_some() {
            return None;
        }
        let next = |next: ShapeId| Cx { next, ..cx };
        match &e.kind {
            ExprKind::And(xs) => {
                let mut at = cx;
                for x in xs {
                    at = self.step(x, at)?;
                }
                Some(at)
            }
            ExprKind::Or(xs) => {
                let made: Vec<ShapeId> = xs.iter().filter_map(|x| self.act(x, cx)).collect();
                self.either(made).map(next)
            }
            ExprKind::Label(x) => self.step(x, cx),
            ExprKind::Let(g, body) => {
                let env = self.let_frame(g, cx.env);
                self.act(body, Cx { env, ..cx }).map(next)
            }
            ExprKind::If(c, a, b) => {
                let taken = self.eval(c, cx);
                let taken = self.s.truth(taken);
                let mut made = Vec::new();
                for (arm, holds) in [(a, true), (b, false)] {
                    if taken != Some(!holds)
                        && let Some(cx) = self.assume(c, holds, cx, 0)
                    {
                        made.extend(self.act(arm, cx));
                    }
                }
                self.either(made).map(next)
            }
            ExprKind::Case(arms, other) => {
                let mut made = Vec::new();
                for (p, x) in arms {
                    if let Some(cx) = self.assume(p, true, cx, 0) {
                        made.extend(self.act(x, cx));
                    }
                }
                if let Some(o) = other {
                    made.extend(self.act(o, cx));
                }
                self.either(made).map(next)
            }
            ExprKind::Implies(a, b) => {
                let mut made = Vec::new();
                if let Some(cx) = self.assume(a, true, cx, 0) {
                    made.extend(self.act(b, cx));
                }
                if self.assume(a, false, cx, 0).is_some() {
                    made.push(cx.next);
                }
                self.either(made).map(next)
            }
            ExprKind::Quant(false, binds, body) => {
                let env = self.bind(binds, cx);
                self.act(body, Cx { env, ..cx }).map(next)
            }
            ExprKind::Quant(true, binds, body) => match self.contexts(binds, cx) {
                Some(envs) => {
                    let mut at = cx.next;
                    for env in envs {
                        at = self.act(
                            body,
                            Cx {
                                env,
                                next: at,
                                ..cx
                            },
                        )?;
                    }
                    Some(next(at))
                }
                None => {
                    let env = self.bind(binds, cx);
                    self.act(body, Cx { env, ..cx }).map(next)
                }
            },
            ExprKind::Call(op, args) if !kept(self.input, *op) => {
                let (body, inner) = self.enter(Callee::Global(*op), args, cx)?;
                self.called(body, inner).map(next)
            }
            ExprKind::Local(slot) | ExprKind::CallLocal(slot, _) => {
                let args: &'a [Expr] = match &e.kind {
                    ExprKind::CallLocal(_, args) => args,
                    _ => &[],
                };
                match self.lookup(cx.env, *slot) {
                    Some((Slot::Lazy(x, env), _)) => self.act(x, Cx { env, ..cx }).map(next),
                    Some((Slot::Let(d), at)) => {
                        let (body, inner) = self.enter(Callee::Let(d, at), args, cx)?;
                        self.called(body, inner).map(next)
                    }
                    Some((Slot::Op(c), _)) => {
                        let (body, inner) = self.enter(c, args, cx)?;
                        self.called(body, inner).map(next)
                    }
                    Some((Slot::Shape(_), _)) | None => self.guard(e, cx),
                }
            }
            ExprKind::Eq(lhs, rhs) => match self.target(lhs, cx, 0) {
                Some(v) if self.var(cx.next, v) == Shapes::BOTTOM => {
                    let x = self.eval(rhs, cx);
                    self.assign(v, x, cx)
                }
                Some(_) | None => self.guard(e, cx),
            },
            ExprKind::In(lhs, set) => match self.target(lhs, cx, 0) {
                Some(v) if self.var(cx.next, v) == Shapes::BOTTOM => {
                    let set = self.eval(set, cx);
                    let x = self.s.elem(set);
                    self.assign(v, x, cx)
                }
                Some(_) | None => self.guard(e, cx),
            },
            ExprKind::Builtin(BuiltinId::Subseteq, args) => match args.as_slice() {
                [lhs, set] => match self.target(lhs, cx, 0) {
                    Some(v) if self.var(cx.next, v) == Shapes::BOTTOM => {
                        let set = self.eval(set, cx);
                        let x = self.s.open(set);
                        self.assign(v, x, cx)
                    }
                    Some(_) | None => self.guard(e, cx),
                },
                _ => self.guard(e, cx),
            },
            ExprKind::App(f, args) if !cx.init => {
                let key = self.key(args, cx);
                let made = self.constructor(f, cx.env, 32).and_then(|(b, body, env)| {
                    Some((body, self.bind_key(b, key, env, args.len())?))
                });
                match made {
                    Some((body, env)) => self.called(body, Cx { env, ..cx }).map(next),
                    None => self.guard(e, cx),
                }
            }
            ExprKind::Unchanged(x) => Some(next(self.unchanged(x, cx, 0))),
            ExprKind::SquareAct(a, v) => {
                let stay = self.unchanged(v, cx, 0);
                let made = self.act(a, cx).into_iter().chain([stay]).collect();
                self.either(made).map(next)
            }
            ExprKind::AngleAct(a, _) => self.step(a, cx),
            ExprKind::Compose(a, b) => {
                let none = self.state(vec![Shapes::BOTTOM; self.input.program.vars.len()]);
                let mid = self.act(a, Cx { next: none, ..cx })?;
                self.act(b, Cx { now: mid, ..cx }).map(next)
            }
            _ => self.guard(e, cx),
        }
    }

    /// An action definition's body, read once for each place it is read from
    fn called(&mut self, body: &'a Expr, cx: Cx) -> Option<ShapeId> {
        let key = (body.id(), cx);
        if let Some(got) = self.acted.get(&key) {
            return *got;
        }
        if self.depth >= MAX_DEPTH {
            return None;
        }
        self.depth += 1;
        let got = self.act(body, cx);
        self.depth -= 1;
        self.acted.insert(key, got);
        got
    }

    fn either(&mut self, made: Vec<ShapeId>) -> Option<ShapeId> {
        made.into_iter().reduce(|a, b| self.join_states(a, b))
    }

    fn assign(&mut self, v: VarId, x: ShapeId, cx: Cx) -> Option<Cx> {
        (x != Shapes::BOTTOM).then(|| Cx {
            next: self.set_var(cx.next, v, x),
            ..cx
        })
    }

    fn guard(&mut self, e: &'a Expr, cx: Cx) -> Option<Cx> {
        let v = self.eval(e, cx);
        if self.s.truth(v) == Some(false) {
            return None;
        }
        self.assume(e, true, cx, 0)
    }

    /// The variable an equation or membership with `lhs` on its left assigns
    fn target(&mut self, lhs: &'a Expr, cx: Cx, depth: u32) -> Option<VarId> {
        if depth > 16 {
            return None;
        }
        match &lhs.kind {
            ExprKind::Var(v) if cx.init => Some(*v),
            ExprKind::Primed(v) if !cx.init => Some(*v),
            ExprKind::Prime(x) if !cx.init => self.target(x, Cx { init: true, ..cx }, depth + 1),
            ExprKind::Label(x) => self.target(x, cx, depth + 1),
            ExprKind::Fresh(f) => self.target(&f.sub, cx, depth + 1),
            ExprKind::Let(g, body) => {
                let env = self.let_frame(g, cx.env);
                self.target(body, Cx { env, ..cx }, depth + 1)
            }
            ExprKind::Local(slot) => match self.lookup(cx.env, *slot)? {
                (Slot::Lazy(x, env), _) => self.target(x, Cx { env, ..cx }, depth + 1),
                (Slot::Let(d), at) if d.params.is_empty() => {
                    self.target(&d.body, Cx { env: at, ..cx }, depth + 1)
                }
                (Slot::Let(_) | Slot::Shape(_) | Slot::Op(_), _) => None,
            },
            ExprKind::Call(op, args) if args.is_empty() => {
                let body = &self.input.program.ops[*op].body;
                self.target(body, Cx { env: ROOT, ..cx }, depth + 1)
            }
            _ => None,
        }
    }

    fn unchanged(&mut self, x: &'a Expr, cx: Cx, depth: u32) -> ShapeId {
        if depth > 16 {
            return cx.next;
        }
        if let ExprKind::Tuple(xs) = &x.kind {
            return xs.iter().fold(cx.next, |next, x| {
                self.unchanged(x, Cx { next, ..cx }, depth + 1)
            });
        }
        let env = match &x.kind {
            ExprKind::Label(y) => return self.unchanged(y, cx, depth + 1),
            ExprKind::Fresh(f) => return self.unchanged(&f.sub, cx, depth + 1),
            ExprKind::Var(v) => {
                let held = self.var(cx.now, *v);
                return match self.var(cx.next, *v) == Shapes::BOTTOM {
                    true => self.set_var(cx.next, *v, held),
                    false => cx.next,
                };
            }
            ExprKind::Call(op, args) if args.is_empty() => {
                Some((&self.input.program.ops[*op].body, ROOT))
            }
            ExprKind::Local(slot) => match self.lookup(cx.env, *slot) {
                Some((Slot::Lazy(y, env), _)) => Some((y, env)),
                Some((Slot::Let(d), at)) if d.params.is_empty() => Some((&d.body, at)),
                _ => None,
            },
            _ => None,
        };
        match env {
            Some((y, env)) => self.unchanged(y, Cx { env, ..cx }, depth + 1),
            None => cx.next,
        }
    }
}

/// Whether an argument must be read where it is used: it may read or assign a next state
fn reads_next(e: &Expr, init: bool) -> bool {
    match &e.kind {
        ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..) => true,
        ExprKind::Var(_) => init,
        _ => {
            let mut found = false;
            e.each_child(&mut |c| found = found || reads_next(c, init));
            found
        }
    }
}

fn strip_label(mut e: &Expr) -> &Expr {
    while let ExprKind::Label(inner) = &e.kind {
        e = inner;
    }
    e
}

/// Whether `a` and `b` name the same state variable or projection of one
fn same_place(a: &Expr, b: &Expr) -> bool {
    match (&strip_label(a).kind, &strip_label(b).kind) {
        (ExprKind::Var(x), ExprKind::Var(y)) | (ExprKind::Primed(x), ExprKind::Primed(y)) => x == y,
        (ExprKind::Field(r1, n1), ExprKind::Field(r2, n2)) => n1 == n2 && same_place(r1, r2),
        (ExprKind::App(f1, a1), ExprKind::App(f2, a2)) => {
            a1.len() == a2.len()
                && same_place(f1, f2)
                && a1.iter().zip(a2.iter()).all(|(x, y)| same_place(x, y))
        }
        _ => false,
    }
}

/// Whether combining static bags in `BagUnion` collides on a key with a non-integer count
fn bag_union_has_non_int_overlap(tree: &warpspec_value::canon::Tree, bags: &[CanonValue]) -> bool {
    let mut seen: Vec<(CanonValue, bool)> = Vec::new();
    for bag in bags {
        let entries: Vec<(CanonValue, bool)> = match bag.node() {
            Node::Seq(xs) => xs
                .iter()
                .enumerate()
                .filter_map(|(i, v)| {
                    Some((
                        tree.int(i32::try_from(i + 1).ok()?),
                        matches!(v.node(), Node::Int(_)),
                    ))
                })
                .collect(),
            Node::Rec(fs) => fs
                .iter()
                .filter_map(|(k, v)| {
                    Some((tree.str(k.clone()).ok()?, matches!(v.node(), Node::Int(_))))
                })
                .collect(),
            Node::Fun(kvs) => kvs
                .iter()
                .map(|(k, v)| (k.clone(), matches!(v.node(), Node::Int(_))))
                .collect(),
            _ => return false,
        };
        for (k, is_int) in entries {
            if let Some((_, prev_int)) = seen.iter().find(|(sk, _)| sk == &k) {
                if !*prev_int || !is_int {
                    return true;
                }
            } else {
                seen.push((k, is_int));
            }
        }
    }
    false
}
