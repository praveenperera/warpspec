//! Guesses the [`Shape`] of every state variable by running Init and Next over shapes until
//! nothing grows
//!
//! The run follows the resolved program, not TLC's evaluation order: an argument is read once
//! before its call, the alternatives of a disjunction are joined, and a failed test only
//! narrows what the names in it may hold. A wrong guess costs a run its answer, never the
//! answer its truth (see [`super::shape`])

use std::collections::HashMap;
use std::rc::Rc;

use warpspec_sema::alias::{self, Host as AliasHost, Local, Order, Part, Target as AliasTarget};
use warpspec_sema::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, FreshVar, Lambda, LetDef, LetGroup, Literal,
    LocalSlot, OpId, Ops, PathEl, VarId,
};
use warpspec_sema::startup::{CompilerInput, ExpansionPolicy, ModelPurpose};
use warpspec_value::canon::{CanonValue, Node};

use super::callgraph::kept;
use super::search::{Capture, SearchPlan};
use super::shape::{MAX_SET_BITS, Shape, ShapeId, Shapes, Span};
use super::{BagCall, BagQuery, BagScan, FoldMethod, LayoutHints};
use crate::pipeline::control::{Halt, Polling};
use crate::pipeline::symmetry::Group;

/// How the rounds of inference arrived at a variable's bounds. None of them proves the bounds of
/// every run, so every store checks its value against the layout
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoundProof {
    /// The joined shapes stopped growing by themselves: the bounds are of the values the rounds made
    Settled,
    /// A range still grew after the exact rounds, and a side of it was moved out to a constant
    /// the model names or left open. Later rounds may have narrowed it again
    Widened,
    /// The rounds ran out while the shape still grew
    CutOff,
    /// A test stated the bounds
    Stated,
}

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
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct EnvId(u32);

/// The lexical site that opened a frame of local names, so distinct binders can never alias
/// in [`Infer::env_ids`] even when their parent environment and slot keys match
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum BinderSite {
    Root,
    Capture(usize, usize),
    Quant(ExprId, u32),
    Let(ExprId),
    Call(OpId),
    LetCall(ExprId),
    Lambda(ExprId),
    FuncCons(ExprId, u32),
    SetFilter(ExprId),
    SetMap(ExprId, u32),
    Choose(ExprId),
    ExceptAt(ExprId, u32),
}

/// An expression paired with the lexical environment its free local slots refer to
#[derive(Clone, Copy)]
struct Scoped<'a> {
    expr: &'a Expr,
    env: EnvId,
}

impl PartialEq for Scoped<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.expr.id() == other.expr.id() && self.env == other.env
    }
}

impl Eq for Scoped<'_> {}

impl std::hash::Hash for Scoped<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.expr.id().hash(state);
        self.env.hash(state);
    }
}

/// What a local name stands for
#[derive(Clone)]
enum Slot<'a> {
    Shape(ShapeId),
    /// An argument that reads a next state, read again at each use
    Lazy(Scoped<'a>),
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
    site: BinderSite,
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
    DomainOf(Scoped<'a>),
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
    env_ids: HashMap<(EnvId, BinderSite, Vec<SlotKey>), EnvId>,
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
            site: BinderSite::Root,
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
    let Searched {
        states,
        exact: exact_states,
        proofs,
    } = run.search(search);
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
    let exact_states = run.state(exact_vars.clone());
    let [view, exact_view] = [states, exact_states].map(|states| {
        input.plan.view.as_ref().map(|view| {
            let read = Cx {
                env: ROOT,
                now: states,
                next: states,
                init: false,
            };
            run.eval(view, read)
        })
    });
    match run.halted {
        Some(halt) => Err(halt),
        None => Ok(LayoutHints {
            shapes: run.s,
            vars,
            proofs,
            exact_vars,
            view,
            exact_view,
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

/// What the rounds over Init and Next found
struct Searched {
    /// Every state the search generates
    states: ShapeId,
    /// The states seen before widening
    exact: ShapeId,
    /// How each variable's shape in `states` was arrived at, by [`VarId`]
    proofs: Vec<BoundProof>,
}

impl<'a> Infer<'a, '_> {
    fn search(&mut self, search: &SearchPlan<'a>) -> Searched {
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
        let actions: Vec<Scoped<'a>> = (search.actions.iter().enumerate())
            .map(|(action_idx, a)| Scoped {
                expr: a.root.expr,
                env: self.captured(action_idx, &a.frames),
            })
            .collect();
        let (mut all, mut kept) = (first, first_kept);
        let mut exact = first;
        let mut proofs = vec![BoundProof::Settled; vars];
        for round in 0..MAX_ROUNDS {
            let made = self.round(&actions, kept, none);
            all = self.join_states(all, made);
            if round < EXACT_ROUNDS {
                exact = self.cover_states(exact, made);
            }
            let reached = self.kept(made, kept);
            let grown = self.widened(kept, reached, round, &mut proofs);
            if grown == kept || self.halted.is_some() {
                break;
            }
            if round + 1 == MAX_ROUNDS {
                let (old, new) = (self.parts(kept), self.parts(grown));
                for (proof, _) in (proofs.iter_mut().zip(old.iter().zip(new)))
                    .filter(|(_, (old, new))| *old != new)
                {
                    *proof = BoundProof::CutOff;
                }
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
        Searched {
            states: all,
            exact,
            proofs,
        }
    }

    fn round(&mut self, actions: &[Scoped<'a>], now: ShapeId, none: ShapeId) -> ShapeId {
        let mut made = none;
        for action in actions {
            let cx = Cx {
                env: action.env,
                now,
                next: none,
                init: false,
            };
            if let Some(next) = self.act(action.expr, cx) {
                made = self.join_states(made, next);
            }
        }
        made
    }

    /// Only checks that prevent expansion can narrow the next round's inputs
    fn kept(&mut self, made: ShapeId, from: ShapeId) -> ShapeId {
        let checks = &self.input.checks;
        let mut cx = Cx {
            env: ROOT,
            now: made,
            next: made,
            init: true,
        };
        let kept = checks.constraints.iter().map(|c| c.expr);
        let stopping = match (self.input.config.expansion, self.input.request.purpose()) {
            (ExpansionPolicy::StopOnViolation, ModelPurpose::VerdictReady) => {
                checks.invariants.as_slice()
            }
            (ExpansionPolicy::Continue, _) | (_, ModelPurpose::Probe) => &[],
        };
        for e in kept.chain(stopping.iter().map(|c| c.expr)) {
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

    /// `old` joined with `new`, a range that still grows after the exact rounds widened, which
    /// `proofs` records by variable
    fn widened(
        &mut self,
        old: ShapeId,
        new: ShapeId,
        round: usize,
        proofs: &mut [BoundProof],
    ) -> ShapeId {
        if round < EXACT_ROUNDS {
            return self.join_states(old, new);
        }
        let steps = match round < STEP_ROUNDS {
            true => self.steps.clone(),
            false => Vec::new(),
        };
        let (old, new) = (self.parts(old), self.parts(new));
        let parts = (old.iter().zip(new).zip(proofs))
            .map(|((o, n), proof)| {
                let wide = self.s.widen(*o, n, &steps);
                if wide != self.s.join(*o, n) {
                    *proof = BoundProof::Widened;
                }
                wide
            })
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

    fn push(&mut self, next: EnvId, site: BinderSite, slots: Vec<Slot<'a>>) -> EnvId {
        let keys: Vec<SlotKey> = slots
            .iter()
            .map(|s| match s {
                Slot::Shape(id) => SlotKey::Shape(*id),
                Slot::Lazy(scoped) => SlotKey::Expr(scoped.expr.id(), scoped.env),
                Slot::Let(d) => SlotKey::Let(d.body.id()),
                Slot::Op(Callee::Global(op)) => SlotKey::Global(*op),
                Slot::Op(Callee::Lambda(l, env)) => SlotKey::Expr(l.body.id(), *env),
                Slot::Op(Callee::Let(d, env)) => SlotKey::Expr(d.body.id(), *env),
            })
            .collect();
        if let Some(id) = self.env_ids.get(&(next, site, keys.clone())) {
            return *id;
        }
        let id = EnvId(u32::try_from(self.frames.len()).unwrap_or(ROOT.0));
        self.frames.push(Frame {
            site,
            slots: slots.into(),
            next,
        });
        self.env_ids.insert((next, site, keys), id);
        id
    }

    fn let_frame(&mut self, g: &'a LetGroup, env: EnvId, site: BinderSite) -> EnvId {
        self.push(env, site, g.defs.iter().map(Slot::Let).collect())
    }

    fn captured(&mut self, action_idx: usize, frames: &[Capture<'a>]) -> EnvId {
        frames
            .iter()
            .enumerate()
            .fold(ROOT, |env, (frame_idx, frame)| {
                let site = BinderSite::Capture(action_idx, frame_idx);
                match frame {
                    Capture::Values(vs) => {
                        let slots = vs
                            .iter()
                            .map(|v| Slot::Shape(self.s.value((*v).clone())))
                            .collect();
                        self.push(env, site, slots)
                    }
                    Capture::Definitions(g) => self.let_frame(g, env, site),
                }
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
        let (site, mut slots, next) = (frame.site, frame.slots.to_vec(), frame.next);
        match slot.depth.checked_sub(1) {
            Some(depth) => {
                let next = self.replaced(next, LocalSlot { depth, ..slot }, shape);
                self.push(next, site, slots)
            }
            None => {
                if let Some(at) = slots.get_mut(slot.idx as usize) {
                    *at = Slot::Shape(shape);
                }
                self.push(next, site, slots)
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
                (Slot::Shape(_) | Slot::Lazy(_), _) => None,
            },
            _ => None,
        }
    }

    /// The body of `c` and the frames it reads its arguments in
    fn enter(&mut self, c: Callee<'a>, args: &'a [Expr], cx: Cx) -> Option<(&'a Expr, Cx)> {
        let (body, arities, outer, site): (&'a Expr, Vec<u32>, EnvId, BinderSite) = match c {
            Callee::Global(id) => {
                let op = &self.input.program.ops[id];
                (&op.body, op.params.clone(), ROOT, BinderSite::Call(id))
            }
            Callee::Lambda(l, env) => (
                &l.body,
                vec![0; l.params as usize],
                env,
                BinderSite::Lambda(l.body.id()),
            ),
            Callee::Let(d, env) => (
                &d.body,
                d.params.clone(),
                env,
                BinderSite::LetCall(d.body.id()),
            ),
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
                Slot::Lazy(Scoped {
                    expr: a,
                    env: cx.env,
                })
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
            false => self.push(outer, site, slots),
        };
        Some((body, Cx { env, ..cx }))
    }

    fn enter_shapes(&mut self, c: Callee<'a>, args: Vec<ShapeId>) -> Scoped<'a> {
        let (expr, outer, site): (&'a Expr, EnvId, BinderSite) = match c {
            Callee::Global(id) => (&self.input.program.ops[id].body, ROOT, BinderSite::Call(id)),
            Callee::Lambda(l, env) => (&l.body, env, BinderSite::Lambda(l.body.id())),
            Callee::Let(d, env) => (&d.body, env, BinderSite::LetCall(d.body.id())),
        };
        let env = self.push(outer, site, args.into_iter().map(Slot::Shape).collect());
        Scoped { expr, env }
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
        // outer universal bindings apply only to top-level asserted facts under `\A`,
        // never to local `assume` calls made while evaluating an expression
        let saved = std::mem::take(&mut self.univ);
        let out = self.eval_kind(e, cx);
        self.univ = saved;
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
                    Some((Slot::Lazy(scoped), _)) => self.eval(
                        scoped.expr,
                        Cx {
                            env: scoped.env,
                            ..cx
                        },
                    ),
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
                let env = self.let_frame(g, cx.env, BinderSite::Let(e.id()));
                self.eval(body, Cx { env, ..cx })
            }
            ExprKind::Quant(forall, binds, body) => self.quant(*forall, binds, body, cx, e.id()),
            ExprKind::Choose(b, body) => self.choose(b, body, cx, e.id()),
            ExprKind::SetEnum(xs) => {
                let xs: Vec<ShapeId> = xs.iter().map(|x| self.eval(x, cx)).collect();
                self.enumeration(xs)
            }
            ExprKind::SetFilter(b, p) => self.filter(b, p, cx, e.id()),
            ExprKind::SetMap(body, binds) => {
                match self.contexts(binds, cx, |i| BinderSite::SetMap(e.id(), i)) {
                    Some(envs) => {
                        let xs = envs
                            .into_iter()
                            .map(|env| self.eval(body, Cx { env, ..cx }))
                            .collect();
                        self.enumeration(xs)
                    }
                    None => {
                        let env = self.bind(binds, cx, |i| BinderSite::SetMap(e.id(), i));
                        let elem = self.eval(body, Cx { env, ..cx });
                        self.s.set(elem, None)
                    }
                }
            }
            ExprKind::FuncCons(binds, body) => self.function(binds, body, cx, e.id()),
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
                for (idx, (path, x)) in ups.iter().enumerate() {
                    let site = BinderSite::ExceptAt(e.id(), u32::try_from(idx).unwrap_or(u32::MAX));
                    f = self.except(f, path, x, cx, site);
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
                let sets: Vec<_> = xs.iter().map(|x| self.eval(x, cx)).collect();
                if let Some(product) = self.known_product(&sets) {
                    return self.s.value(product);
                }
                let parts = sets.into_iter().map(|set| self.s.elem(set)).collect();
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

    fn known_product(&self, sets: &[ShapeId]) -> Option<CanonValue> {
        let factors = sets
            .iter()
            .map(|&set| match self.s.known(set)?.node() {
                Node::Set(xs) => Some(xs),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let rows = warpspec_value::canon::ops::product_rows(
            factors,
            EACH_MEMBER,
            "constant product in layout inference",
        )
        .ok()?;
        let members = rows
            .map(|row| self.s.tree.seq(row))
            .collect::<Result<_, _>>()
            .ok()?;
        self.s.tree.set(members).ok()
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
    fn contexts(
        &mut self,
        binds: &'a [Bind],
        cx: Cx,
        site: impl Fn(u32) -> BinderSite,
    ) -> Option<Vec<EnvId>> {
        let mut envs = vec![cx.env];
        let mut prev = None;
        for (idx, b) in binds.iter().enumerate() {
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
            let bind_site = site(u32::try_from(idx).unwrap_or(u32::MAX));
            let mut inner = Vec::with_capacity(envs.len() * xs.len());
            for env in envs {
                for x in &xs {
                    let x = self.s.value(x.clone());
                    inner.push(self.bind_one(b, x, env, bind_site));
                }
            }
            envs = inner;
        }
        Some(envs)
    }

    fn bind(&mut self, binds: &'a [Bind], cx: Cx, site: impl Fn(u32) -> BinderSite) -> EnvId {
        let mut env = cx.env;
        let mut prev = None;
        for (idx, b) in binds.iter().enumerate() {
            let set = match prev {
                Some(set) if b.shares_set => set,
                _ => self.eval(&b.set, cx),
            };
            prev = Some(set);
            let x = self.s.elem(set);
            let bind_site = site(u32::try_from(idx).unwrap_or(u32::MAX));
            env = self.bind_one(b, x, env, bind_site);
        }
        env
    }

    fn bind_one(&mut self, b: &Bind, x: ShapeId, env: EnvId, site: BinderSite) -> EnvId {
        if !b.tuple {
            return self.push(env, site, vec![Slot::Shape(x)]);
        }
        let slots = (1..=b.n)
            .map(|i| {
                let key = self.s.int(Span::new(i.into(), i.into()));
                Slot::Shape(self.s.apply(x, key))
            })
            .collect();
        self.push(env, site, slots)
    }

    fn quant(
        &mut self,
        forall: bool,
        binds: &'a [Bind],
        body: &'a Expr,
        cx: Cx,
        expr_id: ExprId,
    ) -> ShapeId {
        let Some(envs) = self.contexts(binds, cx, |i| BinderSite::Quant(expr_id, i)) else {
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
    fn admitted(
        &mut self,
        b: &Bind,
        x: ShapeId,
        p: &'a Expr,
        cx: Cx,
        site: BinderSite,
    ) -> Option<(ShapeId, bool)> {
        let env = self.bind_one(b, x, cx.env, site);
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

    fn choose(&mut self, b: &'a Bind, body: &'a Expr, cx: Cx, expr_id: ExprId) -> ShapeId {
        let site = BinderSite::Choose(expr_id);
        let set = self.eval(&b.set, cx);
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node)
            && xs.len() <= EACH_MEMBER
        {
            let xs = xs.to_vec();
            let mut out = Shapes::BOTTOM;
            for x in xs {
                let x = self.s.value(x);
                if let Some((x, sure)) = self.admitted(b, x, body, cx, site) {
                    out = self.s.join(out, x);
                    if sure {
                        break;
                    }
                }
            }
            return out;
        }
        let elem = self.s.elem(set);
        self.admitted(b, elem, body, cx, site)
            .map_or(Shapes::BOTTOM, |(x, _)| x)
    }

    fn filter(&mut self, b: &'a Bind, p: &'a Expr, cx: Cx, expr_id: ExprId) -> ShapeId {
        let site = BinderSite::SetFilter(expr_id);
        let set = self.eval(&b.set, cx);
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node)
            && xs.len() <= EACH_MEMBER
        {
            let xs = xs.to_vec();
            let (mut held, mut all_sure) = (Vec::new(), true);
            for x in xs {
                let v = self.s.value(x);
                if let Some((x, sure)) = self.admitted(b, v, p, cx, site) {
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
            .admitted(b, elem, p, cx, site)
            .map_or(Shapes::BOTTOM, |(x, _)| x);
        self.s.set(elem, card)
    }

    fn function(&mut self, binds: &'a [Bind], body: &'a Expr, cx: Cx, expr_id: ExprId) -> ShapeId {
        let site = |i| BinderSite::FuncCons(expr_id, i);
        if let Some(envs) = self.contexts(binds, cx, site) {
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
        let env = self.bind(binds, cx, site);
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
        if let Some((cons_id, bind, body)) = self.constructor(f, cx.env, 32)
            && let Some(env) = self.bind_key(bind, key, body.env, args.len(), cons_id)
        {
            return self.body(body.expr, Cx { env, ..cx });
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
        cons_id: ExprId,
    ) -> Option<EnvId> {
        if let [b] = binds {
            return Some(self.bind_one(b, key, env, BinderSite::FuncCons(cons_id, 0)));
        }
        if binds.len() != args {
            return None;
        }
        let mut env = env;
        for (idx, b) in binds.iter().enumerate() {
            let pos = i64::try_from(idx + 1).ok()?;
            let at = self.s.int(Span::new(pos, pos));
            let x = self.s.apply(key, at);
            let site = BinderSite::FuncCons(cons_id, u32::try_from(idx).unwrap_or(u32::MAX));
            env = self.bind_one(b, x, env, site);
        }
        Some(env)
    }

    /// The constructor `f` is written as, with the frames it is written in
    fn constructor(
        &mut self,
        f: &'a Expr,
        env: EnvId,
        depth: u32,
    ) -> Option<(ExprId, &'a [Bind], Scoped<'a>)> {
        let depth = depth.checked_sub(1)?;
        match &f.kind {
            ExprKind::FuncCons(binds, body) => Some((f.id(), binds, Scoped { expr: body, env })),
            ExprKind::Label(x) => self.constructor(x, env, depth),
            ExprKind::Let(g, body) => {
                let env = self.let_frame(g, env, BinderSite::Let(f.id()));
                self.constructor(body, env, depth)
            }
            ExprKind::Local(slot) => match self.lookup(env, *slot)? {
                (Slot::Let(d), at) if d.params.is_empty() => self.constructor(&d.body, at, depth),
                (Slot::Lazy(scoped), _) => self.constructor(scoped.expr, scoped.env, depth),
                (Slot::Let(_) | Slot::Shape(_) | Slot::Op(_), _) => None,
            },
            ExprKind::Call(op, args) if args.is_empty() && !kept(self.input, *op) => {
                self.constructor(&self.input.program.ops[*op].body, ROOT, depth)
            }
            _ => None,
        }
    }

    fn except(
        &mut self,
        f: ShapeId,
        path: &'a [PathEl],
        x: &'a Expr,
        cx: Cx,
        site: BinderSite,
    ) -> ShapeId {
        let Some((el, rest)) = path.split_first() else {
            let env = self.push(cx.env, site, vec![Slot::Shape(f)]);
            return self.eval(x, Cx { env, ..cx });
        };
        let key = match el {
            PathEl::Field(n) => self.string(self.input.program.names.text(*n)),
            PathEl::Idx(ix) => self.key(ix, cx),
        };
        let old = self.s.apply(f, key);
        let new = self.except(old, rest, x, cx, site);
        self.s.updated(f, key, new)
    }

    fn builtin(&mut self, b: BuiltinId, args: &'a [Expr], cx: Cx) -> ShapeId {
        use BuiltinId as B;
        if let Some(call) = BagCall::of(b, args) {
            return match call.query {
                BagQuery::Scan(BagScan::Valid) | BagQuery::BagIn(_) => self.s.booleans(),
                BagQuery::Scan(BagScan::Cardinality) => self.s.int(Span::new(0, i32::MAX.into())),
                BagQuery::CopiesIn(_) => self.s.int(Span::new(i32::MIN.into(), i32::MAX.into())),
            };
        }
        if let Some(method) = FoldMethod::of(b) {
            return self.fold(method, args, cx);
        }
        if let (B::SelectSeq, [s, _]) = (b, args) {
            let s = self.eval(s, cx);
            let (elem, len) = self.s.run(s);
            return self.s.add(Shape::Seq { elem, len });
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
            let body = self.enter_shapes(op, args);
            let got = self.body(
                body.expr,
                Cx {
                    env: body.env,
                    ..cx
                },
            );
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
                let mut prev: Option<(ShapeId, Scoped<'a>)> = None;
                let mut non_empty = true;
                let saved = self.univ.len();
                for (idx, b) in binds.iter().enumerate() {
                    // SANY resolves every quantifier domain in the outer scope before any
                    // binder of the same quantifier is pushed
                    let (set, set_expr) = match prev {
                        Some(p) if b.shares_set => p,
                        _ => (
                            self.eval(&b.set, cx),
                            Scoped {
                                expr: &b.set,
                                env: cx.env,
                            },
                        ),
                    };
                    prev = Some((set, set_expr));
                    let bind_non_empty = self.is_non_empty(set, set_expr, cx);
                    non_empty &= bind_non_empty;
                    let domain = (!b.tuple)
                        .then(|| self.univ_domain(set, set_expr, cx))
                        .flatten();
                    let x = self.s.elem(set);
                    let site = BinderSite::Quant(e.id(), u32::try_from(idx).unwrap_or(u32::MAX));
                    env = self.bind_one(b, x, env, site);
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
                let env = self.let_frame(g, cx.env, BinderSite::Let(e.id()));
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
                    Some((Slot::Lazy(scoped), _)) => within(
                        self,
                        scoped.expr,
                        Cx {
                            env: scoped.env,
                            ..cx
                        },
                    ),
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
                    Some((Slot::Lazy(scoped), _)) => {
                        let got = self.hold(
                            scoped.expr,
                            new,
                            Cx {
                                env: scoped.env,
                                ..cx
                            },
                            depth,
                        )?;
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

    fn is_non_empty(&mut self, set: ShapeId, set_expr: Scoped<'a>, cx: Cx) -> bool {
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node) {
            return !xs.is_empty();
        }
        if let ExprKind::Builtin(BuiltinId::Range, args) = &strip_label(set_expr.expr).kind
            && let [lo, hi] = args.as_slice()
        {
            let set_cx = Cx {
                env: set_expr.env,
                ..cx
            };
            let lo_s = self.eval(lo, set_cx);
            let hi_s = self.eval(hi, set_cx);
            if let (Some(l), Some(h)) = (
                self.s.span(lo_s).and_then(|s| s.hi),
                self.s.span(hi_s).and_then(|s| s.lo),
            ) {
                return l <= h;
            }
        }
        false
    }

    fn univ_domain(
        &mut self,
        set: ShapeId,
        set_expr: Scoped<'a>,
        cx: Cx,
    ) -> Option<UnivDomain<'a>> {
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node) {
            return Some(UnivDomain::Set(xs.to_vec()));
        }
        match &strip_label(set_expr.expr).kind {
            ExprKind::Builtin(BuiltinId::Domain, args) if args.len() == 1 => {
                Some(UnivDomain::DomainOf(Scoped {
                    expr: &args[0],
                    env: set_expr.env,
                }))
            }
            ExprKind::Builtin(BuiltinId::Range, args) if args.len() == 2 => {
                let [lo, hi] = args.as_slice() else {
                    return None;
                };
                if matches!(strip_label(lo).kind, ExprKind::Lit(Literal::Int(1)))
                    && let ExprKind::Builtin(BuiltinId::Len, len_args) = &strip_label(hi).kind
                    && len_args.len() == 1
                {
                    return Some(UnivDomain::DomainOf(Scoped {
                        expr: &len_args[0],
                        env: set_expr.env,
                    }));
                }
                let set_cx = Cx {
                    env: set_expr.env,
                    ..cx
                };
                let lo_s = self.eval(lo, set_cx);
                let hi_s = self.eval(hi, set_cx);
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
            Slot::Lazy(scoped) => self.expr_mentions_local(scoped, 0, target_env, target_idx, next),
            Slot::Let(def) => {
                let def_extra = u32::from(!def.params.is_empty());
                self.expr_mentions_local(
                    Scoped {
                        expr: &def.body,
                        env: at,
                    },
                    def_extra,
                    target_env,
                    target_idx,
                    next,
                )
            }
            Slot::Op(Callee::Lambda(l, lenv)) => self.expr_mentions_local(
                Scoped {
                    expr: &l.body,
                    env: lenv,
                },
                1,
                target_env,
                target_idx,
                next,
            ),
            Slot::Op(Callee::Let(def, denv)) => {
                let def_extra = u32::from(!def.params.is_empty());
                self.expr_mentions_local(
                    Scoped {
                        expr: &def.body,
                        env: denv,
                    },
                    def_extra,
                    target_env,
                    target_idx,
                    next,
                )
            }
            Slot::Shape(_) | Slot::Op(Callee::Global(_)) => false,
        }
    }

    /// Whether `scoped` (evaluated in `scoped.env` plus `extra` inner binder frames) references
    /// the local slot `(target_env, target_idx)`
    fn expr_mentions_local(
        &self,
        scoped: Scoped<'a>,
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
        let Scoped { expr: e, env } = scoped;
        let child = |expr| Scoped { expr, env };
        match &e.kind {
            ExprKind::Local(slot) => {
                self.slot_mentions_local(*slot, env, extra, target_env, target_idx, next)
            }
            ExprKind::CallLocal(slot, args) => {
                self.slot_mentions_local(*slot, env, extra, target_env, target_idx, next)
                    || args.iter().any(|a| {
                        self.expr_mentions_local(child(a), extra, target_env, target_idx, next)
                    })
            }
            ExprKind::Let(g, body) => {
                g.defs.iter().any(|d| {
                    let def_extra = extra + 1 + u32::from(!d.params.is_empty());
                    self.expr_mentions_local(
                        child(&d.body),
                        def_extra,
                        target_env,
                        target_idx,
                        next,
                    )
                }) || self.expr_mentions_local(child(body), extra + 1, target_env, target_idx, next)
            }
            ExprKind::Quant(_, binds, body)
            | ExprKind::FuncCons(binds, body)
            | ExprKind::SetMap(body, binds) => {
                binds.iter().any(|b| {
                    self.expr_mentions_local(child(&b.set), extra, target_env, target_idx, next)
                }) || self.expr_mentions_local(
                    child(body),
                    extra + binds.len() as u32,
                    target_env,
                    target_idx,
                    next,
                )
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.expr_mentions_local(child(&b.set), extra, target_env, target_idx, next)
                    || self.expr_mentions_local(
                        child(body),
                        extra + 1,
                        target_env,
                        target_idx,
                        next,
                    )
            }
            ExprKind::Lambda(l) => {
                self.expr_mentions_local(child(&l.body), extra + 1, target_env, target_idx, next)
            }
            ExprKind::Except(base, ups) => {
                self.expr_mentions_local(child(base), extra, target_env, target_idx, next)
                    || ups.iter().any(|(path, val)| {
                        path.iter().any(|step| match step {
                            warpspec_sema::hir::PathEl::Idx(args) => args.iter().any(|a| {
                                self.expr_mentions_local(
                                    child(a),
                                    extra,
                                    target_env,
                                    target_idx,
                                    next,
                                )
                            }),
                            warpspec_sema::hir::PathEl::Field(_) => false,
                        }) || self.expr_mentions_local(
                            child(val),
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
                        || self.expr_mentions_local(child(c), extra, target_env, target_idx, next);
                });
                found
            }
        }
    }

    fn peel_place(&self, mut s: Scoped<'a>, fuel: u32) -> Scoped<'a> {
        let mut left = fuel;
        loop {
            s.expr = strip_label(s.expr);
            let Some(next) = left.checked_sub(1) else {
                return s;
            };
            left = next;
            let ExprKind::Local(slot) = s.expr.kind else {
                return s;
            };
            match self.lookup(s.env, slot) {
                Some((Slot::Lazy(inner), _)) => s = inner,
                Some((Slot::Let(d), at)) if d.params.is_empty() && !d.recursive => {
                    s = Scoped {
                        expr: &d.body,
                        env: at,
                    };
                }
                _ => return s,
            }
        }
    }

    /// Whether `a` and `b` name the same state variable, local binding, or projection of one
    /// when each is resolved in its own lexical scope
    fn same_place(&self, a: Scoped<'a>, b: Scoped<'a>, fuel: u32) -> bool {
        let Some(next) = fuel.checked_sub(1) else {
            return false;
        };
        let a = self.peel_place(a, 16);
        let b = self.peel_place(b, 16);
        match (&a.expr.kind, &b.expr.kind) {
            (ExprKind::Var(x), ExprKind::Var(y)) | (ExprKind::Primed(x), ExprKind::Primed(y)) => {
                x == y
            }
            (ExprKind::Const(x), ExprKind::Const(y)) => x == y,
            (ExprKind::Lit(x), ExprKind::Lit(y)) => x == y,
            (ExprKind::Prime(x), ExprKind::Prime(y)) => self.same_place(
                Scoped {
                    expr: x,
                    env: a.env,
                },
                Scoped {
                    expr: y,
                    env: b.env,
                },
                next,
            ),
            (ExprKind::Local(x), ExprKind::Local(y)) => {
                match (self.lookup(a.env, *x), self.lookup(b.env, *y)) {
                    (Some((Slot::Shape(_), at_x)), Some((Slot::Shape(_), at_y))) => {
                        at_x == at_y && x.idx == y.idx
                    }
                    _ => false,
                }
            }
            (ExprKind::Field(r1, n1), ExprKind::Field(r2, n2)) => {
                n1 == n2
                    && self.same_place(
                        Scoped {
                            expr: r1,
                            env: a.env,
                        },
                        Scoped {
                            expr: r2,
                            env: b.env,
                        },
                        next,
                    )
            }
            (ExprKind::App(f1, a1), ExprKind::App(f2, a2)) => {
                a1.len() == a2.len()
                    && self.same_place(
                        Scoped {
                            expr: f1,
                            env: a.env,
                        },
                        Scoped {
                            expr: f2,
                            env: b.env,
                        },
                        next,
                    )
                    && a1.iter().zip(a2.iter()).all(|(x, y)| {
                        self.same_place(
                            Scoped {
                                expr: x,
                                env: a.env,
                            },
                            Scoped {
                                expr: y,
                                env: b.env,
                            },
                            next,
                        )
                    })
            }
            _ => false,
        }
    }

    fn arg_domain_of(&self, args: &'a [Expr], f: Scoped<'a>, cx: Cx) -> Option<usize> {
        let [arg] = args else {
            return None;
        };
        let ExprKind::Local(slot) = strip_label(arg).kind else {
            return None;
        };
        let (_, at) = self.lookup(cx.env, slot)?;
        if self.expr_mentions_local(f, 0, at, slot.idx, 32) {
            return None;
        }
        self.univ.iter().position(|u| {
            u.env == at
                && u.idx == slot.idx
                && matches!(u.domain, Some(UnivDomain::DomainOf(g)) if self.same_place(f, g, 16))
        })
    }

    fn single_arg_covers(
        &mut self,
        arg: &'a Expr,
        val: &CanonValue,
        f: Scoped<'a>,
        cx: Cx,
        allow_domain_of: bool,
    ) -> bool {
        let arg = strip_label(arg);
        if let ExprKind::Local(slot) = arg.kind
            && let Some((_, at)) = self.lookup(cx.env, slot)
            && !self.expr_mentions_local(f, 0, at, slot.idx, 32)
            && let Some(u) = self.univ.iter().find(|u| u.env == at && u.idx == slot.idx)
            && let Some(domain) = &u.domain
        {
            return match domain {
                UnivDomain::Set(xs) => xs.contains(val),
                UnivDomain::IntRange(lo, hi) => {
                    matches!(val.node(), Node::Int(i) if i64::from(i) >= *lo && i64::from(i) <= *hi)
                }
                UnivDomain::DomainOf(g) => allow_domain_of && self.same_place(f, *g, 16),
            };
        }
        let v = self.eval(arg, cx);
        self.s.known(v).is_some_and(|v| v == val)
    }

    fn args_cover(&mut self, args: &'a [Expr], key: &CanonValue, f: Scoped<'a>, cx: Cx) -> bool {
        match args {
            [arg] => self.single_arg_covers(arg, key, f, cx, true),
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
                    .all(|(a, k)| self.single_arg_covers(a, k, f, cx, false))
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
        let f_scoped = Scoped {
            expr: f,
            env: cx.env,
        };
        let domain_bind = self.arg_domain_of(args, f_scoped, cx);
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
                    || (!domain_of && !keys.iter().all(|k| self.args_cover(args, k, f_scoped, cx)))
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
                    || (!domain_of && !keys.iter().all(|k| self.args_cover(args, k, f_scoped, cx)))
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
                    if domain_of || self.args_cover(args, &key, f_scoped, cx) {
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
                                self.args_cover(args, &key, f_scoped, cx)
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
                                .is_some_and(|key| self.args_cover(args, &key, f_scoped, cx));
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
            ExprKind::Compose(left, right) => {
                // copyWith starts assigned slots at the corresponding source values.
                // The right operand reads the left result but writes the original slots.
                let mut seed = self.parts(cx.next);
                for (slot, source) in seed.iter_mut().zip(self.parts(cx.now)) {
                    if *slot != Shapes::BOTTOM {
                        *slot = source;
                    }
                }
                let seed = self.state(seed);
                let now = self.act(left, next(seed))?;
                self.act(right, Cx { now, ..cx }).map(next)
            }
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
                let env = self.let_frame(g, cx.env, BinderSite::Let(e.id()));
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
                let env = self.bind(binds, cx, |i| BinderSite::Quant(e.id(), i));
                self.act(body, Cx { env, ..cx }).map(next)
            }
            ExprKind::Quant(true, binds, body) => {
                let site = |i| BinderSite::Quant(e.id(), i);
                match self.contexts(binds, cx, site) {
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
                        let env = self.bind(binds, cx, site);
                        self.act(body, Cx { env, ..cx }).map(next)
                    }
                }
            }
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
                    Some((Slot::Lazy(scoped), _)) => self
                        .act(
                            scoped.expr,
                            Cx {
                                env: scoped.env,
                                ..cx
                            },
                        )
                        .map(next),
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
                let made = self
                    .constructor(f, cx.env, 32)
                    .and_then(|(cons_id, b, body)| {
                        Some((
                            body.expr,
                            self.bind_key(b, key, body.env, args.len(), cons_id)?,
                        ))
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
    fn target(&mut self, lhs: &'a Expr, cx: Cx, _depth: u32) -> Option<VarId> {
        let mut host = InferHost(self);
        let Ok(found) = alias::target(&mut host, lhs, cx.init, cx.env);
        match found {
            AliasTarget::Variable(v) => Some(v),
            AliasTarget::Apart(..)
            | AliasTarget::Argument
            | AliasTarget::NotAVariable
            | AliasTarget::Unresolved(_) => None,
        }
    }

    fn unchanged(&mut self, x: &'a Expr, cx: Cx, _depth: u32) -> ShapeId {
        let mut parts = Vec::new();
        let mut host = InferHost(self);
        if alias::unchanged_parts(&mut host, x, cx.env, Order::Next, &mut parts).is_err() {
            return cx.next;
        }
        let mut next = cx.next;
        for part in parts {
            if let Part::Variable(v) = part
                && self.var(next, v) == Shapes::BOTTOM
            {
                let held = self.var(cx.now, v);
                next = self.set_var(next, v, held);
            }
        }
        next
    }
}

struct InferHost<'i, 'a, 'c>(&'i mut Infer<'a, 'c>);

impl<'a> AliasHost<'a> for InferHost<'_, 'a, '_> {
    type Frames = EnvId;
    type Error = std::convert::Infallible;

    fn ops(&self) -> &'a Ops {
        &self.0.input.program.ops
    }

    fn max_depth(&self) -> u32 {
        warpspec_sema::MAX_UNFOLD_DEPTH
    }

    fn global(&self) -> Self::Frames {
        ROOT
    }

    fn let_group(
        &mut self,
        frames: &Self::Frames,
        site: ExprId,
        group: &'a LetGroup,
    ) -> Self::Frames {
        self.0.let_frame(group, *frames, BinderSite::Let(site))
    }

    fn arguments(
        &mut self,
        callee: &Self::Frames,
        site: ExprId,
        _arities: &[u32],
        args: &'a [Expr],
        caller: &Self::Frames,
    ) -> Result<Self::Frames, Self::Error> {
        let slots = args
            .iter()
            .map(|a| {
                Slot::Lazy(Scoped {
                    expr: a,
                    env: *caller,
                })
            })
            .collect();
        Ok(self.0.push(*callee, BinderSite::LetCall(site), slots))
    }

    fn local(&self, frames: &Self::Frames, slot: LocalSlot) -> Local<'a, Self::Frames> {
        match self.0.lookup(*frames, slot) {
            Some((Slot::Lazy(scoped), _)) => Local::Alias(scoped.expr, scoped.env),
            Some((Slot::Let(d), at)) => Local::Let(d, at),
            Some((Slot::Op(Callee::Global(op)), _)) => Local::Global(op),
            Some((Slot::Op(Callee::Let(d, at)), _)) => Local::Let(d, at),
            Some((Slot::Shape(_) | Slot::Op(Callee::Lambda(..)), _)) | None => Local::Value,
        }
    }

    fn is_kept(&self, op: OpId) -> Result<bool, Self::Error> {
        Ok(kept(self.0.input, op))
    }

    fn is_apart(&self, _fresh: &FreshVar) -> bool {
        false
    }
}

/// Whether an argument must be read where it is used: it may read or assign a next state
fn reads_next(e: &Expr, init: bool) -> bool {
    match &e.kind {
        ExprKind::Primed(_)
        | ExprKind::Prime(_)
        | ExprKind::Unchanged(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..) => true,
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

#[cfg(test)]
mod tests {
    use std::fs;
    use std::sync::Arc;

    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, StartupSnapshot, startup};
    use warpspec_sema::hir::{ExprKind, LocalSlot};

    use super::*;
    use crate::pipeline::control::{PollState, Polling, Unbounded};
    use crate::pipeline::types::{CompileRequest, CompileTarget, EffectGrant};

    fn load_input(name: &str, body: &str, cfg: &str) -> Arc<StartupSnapshot> {
        let dir = tempfile::tempdir().unwrap();
        let tla_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        let tla = format!("---- MODULE {name} ----\nEXTENDS Naturals\n{body}\n====\n");
        fs::write(&tla_path, tla).unwrap();
        fs::write(&cfg_path, cfg).unwrap();
        startup(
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
        .unwrap()
    }

    fn new_infer<'a, 'c>(input: &'a CompilerInput<'a>, control: Polling<'c>) -> Infer<'a, 'c> {
        Infer {
            input,
            s: Shapes::new(&input.startup.tree),
            control,
            halted: None,
            frames: vec![Frame {
                site: BinderSite::Root,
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
        }
    }

    #[test]
    fn distinct_binder_sites_never_alias_and_same_site_memoizes() {
        let snap = load_input(
            "BinderSites",
            r#"VARIABLE f
Helper(k) == k = 1
Init == f = [p \in 1..2 |-> [i \in 1..2 |-> 0]]
Next == UNCHANGED f
Inv == \A p \in 1..2, q \in 1..2 : Helper(p) \/ f[p][q] = 0"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        let req = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let input = snap.compiler_input(req).unwrap();
        let state = PollState::default();
        let mut run = new_infer(&input, Polling::new(&Unbounded, &state));

        let q_expr = input
            .program
            .ops
            .iter()
            .find(|(_, op)| op.name == "Inv")
            .unwrap()
            .1
            .body
            .id();
        let op_id = input
            .program
            .ops
            .iter()
            .find(|(_, op)| op.name == "Helper")
            .unwrap()
            .0;
        let shape = run.s.int(Span::new(1, 2));
        let slot = vec![Slot::Shape(shape)];

        let q0 = run.push(ROOT, BinderSite::Quant(q_expr, 0), slot.clone());
        let q1 = run.push(ROOT, BinderSite::Quant(q_expr, 1), slot.clone());
        let call = run.push(ROOT, BinderSite::Call(op_id), slot.clone());
        let func = run.push(ROOT, BinderSite::FuncCons(q_expr, 0), slot.clone());
        let q0_again = run.push(ROOT, BinderSite::Quant(q_expr, 0), slot);

        assert_eq!(q0, q0_again);
        assert_ne!(q0, q1);
        assert_ne!(q0, call);
        assert_ne!(q0, func);
        assert_ne!(q1, call);

        // narrowing a slot preserves its original BinderSite
        let narrowed = run.s.int(Span::new(1, 1));
        let q0_narrow = run.replaced(q0, LocalSlot { depth: 0, idx: 0 }, narrowed);
        let call_narrow = run.replaced(call, LocalSlot { depth: 0, idx: 0 }, narrowed);
        assert_ne!(q0_narrow, call_narrow);
        assert_eq!(
            run.frames[q0_narrow.0 as usize].site,
            BinderSite::Quant(q_expr, 0)
        );
        assert_eq!(
            run.frames[call_narrow.0 as usize].site,
            BinderSite::Call(op_id)
        );
    }

    #[test]
    fn same_place_tracks_scopes_across_nested_and_shadowed_quantifiers() {
        let snap = load_input(
            "ScopedPlace",
            r#"VARIABLE f
Init == f = [p \in 1..2 |-> [i \in 1..2 |-> 0]]
Next == UNCHANGED f
Inv == \A p \in 1..2 : \A i \in DOMAIN f[p] : \A q \in 1..2 : f[p][i] <= 5 /\ f[q][i] <= 5"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        let req = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let input = snap.compiler_input(req).unwrap();
        let state = PollState::default();
        let mut run = new_infer(&input, Polling::new(&Unbounded, &state));

        let inv = &input
            .program
            .ops
            .iter()
            .find(|(_, op)| op.name == "Inv")
            .unwrap()
            .1
            .body;
        let ExprKind::Quant(true, _, mid) = &inv.kind else {
            panic!("expected outer quantifier");
        };
        let ExprKind::Quant(true, mid_binds, inner) = &mid.kind else {
            panic!("expected middle quantifier");
        };
        let ExprKind::Builtin(BuiltinId::Domain, dom_args) = &mid_binds[0].set.kind else {
            panic!("expected DOMAIN f[p]");
        };
        let outer_fp = &dom_args[0];
        let ExprKind::Quant(true, _, body) = &inner.kind else {
            panic!("expected inner quantifier");
        };
        let ExprKind::And(conjuncts) = &body.kind else {
            panic!("expected conjunction");
        };
        let ExprKind::Builtin(BuiltinId::Le, le_p) = &conjuncts[0].kind else {
            panic!("expected Le");
        };
        let ExprKind::App(inner_fp, _) = &le_p[0].kind else {
            panic!("expected f[p][i]");
        };
        let ExprKind::Builtin(BuiltinId::Le, le_q) = &conjuncts[1].kind else {
            panic!("expected Le");
        };
        let ExprKind::App(inner_fq, _) = &le_q[0].kind else {
            panic!("expected f[q][i]");
        };

        let dom_shape = run.s.int(Span::new(1, 2));
        let env_p = run.push(
            ROOT,
            BinderSite::Quant(inv.id(), 0),
            vec![Slot::Shape(dom_shape)],
        );
        let env_i = run.push(
            env_p,
            BinderSite::Quant(mid.id(), 0),
            vec![Slot::Shape(dom_shape)],
        );
        let env_q = run.push(
            env_i,
            BinderSite::Quant(inner.id(), 0),
            vec![Slot::Shape(dom_shape)],
        );

        let dom_place = Scoped {
            expr: outer_fp,
            env: env_p,
        };
        let same_p = Scoped {
            expr: inner_fp,
            env: env_q,
        };
        let shadowed_q = Scoped {
            expr: inner_fq,
            env: env_q,
        };

        assert!(
            run.same_place(dom_place, same_p, 16),
            "outer f[p] must match f[p] referenced at a deeper LocalSlot depth"
        );
        assert!(
            !run.same_place(dom_place, shadowed_q, 16),
            "outer f[p] must not alias inner f[q] even with identical slot shapes"
        );
    }
}
