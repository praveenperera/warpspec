//! What a compiled expression is, in the interpreter's frames, to the level rules every
//! engine shares ([`warpspec_sema::level`])
//!
//! A compiled expression names its locals by slot: each binder pushes one frame. A walk
//! tracks the frames it entered inside the expression it began at ([`Ctx`]) and reads any
//! slot beyond them from the run's frames ([`Env`]), as [`Outer`] says

use std::cell::Cell;
use std::rc::Rc;

use warpspec_sema::level::{
    Form, JavaOp, LevelHost, LevelWalk, Unfold, from_rank, reads_by_args, sany_ignores,
};

pub(crate) use warpspec_sema::level::{Level, LevelSemantics};

use crate::eval::{Binding, Closure, Env, lookup};
use warpspec_sema::hir::{
    BuiltinId, Expr, ExprId, ExprKind, LetDef, LetGroup, LocalSlot, OpDef, OpId, PathEl,
};

/// What the run's frames beneath a walked expression are to the level rules
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Outer {
    /// What the run bound: an argument counts as its expression, read where it was passed,
    /// as TLC's bound on the level reads a `LazyValue` in its context
    Bound,
    /// The formal parameters and bound names of the definition the expression is written in,
    /// constants to SANY, save a LET definition, which is its body
    Formal,
}

/// The frames a walk entered inside the expression it began at, innermost first, over the
/// run's frames
#[derive(Clone)]
pub(crate) struct Ctx<'p> {
    env: Env<'p>,
    frames: Option<Rc<Frame<'p>>>,
    len: u32,
}

struct Frame<'p> {
    /// This frame's own number, unique within the walk, so a scope keeps one identity while a
    /// frame freed and allocated again at its address never takes it
    id: u64,
    kind: Kind<'p>,
    up: Option<Rc<Frame<'p>>>,
}

enum Kind<'p> {
    /// Names bound to values the walk does not know, constants to it
    Bound,
    /// The parameters of a body [`LevelSemantics::SanyLexical`] reads in place of a call,
    /// bound to the call's arguments in the caller's frames
    Params(&'p [Expr], Ctx<'p>),
    /// The definitions of a LET [`LevelSemantics::SanyLexical`] reads, with the frames
    /// around the LET
    Let(&'p LetGroup, Ctx<'p>),
    /// The definitions of a LET [`LevelSemantics::TlcBound`] reads: non-private defs read as
    /// constants (TLC binds `LetInNode.getLets()` to `IntValue.ValOne`), while private
    /// `LET INSTANCE` helpers unfold on use
    LetTlc(&'p LetGroup, Ctx<'p>),
}

impl<'p> Ctx<'p> {
    /// The run's frames `env`, with no frame entered inside the expression
    pub(crate) fn new(env: &Env<'p>) -> Self {
        Ctx {
            env: env.clone(),
            frames: None,
            len: 0,
        }
    }

    fn push(&self, walk: &IrLevels<'p>, kind: Kind<'p>) -> Self {
        Ctx {
            env: self.env.clone(),
            frames: Some(Rc::new(Frame {
                id: walk.next_frame(),
                kind,
                up: self.frames.clone(),
            })),
            len: self.len + 1,
        }
    }

    fn bound(&self, walk: &IrLevels<'p>, n: usize) -> Self {
        (0..n).fold(self.clone(), |c, _| c.push(walk, Kind::Bound))
    }

    /// The identity of this scope: the frame the walk entered last and the run's frames
    /// beneath, which a level read in it is kept by
    fn scope(&self) -> Scope {
        Scope {
            frame: self.frames.as_ref().map_or(0, |f| f.id),
            env: self.env.as_ref().map_or(0, |f| Rc::as_ptr(f) as usize),
        }
    }

    /// The frame the walk entered `depth` frames out, if it entered that many
    fn frame(&self, depth: u32) -> Option<&Kind<'p>> {
        let mut f = self.frames.as_deref()?;
        for _ in 0..depth {
            f = f.up.as_deref()?;
        }
        Some(&f.kind)
    }
}

/// A node of a level walk
#[derive(Clone)]
pub(crate) enum Node<'p> {
    /// A global operator itself, its parameters constants
    Op(OpId),
    /// An expression in frames
    Expr(&'p Expr, Ctx<'p>),
}

/// The identity of a scope a body is read in ([`Ctx::scope`])
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct Scope {
    frame: u64,
    env: usize,
}

/// The identity of what a walk unfolds
#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) enum Key {
    Op(OpId),
    /// An expression read in a scope: a LET definition's body in the scope around its LET,
    /// or an argument in its caller's, whose level is the same at every reference there
    Expr(ExprId, Scope),
}

/// The interpreter's compiled operators, as the level rules read them
pub(crate) struct IrLevels<'p> {
    last_frame: Cell<u64>,
    pub(crate) ops: &'p [OpDef],
    pub(crate) outer: Outer,
}

/// The level a call of the built-in operator `bi` counts at least under `sem`, and whether
/// its argument `arg` counts too
fn builtin_level(bi: BuiltinId, sem: LevelSemantics) -> (Level, impl Fn(usize) -> bool) {
    let least = match sem {
        LevelSemantics::SanyLexical => Level::Constant,
        LevelSemantics::TlcBound => {
            JavaOp::of_builtin(bi).map_or(Level::Constant, JavaOp::min_level)
        }
    };
    (least, move |arg| {
        sem == LevelSemantics::TlcBound || !sany_ignores(bi, arg)
    })
}

fn key(e: &Expr, scope: Scope) -> Key {
    Key::Expr(e.id(), scope)
}

impl<'p> IrLevels<'p> {
    fn new(ops: &'p [OpDef], outer: Outer) -> Self {
        Self {
            ops,
            outer,
            last_frame: Cell::new(0),
        }
    }

    fn next_frame(&self) -> u64 {
        let id = self
            .last_frame
            .get()
            .checked_add(1)
            .expect("level frame limit");
        self.last_frame.set(id);
        id
    }

    fn least(&self, id: OpId) -> Level {
        from_rank(self.ops[id.index()].least_level)
    }

    /// Operator `id`'s body, read as a call with `args` from `c` reads it
    fn call(
        &self,
        id: OpId,
        args: Option<(&'p [Expr], &Ctx<'p>)>,
        sem: LevelSemantics,
    ) -> Unfold<Node<'p>, Key> {
        let op = &self.ops[id.index()];
        let by_args = args.is_some_and(|(xs, _)| {
            reads_by_args(sem, op.params.iter().map(|&a| a as usize), xs.len())
        });
        let top = Ctx::new(&None);
        let frames = match (sem, args) {
            _ if op.params.is_empty() => top,
            (LevelSemantics::SanyLexical, Some((xs, c))) => {
                top.push(self, Kind::Params(xs, c.clone()))
            }
            _ => top.push(self, Kind::Bound),
        };
        Unfold {
            key: Key::Op(id),
            body: Node::Expr(&op.body, frames),
            // a body whose parameters stand for the arguments is a different level at each
            // call, unless the walk tells the calls apart by their arguments' levels
            memo: op.params.is_empty()
                || args.is_none()
                || sem == LevelSemantics::TlcBound
                || by_args,
            by_args,
        }
    }

    /// A LET definition with parameters, in `home`, the frames of the scope `around` its LET,
    /// called with `args` from `c`
    fn let_call(
        &self,
        d: &'p LetDef,
        home: Ctx<'p>,
        around: Scope,
        args: &'p [Expr],
        c: &Ctx<'p>,
        sem: LevelSemantics,
    ) -> Form<Node<'p>, Key> {
        let by_args = reads_by_args(sem, d.params.iter().map(|&a| a as usize), args.len());
        let frames = match sem {
            LevelSemantics::SanyLexical => home.push(self, Kind::Params(args, c.clone())),
            LevelSemantics::TlcBound => home.push(self, Kind::Bound),
        };
        let body = &d.body;
        Form::Use {
            least: Level::Constant,
            args: nodes(args, c),
            unfold: Some(Unfold {
                // the body closes over the scope around its LET, so its level is kept for that
                // scope alone, and only where the call's arguments count by their levels
                key: key(body, around),
                body: Node::Expr(body, frames),
                memo: sem == LevelSemantics::TlcBound || by_args,
                by_args,
            }),
        }
    }

    /// What slot `s` of `c` read as a value is
    fn local(&self, s: LocalSlot, c: &Ctx<'p>, sem: LevelSemantics) -> Form<Node<'p>, Key> {
        // what a name stands for is read in one scope at every reference to it, so its level
        // is kept for that scope: a chain of LET definitions each naming the one before twice
        // is walked once per definition, not once per path through the chain
        let lazy = |body: &'p Expr, at: Ctx<'p>, scope: Scope| Form::Use {
            least: Level::Constant,
            args: Vec::new(),
            unfold: Some(Unfold {
                key: key(body, scope),
                body: Node::Expr(body, at),
                memo: true,
                by_args: false,
            }),
        };
        let definition = |d: &'p LetDef, home: &Ctx<'p>, around| {
            if !d.params.is_empty() && sem == LevelSemantics::TlcBound {
                return Form::Constant;
            }
            lazy(
                &d.body,
                home.bound(self, usize::from(!d.params.is_empty())),
                around,
            )
        };
        if let Some(k) = c.frame(s.depth) {
            return match k {
                Kind::Bound => Form::Constant,
                Kind::Params(xs, caller) => match xs.get(s.idx as usize) {
                    Some(x) => lazy(x, caller.clone(), caller.scope()),
                    None => Form::Constant,
                },
                Kind::Let(g, before) => definition(
                    &g.defs[s.idx as usize],
                    &before.push(self, Kind::Let(g, before.clone())),
                    before.scope(),
                ),
                Kind::LetTlc(g, before) => {
                    let d = &g.defs[s.idx as usize];
                    if d.body.let_private {
                        definition(
                            d,
                            &before.push(self, Kind::LetTlc(g, before.clone())),
                            before.scope(),
                        )
                    } else {
                        Form::Constant
                    }
                }
            };
        }
        let s = LocalSlot {
            depth: s.depth - c.len,
            idx: s.idx,
        };
        let (b, frame) = lookup(&c.env, s);
        match b {
            Binding::Thunk(x, e) | Binding::Arg(x, e, _) if self.outer == Outer::Bound => {
                let at = Ctx::new(e);
                let scope = at.scope();
                lazy(x, at, scope)
            }
            Binding::Let(d, ..) => {
                let home = Ctx::new(&Some(frame.clone()));
                definition(d, &home, home.scope())
            }
            Binding::Op(op) if self.outer == Outer::Bound && sem == LevelSemantics::SanyLexical => {
                match op {
                    Closure::Global(id) => self.form(&Node::Op(*id), sem),
                    Closure::Let(d, f) => {
                        let home = Ctx::new(&Some(f.clone()));
                        definition(d, &home, home.scope())
                    }
                    Closure::Lambda(l, e) => {
                        let home = Ctx::new(e);
                        lazy(&l.body, home.push(self, Kind::Bound), home.scope())
                    }
                    Closure::Undefined => Form::Constant,
                }
            }
            Binding::Val(..) | Binding::Op(_) | Binding::Thunk(..) | Binding::Arg(..) => {
                Form::Constant
            }
        }
    }

    /// What slot `s` of `c` applied to `args` is
    fn call_local(
        &self,
        s: LocalSlot,
        args: &'p [Expr],
        c: &Ctx<'p>,
        sem: LevelSemantics,
    ) -> Form<Node<'p>, Key> {
        // an operator argument applied: its arguments and what it is count, which never
        // reads below SANY's level of a LAMBDA or an operator applied to them
        let counted = |also: Option<Node<'p>>| {
            let mut v = nodes(args, c);
            v.extend(also);
            Form::Other(v)
        };
        if let Some(k) = c.frame(s.depth) {
            return match k {
                Kind::Bound => counted(None),
                Kind::Params(xs, caller) => match xs.get(s.idx as usize) {
                    Some(x) => counted(Some(Node::Expr(x, caller.clone()))),
                    None => counted(None),
                },
                Kind::Let(g, before) => {
                    let d = &g.defs[s.idx as usize];
                    let home = before.push(self, Kind::Let(g, before.clone()));
                    self.let_call(d, home, before.scope(), args, c, sem)
                }
                Kind::LetTlc(g, before) => {
                    let d = &g.defs[s.idx as usize];
                    if d.body.let_private {
                        let home = before.push(self, Kind::LetTlc(g, before.clone()));
                        self.let_call(d, home, before.scope(), args, c, sem)
                    } else {
                        Form::Other(nodes(args, c))
                    }
                }
            };
        }
        let s = LocalSlot {
            depth: s.depth - c.len,
            idx: s.idx,
        };
        let (b, frame) = lookup(&c.env, s);
        match b {
            Binding::Op(Closure::Global(id)) if self.outer == Outer::Bound => Form::Use {
                least: self.least(*id),
                args: nodes(args, c),
                unfold: Some(self.call(*id, Some((args, c)), sem)),
            },
            Binding::Let(d, ..) => {
                let home = Ctx::new(&Some(frame.clone()));
                let around = home.scope();
                self.let_call(d, home, around, args, c, sem)
            }
            Binding::Op(Closure::Lambda(l, e)) if self.outer == Outer::Bound => counted(Some(
                Node::Expr(&l.body, Ctx::new(e).push(self, Kind::Bound)),
            )),
            Binding::Op(Closure::Let(d, f)) if self.outer == Outer::Bound => {
                let home = Ctx::new(&Some(f.clone()));
                let around = home.scope();
                self.let_call(d, home, around, args, c, sem)
            }
            _ => counted(None),
        }
    }
}

fn nodes<'p>(xs: &'p [Expr], c: &Ctx<'p>) -> Vec<Node<'p>> {
    xs.iter().map(|x| Node::Expr(x, c.clone())).collect()
}

impl<'p> LevelHost for IrLevels<'p> {
    type Node = Node<'p>;
    type Key = Key;

    fn form(&self, n: &Node<'p>, sem: LevelSemantics) -> Form<Node<'p>, Key> {
        let (e, c) = match n {
            Node::Op(id) => {
                return Form::Use {
                    least: self.least(*id),
                    args: Vec::new(),
                    unfold: Some(self.call(*id, None, sem)),
                };
            }
            Node::Expr(e, c) => (*e, c),
        };
        // TLC's `getLevelBoundAppl` checks `opName.getVarLoc() >= 0` before lookup for every
        // non-builtin `OpApplNode` and immediately returns `Level::State`
        if sem == LevelSemantics::TlcBound && e.named_as_variable {
            return Form::Variable;
        }
        if sem == LevelSemantics::TlcBound
            && let Some(lvl) = &e.level_body
        {
            return Form::Other(vec![Node::Expr(lvl, c.clone())]);
        }
        let at = |x: &'p Expr| Node::Expr(x, c.clone());
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::Const(_)
            | ExprKind::EvalError(_)
            | ExprKind::Unsupported(_) => Form::Constant,
            ExprKind::Var(_) | ExprKind::Fresh(_) => Form::Variable,
            ExprKind::Local(s) => self.local(*s, c, sem),
            ExprKind::CallLocal(s, args) => self.call_local(*s, args, c, sem),
            ExprKind::Primed(_) => Form::Action(Vec::new()),
            ExprKind::Prime(x) | ExprKind::Unchanged(x) => Form::Action(vec![at(x)]),
            ExprKind::SquareAct(a, v) | ExprKind::AngleAct(a, v) | ExprKind::Compose(a, v) => {
                Form::Action(vec![at(a), at(v)])
            }
            ExprKind::Enabled(x) => Form::Enabled(vec![at(x)]),
            ExprKind::Temporal(..) => Form::Temporal,
            ExprKind::Call(id, args) => Form::Use {
                least: self.least(*id),
                args: nodes(args, c),
                unfold: Some(self.call(*id, Some((args, c)), sem)),
            },
            // TLC's getLevelBound returns zero for an OpArgNode, including a LAMBDA
            ExprKind::OpRef(_) | ExprKind::Lambda(_) if sem == LevelSemantics::TlcBound => {
                Form::Constant
            }
            ExprKind::OpRef(id) => Form::Use {
                least: self.least(*id),
                args: Vec::new(),
                unfold: Some(self.call(*id, None, sem)),
            },
            ExprKind::Builtin(bi, args) => {
                let (least, reads) = builtin_level(*bi, sem);
                Form::Use {
                    least,
                    args: (0..)
                        .zip(args)
                        .filter(|&(i, _)| reads(i))
                        .map(|(_, x)| at(x))
                        .collect(),
                    unfold: None,
                }
            }
            ExprKind::Let(g, body) => match sem {
                LevelSemantics::SanyLexical => Form::Let {
                    defs: Vec::new(),
                    body: Node::Expr(body, c.push(self, Kind::Let(g, c.clone()))),
                },
                // TLC walks each definition in SANY's `LetInNode.getLets()` (non-private defs)
                // with those names bound to constants, while private `LET INSTANCE` helpers
                // unfold on use
                LevelSemantics::TlcBound => {
                    let inner = c.push(self, Kind::LetTlc(g, c.clone()));
                    Form::Let {
                        defs: g
                            .defs
                            .iter()
                            .filter(|d| !d.body.let_private)
                            .map(|d| {
                                Node::Expr(
                                    &d.body,
                                    inner.bound(self, usize::from(!d.params.is_empty())),
                                )
                            })
                            .collect(),
                        body: Node::Expr(body, inner),
                    }
                }
            },
            _ => Form::Other(
                self.children(e, c)
                    .into_iter()
                    .map(|(x, c)| Node::Expr(x, c))
                    .collect(),
            ),
        }
    }
}

impl<'p> IrLevels<'p> {
    /// The direct subexpressions of `e` in `c`, each in the frames `e` binds around it
    fn children(&self, e: &'p Expr, c: &Ctx<'p>) -> Vec<(&'p Expr, Ctx<'p>)> {
        let at = |x: &'p Expr| (x, c.clone());
        let under = |x: &'p Expr, n: usize| (x, c.bound(self, n));
        match &e.kind {
            ExprKind::Lambda(l) => vec![under(&l.body, 1)],
            ExprKind::Let(g, body) => {
                let inner = c.push(self, Kind::Let(g, c.clone()));
                g.defs
                    .iter()
                    .map(|d| {
                        let params = usize::from(!d.params.is_empty());
                        (&d.body, inner.bound(self, params))
                    })
                    .chain([(&**body, inner.clone())])
                    .collect()
            }
            ExprKind::Quant(_, bs, body)
            | ExprKind::FuncCons(bs, body)
            | ExprKind::SetMap(body, bs) => {
                let sets = bs.iter().map(|b| at(&b.set));
                sets.chain([under(body, bs.len())]).collect()
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                vec![at(&b.set), under(body, 1)]
            }
            ExprKind::Except(f, ups) => {
                let mut v = vec![at(f)];
                for (path, x) in ups {
                    for el in path {
                        if let PathEl::Idx(ix) = el {
                            v.extend(ix.iter().map(at));
                        }
                    }
                    v.push(under(x, 1));
                }
                v
            }
            _ => {
                let mut v = Vec::new();
                e.each_child(&mut |x| v.push(at(x)));
                v
            }
        }
    }
}

/// An expression in the frames entered since the body of the definition it is written in,
/// which has no parameters
pub(crate) struct Scoped<'p> {
    walk: Rc<IrLevels<'p>>,
    expr: &'p Expr,
    frames: Ctx<'p>,
}

impl<'p> Scoped<'p> {
    /// The body `expr` of a definition without parameters, or an expression the cfg names
    pub(crate) fn top(ops: &'p [OpDef], expr: &'p Expr) -> Self {
        Self {
            walk: Rc::new(IrLevels::new(ops, Outer::Formal)),
            expr,
            frames: Ctx::new(&None),
        }
    }

    pub(crate) fn expr(&self) -> &'p Expr {
        self.expr
    }

    /// Every direct subexpression
    pub(crate) fn children(&self) -> Vec<Self> {
        self.walk
            .children(self.expr, &self.frames)
            .into_iter()
            .map(|(expr, frames)| Self {
                walk: self.walk.clone(),
                expr,
                frames,
            })
            .collect()
    }

    /// Whether a quantifier, a parameter or another binder is around the expression, a LET's
    /// definitions aside
    pub(crate) fn binds_name(&self) -> bool {
        (0..self.frames.len).any(|depth| matches!(self.frames.frame(depth), Some(Kind::Bound)))
    }

    /// Whether the expression names a definition of a LET around it
    pub(crate) fn names_let(&self) -> bool {
        match &self.expr.kind {
            ExprKind::Local(s) | ExprKind::CallLocal(s, _) => {
                matches!(self.frames.frame(s.depth), Some(Kind::Let(..)))
            }
            _ => false,
        }
    }

    /// The level SANY gives the expression where it is written
    pub(crate) fn sany_level(&self) -> Level {
        let walk = IrLevels {
            last_frame: self.walk.last_frame.clone(),
            ops: self.walk.ops,
            outer: self.walk.outer,
        };
        warpspec_sema::level::level_of(
            walk,
            &Node::Expr(self.expr, self.frames.clone()),
            LevelSemantics::SanyLexical,
        )
    }
}

/// Each operator's level under `sem`, its parameters constants
pub(crate) fn op_levels(ops: &[OpDef], sem: LevelSemantics) -> Vec<Level> {
    let mut w = LevelWalk::new(IrLevels::new(ops, Outer::Bound), sem);
    (0..ops.len())
        .map(|i| w.level(&Node::Op(OpId::from_index(i))))
        .collect()
}

/// The level of `e` under `sem`, in the run's frames `env`, which are `outer`
pub(crate) fn expr_level<'p>(
    ops: &'p [OpDef],
    e: &'p Expr,
    env: &Env<'p>,
    sem: LevelSemantics,
    outer: Outer,
) -> Level {
    warpspec_sema::level::level_of(
        IrLevels::new(ops, outer),
        &Node::Expr(e, Ctx::new(env)),
        sem,
    )
}

/// TLC's bound on the level of `e` (`getLevelBound`) in the run's frames `env`
pub(crate) fn bound<'p>(ops: &'p [OpDef], e: &'p Expr, env: &Env<'p>) -> Level {
    expr_level(ops, e, env, LevelSemantics::TlcBound, Outer::Bound)
}
