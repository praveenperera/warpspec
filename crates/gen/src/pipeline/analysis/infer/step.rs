//! The states an action leads to

use warpspec_sema::alias;
use warpspec_sema::alias::{Order, Part, Target as AliasTarget};
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, VarId};

use super::super::callgraph::kept;
use super::super::shape::{ShapeId, Shapes};
use super::frames::{BinderSite, Callee, InferHost, Scoped, Slot};
use super::{Cx, EnvId, Infer, MAX_DEPTH, Next};

impl<'a> Infer<'a, '_> {
    // actions

    /// The next state after the action `e`, none where it takes no step
    pub(super) fn act(&mut self, e: &'a Expr, cx: Cx) -> Option<Next> {
        self.step(e, cx).map(|cx| cx.next)
    }

    /// Where the conjuncts after the action `e` are read
    pub(super) fn step(&mut self, e: &'a Expr, cx: Cx) -> Option<Cx> {
        if self.halted.is_some() {
            return None;
        }
        let next = |next: Next| Cx { next, ..cx };
        match &e.kind {
            ExprKind::Compose(left, right) => {
                // copyWith starts assigned slots at the corresponding source values.
                // The right operand reads the left result but writes the original slots.
                let mut seed = self.parts(cx.next.vars);
                for (slot, source) in seed.iter_mut().zip(self.parts(cx.now)) {
                    if *slot != Shapes::BOTTOM {
                        *slot = source;
                    }
                }
                let seed = Next {
                    vars: self.state(seed),
                    ..cx.next
                };
                let now = self.act(left, next(seed))?.vars;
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
                let made: Vec<Next> = xs.iter().filter_map(|x| self.act(x, cx)).collect();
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
                        self.every(binds, body, env, cx).map(next)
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
            ExprKind::Eq(lhs, rhs) => {
                let v = self.target(lhs, cx, 0);
                self.write(e, v, cx, |s| s.eval(rhs, cx))
            }
            ExprKind::In(lhs, set) => {
                let v = self.target(lhs, cx, 0);
                self.write(e, v, cx, |s| {
                    let set = s.eval(set, cx);
                    s.s.elem(set)
                })
            }
            ExprKind::Builtin(BuiltinId::Subseteq, args) => match args.as_slice() {
                [lhs, set] => {
                    let v = self.target(lhs, cx, 0);
                    self.write(e, v, cx, |s| {
                        let set = s.eval(set, cx);
                        s.s.open(set)
                    })
                }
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
    pub(super) fn called(&mut self, body: &'a Expr, cx: Cx) -> Option<Next> {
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

    fn either(&mut self, made: Vec<Next>) -> Option<Next> {
        made.into_iter().reduce(|a, b| self.either_next(a, b))
    }

    /// The next state after `body` holds for every member of domains this analysis does not
    /// list. The first member may assign what the next one tests, or assign on some paths
    /// alone, and no member may be there at all
    fn every(&mut self, binds: &'a [Bind], body: &'a Expr, env: EnvId, cx: Cx) -> Option<Next> {
        let some = binds.iter().all(|b| {
            let set = self.eval(&b.set, cx);
            let scoped = Scoped {
                expr: &b.set,
                env: cx.env,
            };
            self.is_non_empty(set, scoped, cx)
        });
        let Some(first) = self.act(body, Cx { env, ..cx }) else {
            return (!some).then_some(cx.next);
        };
        let free = |s: &Self, next: Next| {
            let vars = s.parts(next.vars);
            vars.iter().filter(|x| **x == Shapes::BOTTOM).count()
        };
        if free(self, first) == free(self, cx.next) && first.open == cx.next.open {
            return Some(first);
        }
        // a path has as many assignments as variables at most, and its other members only test
        let mut all = first;
        for _ in 0..free(self, cx.next) + self.opens[cx.next.open.0].len() {
            let Some(next) = self.act(
                body,
                Cx {
                    env,
                    next: all,
                    ..cx
                },
            ) else {
                break;
            };
            let more = self.either_next(all, next);
            if more == all {
                break;
            }
            all = more;
        }
        if some {
            return Some(all);
        }
        // with no member nothing is assigned. What a test says of a variable assigned before
        // is kept, as for any other universal
        let none = (self
            .parts(cx.next.vars)
            .into_iter()
            .zip(self.parts(all.vars)))
        .map(|(before, after)| {
            if before == Shapes::BOTTOM {
                before
            } else {
                after
            }
        })
        .collect();
        let none = Next {
            vars: self.state(none),
            ..cx.next
        };
        Some(self.either_next(all, none))
    }

    /// Where the conjuncts after `e` are read, which assigns `v` a value of the shape `value`
    /// reads on the paths that have not assigned it, and tests it on the others
    fn write(
        &mut self,
        e: &'a Expr,
        v: Option<VarId>,
        cx: Cx,
        value: impl FnOnce(&mut Self) -> ShapeId,
    ) -> Option<Cx> {
        let Some(v) = v else {
            return self.guard(e, cx);
        };
        let free = self.var(cx.next.vars, v) == Shapes::BOTTOM;
        if !free && !self.is_open(cx.next, v) {
            return self.guard(e, cx);
        }
        let x = value(self);
        let written = self.assign(v, x, cx);
        if free {
            return written;
        }
        let tested = self.guard(e, cx).map(|cx| {
            let held = self.var(cx.next.vars, v);
            self.assigned(cx.next, v, held)
        });
        let made = tested.into_iter().chain(written.map(|cx| cx.next));
        let next = self.either(made.collect())?;
        Some(Cx { next, ..cx })
    }

    pub(super) fn assign(&mut self, v: VarId, x: ShapeId, cx: Cx) -> Option<Cx> {
        (x != Shapes::BOTTOM).then(|| Cx {
            next: self.assigned(cx.next, v, x),
            ..cx
        })
    }

    pub(super) fn guard(&mut self, e: &'a Expr, cx: Cx) -> Option<Cx> {
        let v = self.eval(e, cx);
        if self.s.truth(v) == Some(false) {
            return None;
        }
        self.assume(e, true, cx, 0)
    }

    /// The variable an equation or membership with `lhs` on its left assigns
    pub(super) fn target(&mut self, lhs: &'a Expr, cx: Cx, _depth: u32) -> Option<VarId> {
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

    pub(super) fn unchanged(&mut self, x: &'a Expr, cx: Cx, _depth: u32) -> Next {
        let mut parts = Vec::new();
        let mut host = InferHost(self);
        if alias::unchanged_parts(&mut host, x, cx.env, Order::Next, &mut parts).is_err() {
            return cx.next;
        }
        let mut next = cx.next;
        for part in parts {
            let Part::Variable(v) = part else {
                continue;
            };
            let made = self.var(next.vars, v);
            if made == Shapes::BOTTOM || self.is_open(next, v) {
                let held = self.var(cx.now, v);
                let held = self.s.join(made, held);
                next = self.assigned(next, v, held);
            }
        }
        next
    }
}
