//! The states an action leads to

use warpspec_sema::alias;
use warpspec_sema::alias::{Order, Part, Target as AliasTarget};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, VarId};

use super::super::callgraph::kept;
use super::super::shape::{ShapeId, Shapes};
use super::frames::{BinderSite, Callee, InferHost, Slot};
use super::{Cx, Infer, MAX_DEPTH, Next};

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
                let mut seed = self.parts(cx.next.state);
                for (slot, source) in seed.iter_mut().zip(self.parts(cx.now)) {
                    if *slot != Shapes::BOTTOM {
                        *slot = source;
                    }
                }
                let seed = Next {
                    state: self.state(seed),
                    ..cx.next
                };
                let now = self.act(left, next(seed))?.state;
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
            ExprKind::Eq(lhs, rhs) => {
                let Some(v) = self.target(lhs, cx, 0) else {
                    return self.guard(e, cx);
                };
                self.assign_or_test(e, v, cx, |s| s.eval(rhs, cx))
            }
            ExprKind::In(lhs, set) => {
                let Some(v) = self.target(lhs, cx, 0) else {
                    return self.guard(e, cx);
                };
                self.assign_or_test(e, v, cx, |s| {
                    let set = s.eval(set, cx);
                    s.s.elem(set)
                })
            }
            ExprKind::Builtin(BuiltinId::Subseteq, args) => {
                let [lhs, set] = args.as_slice() else {
                    return self.guard(e, cx);
                };
                let Some(v) = self.target(lhs, cx, 0) else {
                    return self.guard(e, cx);
                };
                self.assign_or_test(e, v, cx, |s| {
                    let set = s.eval(set, cx);
                    s.s.open(set)
                })
            }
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
        made.into_iter().reduce(|a, b| self.join_paths(a, b))
    }

    /// After `e`, which gives `v` a value of the shape `value` on the paths that have not
    /// assigned it, and tests it on those that have
    fn assign_or_test(
        &mut self,
        e: &'a Expr,
        v: VarId,
        cx: Cx,
        value: impl FnOnce(&mut Self) -> ShapeId,
    ) -> Option<Cx> {
        let unassigned = self.var(cx.next.state, v) == Shapes::BOTTOM;
        if !unassigned && self.var(cx.next.partly, v) == Shapes::BOTTOM {
            return self.guard(e, cx);
        }
        let x = value(self);
        let next = self.assigned(v, x, cx.next);
        let assigned = (x != Shapes::BOTTOM).then_some(next);
        let tested = match unassigned {
            true => None,
            false => {
                let next = Next {
                    partly: next.partly,
                    ..cx.next
                };
                self.guard(e, Cx { next, ..cx }).map(|cx| cx.next)
            }
        };
        let next = self.either(assigned.into_iter().chain(tested).collect())?;
        Some(Cx { next, ..cx })
    }

    /// `next` where every path gives `v` a value of the shape `x`
    fn assigned(&mut self, v: VarId, x: ShapeId, next: Next) -> Next {
        Next {
            state: self.set_var(next.state, v, x),
            partly: self.set_var(next.partly, v, Shapes::BOTTOM),
        }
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
            let Part::Variable(v) = part else { continue };
            let given = self.var(next.state, v);
            if given == Shapes::BOTTOM || self.var(next.partly, v) != Shapes::BOTTOM {
                let held = self.var(cx.now, v);
                let x = self.s.join(given, held);
                next = self.assigned(v, x, next);
            }
        }
        next
    }
}
