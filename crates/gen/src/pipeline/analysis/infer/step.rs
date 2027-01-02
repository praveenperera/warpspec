//! The states an action leads to

use warpspec_sema::alias;
use warpspec_sema::alias::{Order, Part, Target as AliasTarget};
use warpspec_sema::evaluation::{Entry, Walk};
use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, VarId};

use super::super::callgraph::kept;
use super::super::shape::{ShapeId, Shapes};
use super::eval::EACH_MEMBER;
use super::frames::{BinderSite, Callee, InferHost, Scoped, Slot};
use super::{Cx, End, EnvId, Infer, MAX_DEPTH, MAX_RESTS, NO_REST, Next, Rest, RestId};

/// Where the conjuncts after a walk from `cx` are read
fn after(cx: Cx, end: End) -> Cx {
    Cx {
        now: end.walked.unwrap_or(cx.now),
        next: end.next,
        walked: cx.walked || end.walked.is_some(),
        ..cx
    }
}

/// A walk that leaves the state the conjuncts after it read
fn stays(next: Next) -> End {
    End { next, walked: None }
}

impl<'a> Infer<'a, '_> {
    // actions

    /// How Next reaches an action from the states of `cx`
    fn entry(&self, cx: Cx) -> Entry {
        // a variable only some paths assigned keeps the walk of an action, which the others take
        let (given, partly) = (self.parts(cx.next.state), self.parts(cx.next.partly));
        let slots: Vec<_> = given.into_iter().zip(partly).collect();
        Walk::Next(self.input.config.after_assigned).entry(&slots, |(given, partly)| {
            *given != Shapes::BOTTOM && *partly == Shapes::BOTTOM
        })
    }

    /// What the action `e` leaves, none where it takes no step
    pub(super) fn act(&mut self, e: &'a Expr, cx: Cx) -> Option<End> {
        (self.step(
            e,
            Cx {
                walked: false,
                ..cx
            },
        ))
        .map(|cx| End {
            next: cx.next,
            walked: cx.walked.then_some(cx.now),
        })
    }

    /// `then` after the conjunct `e` read from `env`
    fn before(&mut self, e: &'a Expr, env: EnvId, then: RestId) -> RestId {
        if !self.composes {
            return NO_REST;
        }
        let key = (e.id(), env, then);
        if let Some(id) = self.rest_ids.get(&key) {
            return *id;
        }
        if self.rests.len() >= MAX_RESTS {
            return then;
        }
        let id = RestId(u32::try_from(self.rests.len()).unwrap_or(u32::MAX));
        self.rests.push(Rest {
            conjunct: Scoped { expr: e, env },
            then,
        });
        self.rest_ids.insert(key, id);
        id
    }

    /// The conjuncts `xs`, each with those that follow it and then `rest`
    fn followers(
        &mut self,
        xs: impl DoubleEndedIterator<Item = Scoped<'a>>,
        mut rest: RestId,
    ) -> Vec<(Scoped<'a>, RestId)> {
        let mut all = Vec::new();
        for x in xs.rev() {
            all.push((x, rest));
            rest = self.before(x.expr, x.env, rest);
        }
        all.reverse();
        all
    }

    /// The state the first action of a composition and the conjuncts after the composition
    /// leave together
    fn followed(&mut self, end: End, cx: Cx) -> Option<ShapeId> {
        let mut at = after(cx, end);
        while let Some(rest) = self.rests.get(at.rest.0 as usize).copied() {
            let inner = Cx {
                env: rest.conjunct.env,
                rest: rest.then,
                ..at
            };
            at = Cx {
                rest: rest.then,
                ..self.step(rest.conjunct.expr, inner)?
            };
        }
        Some(at.next.state)
    }

    /// Where the conjuncts after the action `e` are read
    pub(super) fn step(&mut self, e: &'a Expr, cx: Cx) -> Option<Cx> {
        if self.halted.is_some() {
            return None;
        }
        let end = |end: End| after(cx, end);
        match &e.kind {
            // once every variable is assigned the composition is a Boolean, whose own walk
            // starts from no assignment
            ExprKind::Compose(..) if self.entry(cx).evaluates_value() => self.guard(e, cx),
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
                // TLC hands the conjuncts that follow to both operands, each from the state
                // its own walk starts in
                let first = Cx { next: seed, ..cx };
                let left = self.act(left, first)?;
                let now = self.followed(left, first)?;
                let right = self.act(right, Cx { now, ..cx })?;
                Some(after(
                    cx,
                    End {
                        next: right.next,
                        walked: right.walked.or(Some(now)),
                    },
                ))
            }
            ExprKind::And(xs) => {
                let mut at = cx;
                let xs = xs.iter().map(|expr| Scoped { expr, env: cx.env });
                for (x, rest) in self.followers(xs, cx.rest) {
                    at = self.step(x.expr, Cx { rest, ..at })?;
                }
                Some(Cx {
                    rest: cx.rest,
                    ..at
                })
            }
            ExprKind::Or(xs) => {
                let made = xs.iter().filter_map(|x| self.act(x, cx)).collect();
                self.either(made, cx)
            }
            ExprKind::Label(x) => self.step(x, cx),
            ExprKind::Let(g, body) => {
                let env = self.let_frame(g, cx.env, BinderSite::Let(e.id()));
                self.act(body, Cx { env, ..cx }).map(end)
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
                self.either(made, cx)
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
                self.either(made, cx)
            }
            ExprKind::Implies(a, b) => {
                let mut made = Vec::new();
                if let Some(cx) = self.assume(a, true, cx, 0) {
                    made.extend(self.act(b, cx));
                }
                if self.assume(a, false, cx, 0).is_some() {
                    made.push(stays(cx.next));
                }
                self.either(made, cx)
            }
            ExprKind::Quant(false, binds, body) => {
                let env = self.bind(binds, cx, |i| BinderSite::Quant(e.id(), i));
                self.act(body, Cx { env, ..cx }).map(end)
            }
            ExprKind::Quant(true, binds, body) => {
                let site = |i| BinderSite::Quant(e.id(), i);
                match self.contexts(binds, cx, EACH_MEMBER, site) {
                    Some(envs) => {
                        let mut at = cx;
                        let xs = envs.into_iter().map(|env| Scoped { expr: body, env });
                        for (x, rest) in self.followers(xs, cx.rest) {
                            let inner = Cx {
                                env: x.env,
                                rest,
                                ..at
                            };
                            at = after(at, self.act(x.expr, inner)?);
                        }
                        Some(at)
                    }
                    None => {
                        let env = self.bind(binds, cx, site);
                        self.act(body, Cx { env, ..cx }).map(end)
                    }
                }
            }
            ExprKind::Call(op, args) if !kept(self.input, *op) => {
                let (body, inner) = self.enter(Callee::Global(*op), args, cx)?;
                self.called(body, inner).map(end)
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
                        .map(end),
                    Some((Slot::Let(d), at)) => {
                        let ways = [Some(d), self.evaluated(d, at)];
                        let made = (ways.into_iter().flatten())
                            .filter_map(|d| {
                                let (body, inner) = self.enter(Callee::Let(d, at), args, cx)?;
                                self.called(body, inner)
                            })
                            .collect();
                        self.either(made, cx)
                    }
                    Some((Slot::Op(c), _)) => {
                        let (body, inner) = self.enter(c, args, cx)?;
                        self.called(body, inner).map(end)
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
                    Some((body, env)) => self.called(body, Cx { env, ..cx }).map(end),
                    None => self.guard(e, cx),
                }
            }
            ExprKind::Unchanged(x) => Some(end(stays(self.unchanged(x, cx, 0)))),
            ExprKind::SquareAct(a, v) => {
                let stay = self.unchanged(v, cx, 0);
                let made = self.act(a, cx).into_iter().chain([stays(stay)]).collect();
                self.either(made, cx)
            }
            ExprKind::AngleAct(a, _) => self.step(a, cx),
            _ => self.guard(e, cx),
        }
    }

    /// An action definition's body, read once for each place it is read from
    pub(super) fn called(&mut self, body: &'a Expr, cx: Cx) -> Option<End> {
        let cx = Cx {
            walked: false,
            ..cx
        };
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

    /// Where the conjuncts after a choice between the steps `made` from `cx` are read
    fn either(&mut self, made: Vec<End>, cx: Cx) -> Option<Cx> {
        (made.into_iter())
            .reduce(|a, b| End {
                next: self.join_paths(a.next, b.next),
                walked: match (a.walked, b.walked) {
                    (None, None) => None,
                    (a, b) => Some(self.join_states(a.unwrap_or(cx.now), b.unwrap_or(cx.now))),
                },
            })
            .map(|end| after(cx, end))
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
        let next = (assigned.into_iter().chain(tested)).reduce(|a, b| self.join_paths(a, b))?;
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
