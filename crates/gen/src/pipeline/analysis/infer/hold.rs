//! What a condition that holds proves of the places it reads

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, Literal, LocalSlot};
use warpspec_value::canon::{CanonValue, Node};

use super::super::callgraph::kept;
use super::super::shape::{Shape, ShapeId, Shapes, Span};
use super::frames::{BinderSite, Callee, Scoped, Slot};
use super::{Cx, EnvId, Infer, Next, strip_label};

/// Domain a universally quantified bound ranges over while `assume` walks its body
#[derive(Clone)]
enum UnivDomain<'a> {
    Set(Vec<CanonValue>),
    IntRange(i64, i64),
    DomainOf(Scoped<'a>),
}

#[derive(Clone)]
pub(super) struct UnivBind<'a> {
    env: EnvId,
    idx: u32,
    domain: Option<UnivDomain<'a>>,
    may_be_empty: bool,
}

impl<'a> Infer<'a, '_> {
    // what a test says of the names in it

    /// `cx` where `e` is `holds`, none where it cannot be
    pub(super) fn assume(&mut self, e: &'a Expr, holds: bool, cx: Cx, depth: u32) -> Option<Cx> {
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
                    Some((Slot::Let(d), at)) if d.names_one_expression() => {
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
    pub(super) fn narrow(&mut self, e: &'a Expr, to: ShapeId, cx: Cx, depth: u32) -> Option<Cx> {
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
    pub(super) fn hold(&mut self, e: &'a Expr, new: ShapeId, cx: Cx, depth: u32) -> Option<Cx> {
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
                    next: Next {
                        state: self.set_var(cx.next.state, *v, new),
                        ..cx.next
                    },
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
                        kept.push(super::super::shape::Row(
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
                Some((Slot::Let(d), at)) if d.names_one_expression() => {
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
    pub(super) fn same_place(&self, a: Scoped<'a>, b: Scoped<'a>, fuel: u32) -> bool {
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
            Shape::Fun { keys, range, own } => {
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
                let own = self.s.paired((range, own), (new, None), Shapes::meet);
                if own
                    .as_ref()
                    .is_some_and(|own| own.contains(&Shapes::BOTTOM))
                {
                    return None;
                }
                let held = self.s.ranged(keys, next_range, own);
                let next_f = self.s.add(held);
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
                        kept.push(super::super::shape::Row(fields.into()));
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
}
