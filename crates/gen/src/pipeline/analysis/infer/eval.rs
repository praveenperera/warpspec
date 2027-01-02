//! The shape an expression gives

use std::rc::Rc;

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, Literal, PathEl};
use warpspec_value::canon::{CanonValue, Node};

use super::super::callgraph::kept;
use super::super::forms::is_closed_const_expr;
use super::super::shape::{MAX_SET_BITS, Shape, ShapeId, Shapes, Span};
use super::super::{BagCall, BagQuery, BagScan, FoldMethod, SearchCall, SearchGives};
use super::frames::{BinderSite, Callee, Scoped, Slot};
use super::rounds::{EXACT_ROUNDS, STEP_ROUNDS};
use super::{Cx, EnvId, Infer, NO_REST, ROOT, strip_label};

/// Members of a known set a body is run for one at a time, in every round
pub(super) const EACH_MEMBER: usize = 256;

/// Runs of neighbouring keys a constructor over more members is read for
const KEY_RUNS: usize = 64;

impl<'a> Infer<'a, '_> {
    pub(super) fn eval(&mut self, e: &'a Expr, cx: Cx) -> ShapeId {
        if self.halted.is_some() {
            return Shapes::BOTTOM;
        }
        if let Err(halt) = self.control.tick() {
            self.halted = Some(halt);
            return Shapes::BOTTOM;
        }
        // a value reads no conjunct after it
        let cx = Cx {
            rest: NO_REST,
            walked: false,
            ..cx
        };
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
                    Some((Slot::Let(d), at)) => {
                        let read = self.call(Callee::Let(d, at), args, cx);
                        match self.evaluated(d, at) {
                            None => read,
                            Some(original) => {
                                let other = self.call(Callee::Let(original, at), args, cx);
                                self.s.join(read, other)
                            }
                        }
                    }
                    Some((Slot::Op(c), _)) => self.call(c, args, cx),
                    None => Shapes::DYNAMIC,
                }
            }
            ExprKind::Var(v) => self.read(*v, cx),
            ExprKind::Primed(v) => self.var(cx.next.state, *v),
            ExprKind::Prime(x) => self.eval(
                x,
                Cx {
                    now: cx.next.state,
                    ..cx
                },
            ),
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
            ExprKind::SetFilter(b, p) => self.filter(b, p, cx, e),
            ExprKind::SetMap(body, binds) => {
                if let Some(known) = self.closed.get(&e.id()) {
                    return *known;
                }
                let (most, closed) = self.members_read(e, binds, cx);
                let envs = self.contexts(binds, cx, most, |i| BinderSite::SetMap(e.id(), i));
                match envs {
                    Some(envs) => {
                        let xs = envs
                            .into_iter()
                            .map(|env| self.eval(body, Cx { env, ..cx }))
                            .collect();
                        let set = self.enumeration(xs);
                        self.keep_closed(closed, set)
                    }
                    None => {
                        let site = |i| BinderSite::SetMap(e.id(), i);
                        let (env, contexts) = self.bind_counted(binds, cx, site);
                        let elem = self.eval(body, Cx { env, ..cx });
                        self.s.set(elem, contexts)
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
                if let Some(product) = self.known_product(&sets, |row| self.s.tree.seq(row)) {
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

    /// The product of known sets with each row made a `member`, where it has no more of them than
    /// a set or a function's domain may list
    fn known_product<E>(
        &self,
        sets: &[ShapeId],
        member: impl Fn(Vec<CanonValue>) -> Result<CanonValue, E>,
    ) -> Option<CanonValue> {
        let factors = sets
            .iter()
            .map(|&set| match self.s.known(set)?.node() {
                Node::Set(xs) => Some(xs),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        let rows = warpspec_value::canon::ops::product_rows(
            factors,
            MAX_SET_BITS,
            "constant product in layout inference",
        )
        .ok()?;
        let members = rows.map(member).collect::<Result<_, _>>().ok()?;
        self.s.tree.set(members).ok()
    }

    pub(super) fn string(&mut self, text: &str) -> ShapeId {
        let tree = self.s.tree;
        match tree.names().get(text).map(|n| tree.str(n)) {
            Some(Ok(v)) => self.s.value(v),
            Some(Err(_)) | None => Shapes::DYNAMIC,
        }
    }

    pub(super) fn maybe(&mut self, b: Option<bool>) -> ShapeId {
        match b {
            Some(b) => self.s.bool(b),
            None => self.s.booleans(),
        }
    }

    pub(super) fn record(&mut self, fields: Vec<(warpspec_sema::hir::Name, ShapeId)>) -> ShapeId {
        let names = &self.input.program.names;
        let known = fields.iter().map(|(n, s)| {
            let name = self.s.tree.names().get(names.text(*n))?;
            Some((name, self.s.known(*s)?.clone()))
        });
        if let Some(known) = known.collect::<Option<Vec<_>>>()
            && let Ok(v) = self.s.tree.record(known)
        {
            return self.s.value(v);
        }
        let row = fields
            .into_iter()
            .map(|(n, s)| (Rc::from(names.text(n)), s))
            .collect();
        self.s.record(row)
    }

    pub(super) fn tuple(&mut self, xs: Vec<ShapeId>) -> ShapeId {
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

    pub(super) fn known_all(&self, xs: &[ShapeId]) -> Option<Vec<CanonValue>> {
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
    pub(super) fn members(&mut self, set: ShapeId) -> Option<Vec<CanonValue>> {
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node) {
            return Some(xs.to_vec());
        }
        let elem = self.s.elem(set);
        let listed = self.s.list(elem, MAX_SET_BITS)?;
        self.s.sorted(listed)
    }

    pub(super) fn call(&mut self, c: Callee<'a>, args: &'a [Expr], cx: Cx) -> ShapeId {
        match self.enter(c, args, cx) {
            Some((body, cx)) => self.body(body, cx),
            None => Shapes::DYNAMIC,
        }
    }

    pub(super) fn junction(&mut self, and: bool, xs: &'a [Expr], cx: Cx) -> ShapeId {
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

    /// The frames of each context of `binds`, where every domain is known and they are no more
    /// than `most`
    pub(super) fn contexts(
        &mut self,
        binds: &'a [Bind],
        cx: Cx,
        most: usize,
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
            if envs.len().saturating_mul(xs.len()) > most {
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

    pub(super) fn bind(
        &mut self,
        binds: &'a [Bind],
        cx: Cx,
        site: impl Fn(u32) -> BinderSite,
    ) -> EnvId {
        self.bind_counted(binds, cx, site).0
    }

    /// [`Self::bind`] and the most contexts the bounds have, where the sets' shapes bound them
    fn bind_counted(
        &mut self,
        binds: &'a [Bind],
        cx: Cx,
        site: impl Fn(u32) -> BinderSite,
    ) -> (EnvId, Option<u32>) {
        let mut env = cx.env;
        let mut contexts = Some(1u32);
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
            contexts = contexts.and_then(|n| n.checked_mul(self.s.most(set)?));
        }
        (env, contexts)
    }

    pub(super) fn bind_one(&mut self, b: &Bind, x: ShapeId, env: EnvId, site: BinderSite) -> EnvId {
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

    pub(super) fn quant(
        &mut self,
        forall: bool,
        binds: &'a [Bind],
        body: &'a Expr,
        cx: Cx,
        expr_id: ExprId,
    ) -> ShapeId {
        let Some(envs) = self.contexts(binds, cx, EACH_MEMBER, |i| BinderSite::Quant(expr_id, i))
        else {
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
    pub(super) fn admitted(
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

    pub(super) fn choose(
        &mut self,
        b: &'a Bind,
        body: &'a Expr,
        cx: Cx,
        expr_id: ExprId,
    ) -> ShapeId {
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

    /// How many members of `binds`' sets the set `e` is read from one at a time, and its key where
    /// it is closed over constants: that one is the same in every round, so it is read once
    fn members_read(&mut self, e: &Expr, binds: &'a [Bind], cx: Cx) -> (usize, Option<ExprId>) {
        let contexts = binds.iter().try_fold(1usize, |n, b| {
            let set = self.eval(&b.set, cx);
            match self.s.known(set)?.node() {
                Node::Set(xs) => n.checked_mul(xs.len()),
                _ => None,
            }
        });
        match contexts {
            Some(n)
                if n > EACH_MEMBER
                    && n <= MAX_SET_BITS
                    && is_closed_const_expr(self.input, e, 0) =>
            {
                (MAX_SET_BITS, Some(e.id()))
            }
            _ => (EACH_MEMBER, None),
        }
    }

    /// Keeps the value `set` of the closed set `id` for the rounds to come
    fn keep_closed(&mut self, id: Option<ExprId>, set: ShapeId) -> ShapeId {
        if let Some(id) = id
            && self.halted.is_none()
            && self.s.known(set).is_some()
        {
            self.closed.insert(id, set);
        }
        set
    }

    pub(super) fn filter(&mut self, b: &'a Bind, p: &'a Expr, cx: Cx, e: &Expr) -> ShapeId {
        if let Some(known) = self.closed.get(&e.id()) {
            return *known;
        }
        let (most, closed) = self.members_read(e, std::slice::from_ref(b), cx);
        let site = BinderSite::SetFilter(e.id());
        let set = self.eval(&b.set, cx);
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node)
            && xs.len() <= most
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
                let set = self.enumeration(held);
                return self.keep_closed(closed, set);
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

    pub(super) fn function(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        cx: Cx,
        expr_id: ExprId,
    ) -> ShapeId {
        let site = |i| BinderSite::FuncCons(expr_id, i);
        if let Some(envs) = self.contexts(binds, cx, EACH_MEMBER, site) {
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
        let fixed = binds.iter().all(|b| self.domain(&b.set, cx).is_some());
        let keys = self.keys(binds, cx);
        if fixed && let Some(keys) = keys {
            let vals = self.run_values(binds, body, cx, site, keys.len());
            return self.s.function(keys, vals);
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
        match keys {
            Some(keys) => self.s.map(keys, val),
            None => Shapes::DYNAMIC,
        }
    }

    /// What `body` may be at each of the `count` keys of a constructor over `binds`, read once for
    /// each run of neighbouring members of the first domain
    fn run_values(
        &mut self,
        binds: &'a [Bind],
        body: &'a Expr,
        cx: Cx,
        site: impl Fn(u32) -> BinderSite,
        count: usize,
    ) -> Vec<ShapeId> {
        let Some((first, rest)) = binds.split_first() else {
            return Vec::new();
        };
        let slowest = self.domain(&first.set, cx).unwrap_or_default();
        if slowest.is_empty() {
            return Vec::new();
        }
        let inner = count / slowest.len();
        let mut vals = Vec::with_capacity(count);
        for run in slowest.chunks(slowest.len().div_ceil(KEY_RUNS)) {
            let x = self.s.join_values(run);
            let env = self.bind_one(first, x, cx.env, site(0));
            let env = self.bind(rest, Cx { env, ..cx }, |i| site(i.saturating_add(1)));
            let val = self.eval(body, Cx { env, ..cx });
            vals.extend(std::iter::repeat_n(val, run.len() * inner));
        }
        vals
    }

    /// The members of the domain `e` where every state gives it the same ones. A record set is one
    /// of those, though its shape says only what each field holds
    fn domain(&mut self, e: &'a Expr, cx: Cx) -> Option<Vec<CanonValue>> {
        let set = self.eval(e, cx);
        if let Some(Node::Set(xs)) = self.s.known(set).map(CanonValue::node) {
            return Some(xs.to_vec());
        }
        match &strip_label(e).kind {
            ExprKind::RecordSet(fs) => {
                let sets: Vec<_> = fs.iter().map(|(_, x)| self.eval(x, cx)).collect();
                let tree = self.s.tree;
                let names = (fs.iter())
                    .map(|(n, _)| tree.names().get(self.input.program.names.text(*n)))
                    .collect::<Option<Vec<_>>>()?;
                let set = self.known_product(&sets, |row| {
                    tree.record(names.iter().cloned().zip(row).collect())
                })?;
                match set.node() {
                    Node::Set(xs) => Some(xs.to_vec()),
                    _ => None,
                }
            }
            ExprKind::Call(op, args)
                if args.is_empty() && !self.input.program.ops[*op].recursive =>
            {
                let (body, cx) = self.enter(Callee::Global(*op), args, cx)?;
                self.domain(body, cx)
            }
            _ => None,
        }
    }

    /// The keys of a constructor over `binds`, the first bound varying slowest as
    /// [`Self::contexts`] lists them
    pub(super) fn keys(&mut self, binds: &'a [Bind], cx: Cx) -> Option<Vec<CanonValue>> {
        let mut rows: Vec<Vec<CanonValue>> = vec![Vec::new()];
        for b in binds {
            let xs = match self.domain(&b.set, cx) {
                Some(keys) => keys,
                None => {
                    let set = self.eval(&b.set, cx);
                    self.members(set)?
                }
            };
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

    pub(super) fn key(&mut self, args: &'a [Expr], cx: Cx) -> ShapeId {
        let mut keys: Vec<ShapeId> = args.iter().map(|a| self.eval(a, cx)).collect();
        match keys.len() {
            1 => keys.remove(0),
            _ => self.tuple(keys),
        }
    }

    /// `f[args]`, a constructor's body read for the key alone, as TLC reads it
    fn app(&mut self, f: &'a Expr, args: &'a [Expr], cx: Cx) -> ShapeId {
        let key = self.key(args, cx);
        if let Some((cons_id, bind, body)) = self.constructor(f, cx.env, 32) {
            let read = match bind {
                [_] => self.deep_key(body.expr.id(), key),
                _ => key,
            };
            if let Some(env) = self.bind_key(bind, read, body.env, args.len(), cons_id) {
                return self.body(body.expr, Cx { env, ..cx });
            }
        }
        let f = self.eval(f, cx);
        self.s.apply(f, key)
    }

    pub(super) fn bind_key(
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
    pub(super) fn constructor(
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
                (Slot::Let(d), at) if d.params.is_empty() && d.evaluated_as.is_none() => {
                    self.constructor(&d.body, at, depth)
                }
                (Slot::Lazy(scoped), _) => self.constructor(scoped.expr, scoped.env, depth),
                (Slot::Let(_) | Slot::Shape(_) | Slot::Op(_), _) => None,
            },
            ExprKind::Call(op, args) if args.is_empty() && !kept(self.input, *op) => {
                self.constructor(&self.input.program.ops[*op].body, ROOT, depth)
            }
            _ => None,
        }
    }

    pub(super) fn except(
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

    pub(super) fn builtin(&mut self, b: BuiltinId, args: &'a [Expr], cx: Cx) -> ShapeId {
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
        if let Some(call) = SearchCall::of(b, args) {
            return match call.gives {
                SearchGives::Found => self.s.booleans(),
                SearchGives::Position => self.s.int(Span::new(0, i32::MAX.into())),
                SearchGives::Rest => {
                    let s = self.eval(call.sequence, cx);
                    let (elem, len) = self.s.run(s);
                    self.s.add(Shape::Seq { elem, len })
                }
            };
        }
        if let (B::SelectSeq, [s, _]) = (b, args) {
            let s = self.eval(s, cx);
            let (elem, len) = self.s.run(s);
            return self.s.add(Shape::Seq { elem, len });
        }
        let xs: Vec<ShapeId> = args.iter().map(|a| self.eval(a, cx)).collect();
        self.s.builtin(b, &xs)
    }

    pub(super) fn fold(&mut self, method: FoldMethod, args: &'a [Expr], cx: Cx) -> ShapeId {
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
}
