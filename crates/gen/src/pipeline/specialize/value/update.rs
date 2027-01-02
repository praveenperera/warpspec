//! EXCEPT: each clause checked and applied to the value the one before it left

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, Literal, Name, PathEl};
use warpspec_value::canon::{CanonValue, Held, Node, OpError, ops};

use super::super::apply::{Constructor, TupleUse};
use super::super::env::{Bound, Env, Source};
use super::super::sets::SetVal;
use super::super::varying::varies;
use super::super::{R, Spec, St, members, sorts, static_int, static_str, unsupported};
use super::access::never_function;
use super::build::ranked;
use super::compare::{COMPARED_KEYS, comparable, disjoint_value_class, mixed};
use super::{Demand, Made};
use crate::pipeline::analysis::{ExceptUpdate, FuncKind, GraphKeys, KeptAs, SetClass};
use crate::pipeline::core_ir::{ArenaOp, CoreExpr, CoreVal, Sort};

/// What the first key of an EXCEPT is tested against
enum KeyTest<'a> {
    /// The bounds of a function TLC still holds unbuilt
    Unbuilt(Constructor<'a>),
    /// The keys of the graph of a function startup kept and an earlier operation built
    Built,
    /// The bounds or the keys, as an operation that read the whole function came first or not
    Either(Constructor<'a>),
    /// What the form of the function gives
    Value,
}

/// The part of a tuple or record an EXCEPT copies
enum Part<'a> {
    Field(&'a Name),
    At(usize),
}

enum UpdateBase {
    InDomain(CoreVal),
    /// Built or not
    Open(CoreVal),
    Listed(CoreVal),
}

impl<'a> Spec<'a> {
    /// The keys to compare the functions `a` and `b` at, where one of them is an update of a
    /// function and both have the same few keys, so the entries it left alone need no copy
    pub(super) fn updated_keys(&mut self, a: &CoreVal, b: &CoreVal) -> Option<Vec<CanonValue>> {
        let sort = sorts::of(a);
        if sort != sorts::of(b)
            || !matches!(sort, Sort::Function { .. })
            || sorts::has_dynamic(&sort)
            || [a, b].iter().all(|f| self.b.entry(f).is_none())
        {
            return None;
        }
        let keys = self.known_domain(a)?;
        if self.known_domain(b)? != keys {
            return None;
        }
        members(&keys).filter(|keys| keys.len() <= COMPARED_KEYS)
    }

    /// The entry of `f` at `key`, a key it has, read past the updates that made it
    pub(super) fn made_entry(&self, f: &CoreVal, key: &CanonValue) -> Made {
        let sort = sorts::of(f);
        let Sort::Function { range, .. } = &sort else {
            return Made::Entry(f.clone());
        };
        let mut f = f.clone();
        while let Some(entry) = self.b.entry(&f) {
            if entry.key == *key {
                return match sorts::of(&entry.value) == **range {
                    true => Made::Value(entry.value.clone()),
                    false => Made::Entry(f),
                };
            }
            if sorts::of(&entry.base) != sort {
                break;
            }
            f = entry.base.clone();
        }
        Made::Entry(f)
    }

    /// `[f EXCEPT ...]`: each update in order, on the function the ones before it left
    pub(in crate::pipeline::specialize) fn except(
        &mut self,
        f: &'a Expr,
        ups: &'a [(Vec<PathEl>, Expr)],
        env: &Env<'a>,
        st: &St,
        (d, e): (Demand, &'a Expr),
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let kind = self.func_kind(st, f, env);
        let receiver = if kind.is_built() || kind == FuncKind::LazyListed {
            KeyTest::Value
        } else if let Some(c) = self.updated_constructor(f, env, st) {
            if c.binds
                .iter()
                .any(|b| self.facts.effects.at(b.set.id()).any())
            {
                self.require_effects()?;
                return unsupported(
                    DeclineRule::EffectPlacement,
                    "repeating an effectful lazy domain for EXCEPT",
                );
            }
            match self.kept_as(&c, id) {
                KeptAs::Built => KeyTest::Built,
                KeptAs::Either if !c.fresh_at(f, env) => KeyTest::Either(c),
                KeptAs::Unbuilt | KeptAs::Either => KeyTest::Unbuilt(c),
            }
        } else {
            KeyTest::Value
        };
        let quiet_path = |s: &Self, path: &'a [PathEl]| {
            path.iter().all(|at| match at {
                PathEl::Idx(xs) => xs.iter().all(|x| s.quiet(x, st)),
                PathEl::Field(_) => true,
            })
        };
        // a conversion after the updates must not hide what their own operands raise
        let asked = match (ups.iter()).all(|(path, x)| self.quiet(x, st) && quiet_path(self, path))
        {
            true => d,
            false => Demand::Value,
        };
        let fv = self.or_declined(|s| s.value_by(f, env, st, asked))?;
        let mut fv = match fv {
            Some(fv) => fv,
            None => {
                // TLC tests the first key against the domain before it builds anything
                let held;
                let unbuilt = match &receiver {
                    KeyTest::Unbuilt(c) => Some(c),
                    KeyTest::Value if !kind.is_built() => {
                        held = self.constructor(f, env);
                        held.as_ref()
                    }
                    KeyTest::Value | KeyTest::Built | KeyTest::Either(_) => None,
                };
                if let [(path, _), ..] = ups
                    && quiet_path(self, path)
                    && let Some(PathEl::Idx(key)) = path.first()
                    && let Some(c) = unbuilt
                    && !(c.binds.iter()).any(|b| self.facts.effects.at(b.set.id()).any())
                {
                    let key = self.key(key, env, st, id)?.value;
                    self.in_bounds(c, &key, st, id)?;
                }
                self.value_by(f, env, st, asked)?
            }
        };
        let mut prior_keys = Vec::new();
        for update in ExceptUpdate::walk(f, ups) {
            // TLC evaluates every key of the path before it selects along it
            let mut keys = Vec::with_capacity(update.path.len());
            for el in update.path {
                keys.push(match el {
                    PathEl::Field(n) => CoreVal::Static(self.string(*n)?),
                    PathEl::Idx(ix) => self.key(ix, env, st, id)?.value,
                });
            }
            let Some(key) = keys.first() else {
                return unsupported(
                    DeclineRule::UnprovenOperation,
                    "an EXCEPT with an empty path",
                );
            };
            let inside = match &receiver {
                KeyTest::Unbuilt(c) => {
                    if ups.len() > 1 {
                        let sort = sorts::of(key);
                        if prior_keys
                            .iter()
                            .any(|other| !comparable(&sort, other, self.types))
                        {
                            return unsupported(
                                DeclineRule::IncomparableOperands,
                                "lazy EXCEPT clauses with incomparable keys",
                            );
                        }
                        prior_keys.push(sort);
                    }
                    Some(self.in_bounds(c, key, st, id)?)
                }
                // the two forms take the same keys wherever neither test fails
                KeyTest::Either(c) => {
                    let graph = match c.binds {
                        [b] => match self.form(st, &b.set, &c.env) {
                            SetClass::Interval => GraphKeys::Interval,
                            SetClass::Enumerated | SetClass::Lazy(_) => GraphKeys::Listed,
                            SetClass::Reduced | SetClass::Unknown => GraphKeys::Mixed,
                        },
                        _ => GraphKeys::Listed,
                    };
                    self.unsettled(|s| s.has_key(&fv, graph, key, id))?;
                    Some(self.unsettled(|s| s.in_bounds(c, key, st, id))?)
                }
                KeyTest::Built | KeyTest::Value => None,
            };
            fv = match (inside, &receiver) {
                (Some(inside), _) => self.cond(
                    inside,
                    |s| s.except_at(UpdateBase::InDomain(fv.clone()), update, &keys, env, st, id),
                    |_| Ok(fv.clone()),
                )?,
                (None, receiver) => {
                    let base = match receiver {
                        KeyTest::Built => UpdateBase::Listed(fv),
                        _ => UpdateBase::Open(fv),
                    };
                    let update_at = |s: &mut Self| s.except_at(base, update, &keys, env, st, id);
                    match self.holds_update(update, env, st) {
                        Some(held) => self.holding_all(held, update_at)?,
                        None => update_at(self)?,
                    }
                }
            };
        }
        Ok(fv)
    }

    /// The constructor of the function an EXCEPT copies, also where it is a part of a tuple or
    /// record the syntax tells
    fn updated_constructor(
        &mut self,
        f: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> Option<Constructor<'a>> {
        if let Some(c) = self.constructor(f, env) {
            return Some(c);
        }
        let (whole, part) = if let ExprKind::Label(x) = &f.kind {
            return self.updated_constructor(x, env, st);
        } else if let ExprKind::Field(whole, name) = &f.kind {
            (whole, Part::Field(name))
        } else if let ExprKind::App(whole, args) = &f.kind
            && let [x] = args.as_slice()
            && let ExprKind::Lit(Literal::Int(i)) = &x.kind
        {
            (whole, Part::At(usize::try_from(*i).ok()?.checked_sub(1)?))
        } else {
            return None;
        };
        let (whole, inner) = self.unwrap_set_tracked(st, whole, env)?;
        let value = match (&whole.kind, part) {
            (ExprKind::Record(fields), Part::Field(name)) => {
                fields.iter().find(|(n, _)| n == name).map(|(_, x)| x)
            }
            (ExprKind::Tuple(xs), Part::At(i)) => xs.get(i),
            _ => None,
        }?;
        self.constructor(value, &inner).map(Constructor::shared)
    }

    /// Whether TLC finds `key` within the bounds of the unbuilt function of `c`, which is what
    /// keeps a clause of an EXCEPT
    fn in_bounds(
        &mut self,
        c: &Constructor<'a>,
        key: &CoreVal,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let domains = self.bound_domains(c, self.target, st)?;
        if let [b] = c.binds {
            let domain = domains.into_iter().flatten().next();
            let domain = domain.expect("one bound has one domain");
            return self.in_bound(b, key.clone(), &domain, st, id);
        }
        self.check_tuple_width(key, c.binds.len(), TupleUse::Clause, id)?;
        let mut inside = self.bool(true);
        let mut last = None;
        for (i, (b, domain)) in c.binds.iter().zip(domains).enumerate() {
            last = domain.or(last);
            let domain = last.as_ref().expect("the first bound has a domain");
            inside = self.short(true, inside, |s| {
                let at = s.int(i + 1)?;
                let part = s.apply(key.clone(), at, id)?;
                s.in_bound(b, part, domain, st, id)
            })?;
        }
        Ok(inside)
    }

    /// Whether the bound `b` over `domain` takes `x`. TLC drops a clause at a tuple of more or
    /// fewer parts than a tuple of names has
    fn in_bound(
        &mut self,
        b: &Bind,
        x: CoreVal,
        domain: &SetVal<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let inside = self.member(x.clone(), domain, FuncKind::Unknown, st, id)?;
        if !b.tuple {
            return Ok(inside);
        }
        self.short(true, inside, |s| {
            s.check_tuple_width(&x, b.n as usize, TupleUse::Clause, id)?;
            Ok(s.bool(true))
        })
    }

    /// How TLC may hold the function `update` selects from and the keys along its path, none
    /// where each key is a name or a number
    fn holds_update(&self, update: ExceptUpdate<'a>, env: &Env<'a>, st: &St) -> Option<Vec<Held>> {
        let atom = |args: &[Expr]| matches!(args, [x] if matches!(x.kind, ExprKind::Lit(_)));
        let keys: Vec<&'a [Expr]> = (update.path.iter())
            .filter_map(|el| match el {
                PathEl::Idx(args) => (!atom(args)).then_some(args.as_slice()),
                PathEl::Field(_) => None,
            })
            .collect();
        if keys.is_empty() {
            return None;
        }
        let values = [update.base].into_iter();
        let values = values.chain(update.earlier.iter().map(|(_, x)| x));
        let function = values
            .map(|x| self.held(st, x, env))
            .fold(Held::NONE, Held::join);
        let keys = keys.into_iter().map(|args| self.held_key(st, args, env));
        Some([function].into_iter().chain(keys).collect())
    }

    /// One update of an EXCEPT at the path `keys`: where the path leaves the function's
    /// domain TLC evaluates no new value and keeps the function as it is
    fn except_at(
        &mut self,
        base: UpdateBase,
        clause: ExceptUpdate<'a>,
        keys: &[CoreVal],
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let x = clause.value;
        let Some((k, rest)) = keys.split_first() else {
            return unsupported(
                DeclineRule::UnprovenOperation,
                "an EXCEPT with an empty path",
            );
        };
        let (f, graph) = match base {
            UpdateBase::InDomain(f) => (f, None),
            UpdateBase::Listed(f) => (f, Some(GraphKeys::Listed)),
            // TLC selects the old value, and so fails, before it evaluates the new one
            UpdateBase::Open(f) if never_function(&sorts::of(&f)) => {
                let label = "An EXCEPT was applied to a value that is no function".to_owned();
                return self.fail(FaultCause::EvalError, label, id);
            }
            UpdateBase::Open(f) => {
                let depth = clause.path.len() - keys.len();
                let kind = self.func_kind_at(st, clause, env, depth);
                let Some(kind) = kind
                    .graph_keys()
                    .or_else(|| self.agreed_keys(kind, &f, k))
                    .or_else(|| {
                        (depth == 0
                            && self.exact_tuple_key(&f, k)
                            && self
                                .form_scope(st)
                                .updates_whole_key(self.input, clause, env))
                        .then_some(GraphKeys::Listed)
                    })
                else {
                    return unsupported(
                        DeclineRule::LazyValue,
                        "EXCEPT on a possibly unconverted lazy function",
                    );
                };
                (f, Some(kind))
            }
        };
        let f = if graph == Some(GraphKeys::Mixed)
            && matches!(sorts::of(&f), Sort::Function { .. })
            && sorts::of(k) != Sort::Int
            && self.empty_function(&f).is_none()
        {
            let dom = self.domain(f.clone(), id)?;
            let empty = self.is_empty_set(&dom, id)?;
            self.cond(
                empty,
                |_| {
                    mixed(
                        id,
                        "an EXCEPT whose key's kind depends on the empty function's form".into(),
                    )
                },
                |_| Ok(f.clone()),
            )?
        } else {
            f
        };
        // a tuple, record or interval function has no such key, so this one lists its domain
        let graph = match (graph, sorts::of(&f)) {
            (Some(GraphKeys::Mixed), Sort::Function { dom, .. })
                if only_listed(&dom) && self.empty_function(&f) != Some(true) =>
            {
                Some(GraphKeys::Listed)
            }
            _ => graph,
        };
        // RecordValue.select checks the key before looking for the field.
        // A function with the same string domain compares by value instead.
        let f = if graph == Some(GraphKeys::Record) && sorts::of(k) != Sort::Str {
            let label = "Attempted to access record by a non-string argument";
            if !matches!(k, CoreVal::Dynamic(_, Sort::Symbol | Sort::Dynamic)) {
                return self.fail(FaultCause::EvalError, label.into(), id);
            }
            let string = self.on_arena(ArenaOp::RecordKey, [k.clone()], id)?;
            self.check(string, FaultCause::EvalError, label.into(), id)?;
            // a computed string outside the packed universe is a valid missing field
            self.whole(f, id)
        } else {
            f
        };
        let key = match varies(k) && graph != Some(GraphKeys::Record) {
            true => self.key_as(&sorts::of(&f), k.clone(), id),
            false => None,
        };
        let k = key.as_ref().unwrap_or(k);
        let update = |s: &mut Self, at| {
            let new = if rest.is_empty() {
                let xenv = s.push_env_from(
                    env,
                    vec![Bound::value(at)],
                    Source::PartOf(clause, env.clone()),
                );
                s.value(x, &xenv, st)?
            } else {
                s.except_at(UpdateBase::Open(at), clause, rest, env, st, id)?
            };
            s.except_one(f.clone(), k.clone(), new, id)
        };
        let Some(f_kind) = graph else {
            let at = self.apply(f.clone(), k.clone(), id)?;
            return update(self, at);
        };
        if matches!(f_kind, GraphKeys::Interval)
            && !matches!(sorts::of(k), Sort::Int | Sort::Dynamic | Sort::Bottom)
        {
            return self.fail(
                FaultCause::EvalError,
                "EXCEPT on a function with integer domain requires an integer key".into(),
                id,
            );
        }
        if never_a_key(&sorts::of(k), &sorts::of(&f)) {
            let dom = self.domain(f.clone(), id)?;
            let empty = self.is_empty_set(&dom, id)?;
            let refused = |s: &mut Self| {
                let label = "Attempted to update a function at a key of another kind";
                s.fail(FaultCause::EvalError, label.into(), id)
            };
            return self.cond(
                empty,
                |s| match f_kind {
                    // no form of an empty function fails on an integer
                    _ if sorts::of(k) == Sort::Int => Ok(f.clone()),
                    GraphKeys::Listed => Ok(f.clone()),
                    GraphKeys::Tuple | GraphKeys::Interval => refused(s),
                    GraphKeys::Mixed | GraphKeys::Record => mixed(
                        id,
                        "an EXCEPT whose key's kind depends on the empty function's form".into(),
                    ),
                },
                refused,
            );
        }
        // no form of an empty function has an integer key, and none fails on one: a record has
        // at least one field
        if f_kind == GraphKeys::Mixed
            && sorts::of(k) == Sort::Int
            && self.empty_function(&f) == Some(true)
        {
            return Ok(f);
        }
        if f_kind == GraphKeys::Mixed {
            let compatible = match sorts::of(&f) {
                Sort::Seq(_) | Sort::Tuple(_) => sorts::of(k) == Sort::Int,
                Sort::Record(_) | Sort::Variants(_) => sorts::of(k) == Sort::Str,
                Sort::Function { dom, .. } => {
                    self.keyed_alike(k, &dom) && self.empty_function(&f) != Some(true)
                }
                Sort::Dynamic => disjoint_value_class(&sorts::of(k)).is_some() && self.has_arena(),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Symbol
                | Sort::Set(_) => false,
            };
            if !compatible {
                return mixed(
                    id,
                    "an EXCEPT whose key's kind depends on the function's form".into(),
                );
            }
        }
        if let (CoreVal::Static(g), CoreVal::Static(key)) = (&f, k) {
            match f_kind {
                GraphKeys::Tuple if !matches!(key.node(), Node::Int(_)) => {
                    return mixed(id, "an EXCEPT at a non-integer key of a tuple".into());
                }
                GraphKeys::Listed => {
                    if matches!(g.node(), Node::Seq(xs) if xs.is_empty()) {
                        return Ok(f);
                    }
                    if matches!(key.node(), Node::Model(m) if m.model_type().is_none())
                        && matches!(g.node(), Node::Seq(_) | Node::Rec(_))
                    {
                        return Ok(f);
                    }
                }
                GraphKeys::Mixed | GraphKeys::Tuple | GraphKeys::Interval | GraphKeys::Record => {}
            }
            let old = ops::except_value::<_, OpError>(&self.told(), g, key);
            return match self.op(old, id)? {
                Some(at) => update(self, CoreVal::Static(at)),
                None => Ok(f),
            };
        }
        // a literal cannot read @ or run effects. Sequence updates already test the index,
        // so building and walking the domain twice would only duplicate that check
        if rest.is_empty()
            && matches!(x.kind, ExprKind::Lit(_))
            && matches!(sorts::of(&f), Sort::Seq(_))
            && sorts::of(k) == Sort::Int
        {
            let new = self.value(x, env, st)?;
            return self.except_one(f, k.clone(), new, id);
        }
        let has = self.has_key(&f, f_kind, k, id)?;
        self.cond(
            has,
            |s| {
                let at = s.apply(f.clone(), k.clone(), id)?;
                update(s, at)
            },
            |_| Ok(f.clone()),
        )
    }

    /// `[f EXCEPT ![k] = v]` for a key in the domain, every part evaluated
    fn except_one(&mut self, f: CoreVal, k: CoreVal, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let (CoreVal::Static(g), CoreVal::Static(key), CoreVal::Static(nv)) = (&f, &k, &v) {
            let r = ops::except::<_, OpError>(&self.told(), g, key, nv);
            return self.op(r, id).map(CoreVal::Static);
        }
        let fs = sorts::of(&f);
        let sort = except_sort(&fs, &k, &sorts::of(&v));
        let known = matches!(k, CoreVal::Static(_));
        let (f, v, sort) = match (sort, &fs) {
            // the entry replaced may take another form while the others keep theirs
            (Some(sort), Sort::Record(fields))
                if known && sorts::has_dynamic(&sorts::join(&fs, &sort)) =>
            {
                let CoreVal::Static(key) = &k else {
                    return unsupported(
                        DeclineRule::RuntimeOperand,
                        "an EXCEPT of an unknown field",
                    );
                };
                let mut parts = Vec::with_capacity(fields.len());
                for name in fields.keys() {
                    let at = self.op(ranked(self.tree, name), id)?;
                    let part = match at == *key {
                        true => v.clone(),
                        false => self.apply(f.clone(), CoreVal::Static(at), id)?,
                    };
                    parts.push((name.clone(), part));
                }
                return Ok(self.bind(CoreExpr::MakeRecord(parts), sort));
            }
            (Some(sort), Sort::Tuple(xs))
                if known && sorts::has_dynamic(&sorts::join(&fs, &sort)) =>
            {
                let mut parts = Vec::with_capacity(xs.len());
                for i in 1..=xs.len() {
                    let at = self.int(i)?;
                    parts.push(match at == k {
                        true => v.clone(),
                        false => self.apply(f.clone(), at, id)?,
                    });
                }
                return Ok(self.bind(CoreExpr::MakeSeq(parts), sort));
            }
            (Some(sort @ (Sort::Seq(_) | Sort::Function { .. })), _)
                if if let Sort::Function { dom, .. } = &fs {
                    self.keyed_alike(&k, dom)
                } else {
                    true
                } =>
            {
                if sorts::has_dynamic(&sort) && !self.has_arena() {
                    return unsupported(
                        DeclineRule::VaryingShape,
                        "an EXCEPT whose new value changes the function's shape",
                    );
                }
                let entry = sorts::apply(&sort);
                (
                    self.convert(f, &sort, id),
                    self.convert(v, &entry, id),
                    sort,
                )
            }
            (Some(sort), _)
                if !sorts::has_dynamic(&sort)
                    && !matches!(&fs, Sort::Function { dom, .. } if !self.keyed_alike(&k, dom)) =>
            {
                (f, v, sort)
            }
            (Some(_), _) | (None, Sort::Dynamic | Sort::Variants(_)) if self.has_arena() => {
                return self.on_arena(ArenaOp::Except, [f, k, v], id);
            }
            (Some(_) | None, _) => {
                return unsupported(
                    DeclineRule::VaryingShape,
                    "an EXCEPT whose new value changes the function's shape",
                );
            }
        };
        Ok(self.bind(
            CoreExpr::Except {
                base: f,
                key: k,
                value: v,
            },
            sort,
        ))
    }
}

/// The sort `[f EXCEPT ![k] = v]` has for `f` of sort `f` and `v` of sort `v`, none where
/// `f` is no function
fn except_sort(f: &Sort, k: &CoreVal, v: &Sort) -> Option<Sort> {
    match f {
        Sort::Seq(e) => Some(Sort::Seq(Box::new(sorts::join(e, v)))),
        Sort::Tuple(xs) => {
            let at = static_int(k)
                .and_then(|i| usize::try_from(i).ok())
                .and_then(|i| i.checked_sub(1));
            Some(Sort::Tuple(
                xs.iter()
                    .enumerate()
                    .map(|(i, x)| match at {
                        Some(j) if j == i => replaced(x, v),
                        Some(_) => x.clone(),
                        None => sorts::join(x, v),
                    })
                    .collect(),
            ))
        }
        Sort::Record(fs) => {
            let name = match k {
                CoreVal::Static(c) => static_str(c),
                CoreVal::Dynamic(..) => None,
            };
            Some(Sort::Record(
                fs.iter()
                    .map(|(n, x)| {
                        let s = match &name {
                            Some(m) if m == n => replaced(x, v),
                            Some(_) => x.clone(),
                            None => sorts::join(x, v),
                        };
                        (n.clone(), s)
                    })
                    .collect(),
            ))
        }
        Sort::Function { dom, range } => Some(Sort::Function {
            dom: dom.clone(),
            range: Box::new(sorts::join(range, v)),
        }),
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Set(_)
        | Sort::Variants(_)
        | Sort::Dynamic => None,
    }
}

/// The sort of a part of sort `old` once `new` replaces it: one that covers both where there is
/// one, so an empty set or sequence put in leaves the function's register form as it was
pub(super) fn replaced(old: &Sort, new: &Sort) -> Sort {
    match sorts::join(old, new) {
        joined if sorts::has_dynamic(&joined) => new.clone(),
        joined => joined,
    }
}

/// Whether TLC fails on `key` in every form it may hold a function of sort `f` with a key in: a
/// tuple, a record and a function on an interval each refuse a key of another kind, and a listed
/// function fails to compare it with the first key
fn never_a_key(key: &Sort, f: &Sort) -> bool {
    let keys = match f {
        Sort::Seq(_) | Sort::Tuple(_) => &Sort::Int,
        Sort::Record(_) | Sort::Variants(_) => &Sort::Str,
        Sort::Function { dom, .. } => dom,
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Set(_)
        | Sort::Dynamic => return false,
    };
    matches!((disjoint_value_class(key), disjoint_value_class(keys)), (Some(a), Some(b)) if a != b)
}

/// Whether only a function TLC lists has keys of sort `dom`: those of a tuple and of a function on
/// an interval are integers, and those of a record are strings
fn only_listed(dom: &Sort) -> bool {
    match dom {
        Sort::Bool
        | Sort::Model
        | Sort::Set(_)
        | Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. } => true,
        Sort::Bottom | Sort::Int | Sort::Str | Sort::Symbol | Sort::Dynamic => false,
    }
}
