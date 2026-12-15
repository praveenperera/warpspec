//! Folds over a runtime set: recursion that takes one element off its set argument per call
//!
//! `ReduceSet` and the folds written like it recurse on a set, taking off the element TLC's
//! CHOOSE picks first and combining it with the fold of the rest:
//!
//! ```tla
//! f[s \in SUBSET S] == IF s = {} THEN base ELSE LET x == CHOOSE x \in s : TRUE IN step(x, f[s \ {x}])
//! ```
//!
//! Called on a set known only at run time, staging would follow every subset the argument
//! may shrink through, which is exponential in the members it may hold. The calls TLC makes
//! on a set `{x1, ..., xn}`, listed in CHOOSE's order, are `f[{x1..xn}]`, `f[{x2..xn}]`, down
//! to `f[{}]`, so its value is `step(x1, step(x2, ... step(xn, base)))`. That is staged once
//! per member the set may hold, last first, each step taken where the set holds its member.
//! The steps run innermost first, as TLC's values come back, so an error or 32-bit overflow
//! is met on the same partial result TLC meets it on. That order is TLC's only where every
//! step evaluates its recursive call, whatever its member, and nothing the fold evaluates
//! prints, asserts or reads or writes TLC's registers; any other fold recurses as before.
//! Only a scalar accumulator, such as an integer sum, is folded this way; the runtime
//! recursion loops (`rec`) are tried first and take the sequences and sets that `\o`,
//! `\cup` and `Append` build

use super::*;
use crate::univ::Staged;

/// The most members a folded set may hold: each stages the step once
const MAX_FOLD_MEMBERS: usize = 1 << 12;

/// The name the fold binds the recursive call's value to in the step
const FOLD_ACC: &str = "fold!acc";

/// A recursive operator's body as a fold over its set parameter
struct Fold<'a> {
    /// The set parameter's name in the body
    set: &'a str,
    /// For a recursive function, the test that its argument is in its domain
    domain: Option<&'a Ast>,
    /// The value at the empty set
    base: &'a Ast,
    /// The name the CHOOSE's element is bound to in `step`
    elem: &'a str,
    /// The bound `CHOOSE elem \in s : TRUE` ranges over
    bound: &'a Bound,
    /// The step, each recursive call `f[s \ {elem}]` replaced by [`FOLD_ACC`]
    step: &'static Ast,
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// `n(arg)` for a recursive operator `op` whose body folds over its one set parameter,
    /// with `arg` a set known only at run time; None for any other call, which recursion
    /// stages as before
    pub(super) fn fold_set(&self, cx: &mut Cx, op: &Bind<'a>, n: &str, args: &[V]) -> R<Option<V>> {
        let ([arg], Bind::Op([p], _, body, scope)) = (args, op) else {
            return Ok(None);
        };
        if is_const(arg) || !surely_set(arg) {
            return Ok(None);
        }
        let (s, domain, body) = peel_function(p, body);
        let Some(mut fold) = self.fold_shape(n, s, body) else {
            return Ok(None);
        };
        fold.domain = domain;
        // TLC evaluates the outermost step first, so a step that may skip its recursive call
        // or that has effects only folds innermost first where neither can show; the
        // element is bound so that its name hides any definition it shares
        let step_env = self
            .round
            .frames
            .bind(scope, fold.elem, Bind::Val(V::C(Value::Bool(true))));
        let mut seen = HashSet::new();
        if !self.pure(fold.base, scope, &mut seen)
            || !self.pure(fold.step, &step_env, &mut seen)
            || domain.is_some_and(|d| !self.pure(d, scope, &mut seen))
            || !self.forces(fold.step, &Strict::top(step_env), 0)
        {
            return Ok(None);
        }
        // a fold that turns out not to apply leaves no statement or check behind, as the
        // recursion that stages the call instead may never reach what the fold staged
        let saved = cx.clone();
        let r = self.fold_staged(cx, &fold, p, scope, arg);
        if matches!(r, Ok(None)) {
            *cx = saved;
        }
        r
    }

    /// The staged fold of `arg` by `fold`, or None if its members or base do not fold, with
    /// what was staged so far left in `cx`
    fn fold_staged(
        &self,
        cx: &mut Cx,
        fold: &Fold<'a>,
        p: &str,
        scope: &Env<'a>,
        arg: &V,
    ) -> R<Option<V>> {
        // a function's argument outside its domain is TLC's error; the domain is a SUBSET,
        // so the smaller sets the recursion passes on stay in it
        if let Some(domain) = fold.domain {
            let env = self.round.frames.bind(scope, p, Bind::Val(arg.clone()));
            match self.ev(cx, &env, domain)? {
                V::C(Value::Bool(true)) => {}
                V::C(_) => return Ok(None),
                inside => self.check(cx, bv(&inside)?, Kind::Error(crate::stage::Raise::Core)),
            }
        }
        // the members in CHOOSE's order, each with whether the set holds it
        let env = self
            .round
            .frames
            .bind(scope, fold.set, Bind::Val(arg.clone()));
        let members = self.search_bindings(cx, &env, std::slice::from_ref(fold.bound))?;
        if members.len() > MAX_FOLD_MEMBERS {
            return Ok(None);
        }
        // TLC sorts the set to compare it with {} at each call, which stops on a set holding
        // values it cannot order, such as an integer and a Boolean, or records whose fields
        // are; the recursion meets that error
        let mut all = BTreeSet::new();
        for (e2, _, _) in &members {
            let Some(Bind::Val(x)) = lookup(e2, &fold.bound.names[0]) else {
                unreachable!()
            };
            let Some(ps) = possible(self, x) else {
                return Ok(None);
            };
            all.extend(ps);
        }
        if sort_stops(&all.into_iter().collect::<Vec<_>>(), &self.order) {
            return Ok(None);
        }
        // the base is reached on every set, at the end of the chain of calls
        let base_env =
            self.round
                .frames
                .bind(scope, fold.set, Bind::Val(V::C(Value::set_entries(vec![]))));
        let mut acc = self.ev(cx, &base_env, fold.base)?;
        // each partial value is chosen by whether the set holds its member, which is one
        // value for a scalar but not for a sequence or set that grows per member, whose
        // folds the runtime loops type
        if !is_scalar(&acc) {
            return Ok(None);
        }
        for (e2, held, _) in members.into_iter().rev() {
            if matches!(held, V::C(Value::Bool(false))) {
                continue;
            }
            let frame = lookup_frame(&e2, &fold.bound.names[0]).expect("fold member binding");
            let member = frame.b.as_ref().map(|b| match b {
                Bind::Val(x) => x.clone(),
                _ => unreachable!("a fold binds a value"),
            });
            let step_env = self.round.frames.bind_member(scope, fold.elem, member);
            let step_env = self
                .round
                .frames
                .bind(&step_env, FOLD_ACC, Bind::Val(acc.clone()));
            // a step that fails where its member is held is TLC's error there
            acc = match self.ev_reached(cx, &step_env, &held, true, fold.step)? {
                Some(v) => self.select(cx, &held, v, acc)?,
                None => acc,
            };
        }
        Ok(Some(acc))
    }

    /// The fold `body` of operator `n` with set parameter `s` is, if it is one: `IF s = {}
    /// THEN base ELSE LET x == CHOOSE x \in s : TRUE IN step` (or the test negated, its arms
    /// swapped), where `step` names `s` and `n` only in calls `n(s \ {x})`
    fn fold_shape(&self, n: &str, s: &'a str, body: &'a Ast) -> Option<Fold<'a>> {
        let (base, elem, bound, inner) = fold_parts(n, s, body)?;
        // the step is rebuilt once per operator body, so the staged code it memoizes by
        // address is shared between calls
        let key = (body as *const Ast as usize, n.to_string(), s.to_string());
        let cached = self.folds.borrow().get(&key).copied();
        let step = match cached {
            Some(step) => step,
            None => {
                let step = fold_step(n, s, elem, inner);
                self.folds.borrow_mut().insert(key, step);
                step
            }
        }?;
        Some(Fold {
            set: s,
            domain: None,
            base,
            elem,
            bound,
            step,
        })
    }

    /// The definition TLC evaluates for the global name `n`: the replacement a cfg
    /// substitution such as `Step <- Write` names, or `n`'s own; None for an operator the
    /// evaluator implements, a constant the cfg gives a value, or a name with no definition
    fn evaluated_def(&self, n: &str) -> Option<&'a Def> {
        if self.consts.contains_key(n) {
            return None;
        }
        let n = match self.subst.get(n) {
            Some(r) if r != n && self.defs.contains_key(r.as_str()) => r.as_str(),
            _ if self.builtin(n) => return None,
            _ => n,
        };
        self.defs.get(n).copied()
    }

    /// Whether evaluating `e` in `env` reaches no operator with effects, through the
    /// definitions and operator arguments it names; `seen` holds the bodies already walked,
    /// each with its scope
    fn pure(&self, e: &'a Ast, env: &Env<'a>, seen: &mut HashSet<(usize, u64)>) -> bool {
        if let Ast::Ident(x) | Ast::Apply(x, _) = e {
            // a name bound inside `e` may resolve to an outer one here, which only walks more
            let reached = match lookup(env, x) {
                Some(Bind::Op(_, _, body, scope) | Bind::Lazy(body, scope, _)) => {
                    Some((*body, scope.clone()))
                }
                Some(Bind::Val(_) | Bind::At(_)) => None,
                None if is_effect(self.subst.get(x.as_str()).unwrap_or(x)) => return false,
                None => self.evaluated_def(x).map(|d| (&d.body, None)),
            };
            if let Some((body, scope)) = reached {
                let key = (body as *const Ast as usize, frame_id(&scope));
                if seen.insert(key) && !self.pure(body, &scope, seen) {
                    return false;
                }
            }
        }
        warpspec_syntax::lower::children(e)
            .into_iter()
            .all(|c| self.pure(c, env, seen))
    }

    /// Whether evaluating `e` surely evaluates one of `st`'s forced names, whichever values
    /// it reads: TLC evaluates both operands of an arithmetic or comparison operator and the
    /// arguments of a built-in operator, but only the arm of an IF it takes, a conjunction
    /// or disjunction up to its first deciding operand, and an operator's argument where
    /// its body evaluates the parameter
    fn forces(&self, e: &'a Ast, st: &Strict<'a>, depth: usize) -> bool {
        let f = |x: &'a Ast| self.forces(x, st, depth);
        match e {
            Ast::Ident(x) => st.forced.contains(x.as_str()),
            Ast::Not(x) | Ast::Neg(x) | Ast::Field(x, _) | Ast::Prefix(_, x) => f(x),
            Ast::And(xs) | Ast::Or(xs) => xs.first().is_some_and(f),
            Ast::Bin("=>", l, _) => f(l),
            Ast::Bin(_, l, r) => f(l) || f(r),
            Ast::If(c, a, b) => f(c) || f(a) && f(b),
            Ast::Case(arms, other) => {
                arms.first().is_some_and(|(g, _)| f(g))
                    || other.as_deref().is_some_and(f) && arms.iter().all(|(_, a)| f(a))
            }
            Ast::App(g, args) => f(g) || args.iter().any(f),
            Ast::Tuple(xs) | Ast::SetEnum(xs) => xs.iter().any(f),
            Ast::Record(fields) => fields.iter().any(|(_, x)| f(x)),
            Ast::Let(defs, body) => {
                let mut inner = st.clone();
                for d in defs {
                    inner.hide(&d.name);
                    if d.params.is_empty() {
                        // a definition is evaluated where it is first read
                        if self.forces(&d.body, &inner, depth) {
                            inner.forced.insert(d.name.as_str());
                        }
                    } else {
                        inner.lets.push(&**d);
                    }
                }
                self.forces(body, &inner, depth)
            }
            Ast::Apply(name, args) => self.forces_call(name, args, st, depth),
            _ => false,
        }
    }

    /// Whether the call `name(args)` surely evaluates one of `st`'s forced names
    fn forces_call(&self, name: &str, args: &'a [Ast], st: &Strict<'a>, depth: usize) -> bool {
        // past this many nested calls the step is taken to skip its recursive call
        const MAX_DEPTH: usize = 16;
        let forcing = |params: &'a [String]| -> HashSet<&'a str> {
            args.iter()
                .zip(params)
                .filter(|(a, _)| self.forces(a, st, depth))
                .map(|(_, p)| p.as_str())
                .collect()
        };
        if st.opaque.contains(name) || depth >= MAX_DEPTH {
            return false;
        }
        // an operator's body sees its parameters, and a LET operator's also the names it
        // is defined among
        if let Some(&d) = st.lets.iter().rev().find(|d| d.name == name) {
            let mut inner = st.clone();
            for p in &d.params {
                inner.hide(p);
            }
            inner.forced.extend(forcing(&d.params));
            inner.opaque.extend(op_params(&d.params, &d.op_arity));
            return self.forces(&d.body, &inner, depth + 1);
        }
        let callee = match lookup(&st.env, name) {
            Some(Bind::Op(params, arity, body, scope)) => {
                let opaque = arity.map_or(vec![], |a| op_params(params, a));
                Some((*params, *body, scope.clone(), opaque))
            }
            Some(_) => return false,
            None => self.evaluated_def(name).map(|d| {
                (
                    d.params.as_slice(),
                    &d.body,
                    None,
                    op_params(&d.params, &d.op_arity),
                )
            }),
        };
        match callee {
            Some((params, body, env, opaque)) => {
                let inner = Strict {
                    forced: forcing(params),
                    opaque: opaque.into_iter().collect(),
                    lets: vec![],
                    env,
                };
                self.forces(body, &inner, depth + 1)
            }
            // a built-in operator evaluates its arguments, bar the effects the fold refuses
            None => args.iter().any(|a| self.forces(a, st, depth)),
        }
    }
}

/// What [`Gen::forces`] knows of a scope
#[derive(Clone)]
struct Strict<'a> {
    /// The names whose evaluation evaluates the recursive call
    forced: HashSet<&'a str>,
    /// Operator parameters, whose operator is not known here
    opaque: HashSet<&'a str>,
    /// The LET operators with parameters defined around the expression
    lets: Vec<&'a Def>,
    /// The scope the expression's other names resolve in
    env: Env<'a>,
}

impl<'a> Strict<'a> {
    /// The scope of a fold's step, where only [`FOLD_ACC`] is forced
    fn top(env: Env<'a>) -> Self {
        Strict {
            forced: HashSet::from([FOLD_ACC]),
            opaque: HashSet::new(),
            lets: vec![],
            env,
        }
    }

    /// Hides the outer meaning of `name`, which a definition or parameter binds again
    fn hide(&mut self, name: &str) {
        self.forced.remove(name);
        self.opaque.remove(name);
        self.lets.retain(|d| d.name != name);
    }
}

/// The operator parameters among `params`, by their arities
fn op_params<'a>(params: &'a [String], arity: &[usize]) -> Vec<&'a str> {
    params
        .iter()
        .zip(arity)
        .filter(|(_, a)| **a > 0)
        .map(|(p, _)| p.as_str())
        .collect()
}

/// A fold may discard or repeat calls, including assertions that could fail
fn is_effect(name: &str) -> bool {
    use warpspec_sema::overrides::JavaOverride;
    let bare = name.rsplit('!').next().unwrap_or(name);
    bare == "Assert"
        || JavaOverride::ALL.iter().any(|id| {
            let op = id.operator();
            op.name == bare && !id.pure()
        })
}

/// A recursive function `f[s \in SUBSET S] == e` lowers to `f!app($arg) == CASE $arg \in
/// SUBSET S -> LET s == $arg IN e`: its bound name, the domain test, and `e`. Any other body
/// is its own, with the parameter `p` as the bound name and no domain test
fn peel_function<'a>(p: &'a str, body: &'a Ast) -> (&'a str, Option<&'a Ast>, &'a Ast) {
    if let Ast::Case(arms, None) = body
        && let [(test, Ast::Let(defs, e))] = arms.as_slice()
        && let [d] = defs.as_slice()
        && d.params.is_empty()
        && matches!(&d.body, Ast::Ident(a) if a == p)
    {
        let member = match test {
            Ast::And(xs) if xs.len() == 1 => &xs[0],
            t => t,
        };
        if let Ast::Bin("\\in", x, dom) = member
            && matches!(&**x, Ast::Ident(a) if a == p)
            && matches!(&**dom, Ast::Prefix("SUBSET", _))
        {
            return (d.name.as_str(), Some(test), e);
        }
    }
    (p, None, body)
}

/// The step of each fold recognized so far, by the operator body, the operator and its
/// parameter; None for a body that is no fold
pub type Folds = RefCell<HashMap<(usize, String, String), Option<&'static Ast>>>;

/// The parts of a fold `IF s = {} THEN base ELSE LET x == CHOOSE x \in s : TRUE IN step`
/// (or the test negated, its arms swapped): its base, element name, CHOOSE bound and step
fn fold_parts<'a>(
    n: &str,
    s: &str,
    body: &'a Ast,
) -> Option<(&'a Ast, &'a str, &'a Bound, &'a Ast)> {
    let Ast::If(c, a, b) = body else {
        return None;
    };
    let empty = |x: &Ast| matches!(x, Ast::SetEnum(xs) if xs.is_empty());
    let is_s = |x: &Ast| matches!(x, Ast::Ident(y) if y == s);
    let (base, rest) = match &**c {
        Ast::Bin("=", l, r) if is_s(l) && empty(r) || empty(l) && is_s(r) => (&**a, &**b),
        Ast::Bin("/=" | "#", l, r) if is_s(l) && empty(r) || empty(l) && is_s(r) => (&**b, &**a),
        _ => return None,
    };
    if mentions(base, n) {
        return None;
    }
    let Ast::Let(defs, inner) = rest else {
        return None;
    };
    let [d] = defs.as_slice() else {
        return None;
    };
    let Ast::Choose(bound, pred) = &d.body else {
        return None;
    };
    if !d.params.is_empty()
        || bound.tuple
        || bound.names.len() != 1
        || !is_s(&bound.set)
        || !matches!(&**pred, Ast::Bool(true))
    {
        return None;
    }
    Some((base, d.name.as_str(), &**bound, &**inner))
}

/// The step `inner` of a fold, each recursive call replaced by [`FOLD_ACC`]; None unless the
/// step reads the set only through the recursive call, whose value is the fold of the
/// members after the element
fn fold_step(n: &str, s: &str, elem: &str, inner: &Ast) -> Option<&'static Ast> {
    let (mut calls, mut ok) = (0, true);
    let step = replace_calls(inner, n, s, elem, &mut calls, &mut ok);
    if !ok || calls == 0 || mentions(&step, s) || mentions(&step, n) {
        return None;
    }
    Some(leak(step))
}

/// `e` with each recursive call `n(s \ {elem})` (or `f[s \ {elem}]` for `n` the function
/// `f`'s `f!app`) replaced by [`FOLD_ACC`], counting them; clears `ok` where a name the
/// call reads is bound again inside `e`, so the call would read another value
fn replace_calls(e: &Ast, n: &str, s: &str, elem: &str, calls: &mut usize, ok: &mut bool) -> Ast {
    let rest = |arg: &Ast| {
        matches!(arg, Ast::Bin("\\", l, r)
            if matches!(&**l, Ast::Ident(y) if y == s)
                && matches!(&**r, Ast::SetEnum(xs) if matches!(xs.as_slice(), [Ast::Ident(z)] if z == elem)))
    };
    let fname = n.strip_suffix(warpspec_syntax::lower::FUNCTION_APP);
    let is_call = match e {
        Ast::Apply(m, args) => m == n && matches!(args.as_slice(), [a] if rest(a)),
        Ast::App(f, args) => {
            matches!(&**f, Ast::Ident(m) if Some(m.as_str()) == fname)
                && matches!(args.as_slice(), [a] if rest(a))
        }
        _ => false,
    };
    if is_call {
        *calls += 1;
        return Ast::Ident(FOLD_ACC.into());
    }
    if !*ok || rebinds(e, &[n, s, elem]) {
        *ok = false;
        return e.clone();
    }
    warpspec_syntax::lower::map_children(e, &mut |c| replace_calls(c, n, s, elem, calls, ok))
}

/// Whether `e` itself binds one of `names`: a quantifier, CHOOSE, set or function
/// constructor's bound, a LAMBDA's parameter or a LET definition
fn rebinds(e: &Ast, names: &[&str]) -> bool {
    let hit = |x: &str| names.contains(&x);
    let bound = |bs: &[Bound]| bs.iter().any(|b| b.names.iter().any(|x| hit(x)));
    match e {
        Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => bound(bs),
        Ast::Choose(b, _) | Ast::SetFilter(b, _) => bound(std::slice::from_ref(&**b)),
        Ast::Lambda(ps, _) => ps.iter().any(|p| hit(p)),
        Ast::Let(defs, _) => defs
            .iter()
            .any(|d| hit(&d.name) || d.params.iter().any(|p| hit(p))),
        _ => false,
    }
}

/// Whether `v` is an integer, Boolean, string or model value, a fold's accumulator that
/// keeps one type whichever members the set holds
pub(super) fn is_scalar(v: &V) -> bool {
    match v {
        V::C(c) => matches!(
            c,
            Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Model(_)
        ),
        V::I(_) | V::B(_) => true,
        V::E(u, _) => u.list.iter().all(|c| {
            matches!(
                c,
                Value::Int(_) | Value::Bool(_) | Value::Str(_) | Value::Model(_)
            )
        }),
        _ => false,
    }
}

fn leak(a: Ast) -> &'static Ast {
    // a fold's step is built once per operator body, which lives as long as the generator
    Box::leak(Box::new(a))
}
