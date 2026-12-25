//! Pair split sites with their resolved expressions while the machine borrows the program

use super::{Act, LabelArgs};
use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Env, LetFrom, Machine, Members, bind_slots, let_frame, lookup, push,
};
use crate::level::{Outer, expr_level};
use crate::value::Value;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use warpspec_sema::actions::{self, ActionHost, Body, Callee, HostError, Lookup, Written};
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, LetGroup};
use warpspec_sema::level::{Level, LevelSemantics};
use warpspec_syntax::lower::{Ast, Bound, Def, strip_hygiene_suffix};

pub(crate) struct Source {
    pub(crate) defs: Vec<Arc<Def>>,
    pub(crate) spec: Option<Ast>,
    pub(crate) declared: HashSet<String>,
    pub(crate) substituted: HashSet<String>,
    pub(crate) origins: HashMap<String, String>,
    pub(crate) replacements: HashMap<String, String>,
}

impl Source {
    fn display(&self, n: &str) -> String {
        let original = if self.substituted.contains(n) {
            n
        } else {
            self.origins.get(n).map_or(n, String::as_str)
        };
        strip_hygiene_suffix(original).to_string()
    }
}

pub(crate) struct Planned<'p> {
    pub(super) pred: &'p Expr,
    pub(super) env: Env<'p>,
    pub(crate) act: Act,
}

impl<'p> Planned<'p> {
    /// The action's predicate and the scope startup resolved it in, as a compiler reads them
    pub(crate) fn predicate(&self) -> (&'p Expr, &Env<'p>) {
        (self.pred, &self.env)
    }
}

#[derive(Default)]
struct Sites<'p> {
    expr: HashMap<*const Ast, &'p Expr>,
    bounds: HashMap<*const Bound, &'p Bind>,
    groups: HashMap<*const Arc<Def>, &'p LetGroup>,
    locals: HashMap<ExprId, &'p Def>,
}

impl<'p> Sites<'p> {
    fn index(&mut self, a: &'p Ast, e: &'p Expr) {
        self.expr.insert(a, e);
        match (a, &e.kind) {
            (Ast::Label(x), ExprKind::Label(y)) => self.index(x, y),
            (Ast::Let(ds, x), ExprKind::Let(g, y)) => {
                self.groups.insert(ds.as_ptr(), g);
                for (d, l) in ds.iter().zip(&g.defs) {
                    self.locals.insert(l.body.id(), d);
                    self.index(&d.body, &l.body);
                }
                self.index(x, y);
            }
            (Ast::Quant(false, bs, x), ExprKind::Quant(false, binds, y)) => {
                for (b, v) in bs.iter().zip(binds) {
                    self.bounds.insert(b, v);
                }
                self.index(x, y);
            }
            (Ast::Or(xs), ExprKind::Or(ys)) => {
                for (x, y) in xs.iter().zip(ys) {
                    self.index(x, y);
                }
            }
            (Ast::Apply(_, xs), ExprKind::Call(_, ys) | ExprKind::CallLocal(_, ys)) => {
                for (x, y) in xs.iter().zip(ys) {
                    self.expr.insert(x, y);
                }
            }
            (Ast::Bin(_, x, y), ExprKind::Call(_, args) | ExprKind::CallLocal(_, args))
                if args.len() == 2 =>
            {
                self.expr.insert(&**x, &args[0]);
                self.expr.insert(&**y, &args[1]);
            }
            _ => {}
        }
    }
    fn get(&self, a: &Ast) -> Option<&'p Expr> {
        self.expr.get(&std::ptr::from_ref(a)).copied()
    }
}

struct Host<'m, 'p> {
    m: &'m Machine<'p>,
    sites: Sites<'p>,
}

#[derive(Clone)]
enum Arg<'p> {
    Val(Value),
    Op(Closure<'p>),
}

type Result<T> = std::result::Result<T, HostError<Fault>>;
fn fault(f: Fault) -> HostError<Fault> {
    match f {
        f if f.is_refusal() => HostError::Refuses(f),
        _ => HostError::Throws(f),
    }
}

fn body(d: &Def, substituted: bool) -> Body<'_> {
    if substituted {
        Body::Substituted(&d.body)
    } else {
        Body::Plain(&d.body)
    }
}

impl<'p> ActionHost<'p> for Host<'_, 'p> {
    type Env = Env<'p>;
    type Value = Arg<'p>;
    type Op = String;
    type Fault = Fault;
    type Domain = (Members, u128);
    fn lookup(&self, site: &'p Ast, n: &'p str, env: &Env<'p>) -> Lookup<'p, Env<'p>, String> {
        let src = &self.m.prog.action_source;
        let name = src.display(n);
        let written = if src.declared.contains(n) {
            Written::NotDefinition
        } else {
            Written::Definition(name.clone())
        };
        match self.sites.get(site).map(|e| &e.kind) {
            Some(ExprKind::Call(id, _)) => {
                let op = &self.m.prog.hir.ops[*id];
                let Some(d) = src.defs.get(id.index()) else {
                    return Lookup::Opaque(written);
                };
                // startup defers pure definitions until first use, so an empty memo does not mean TLC unfolds the call
                if op.params.is_empty()
                    && !src.replacements.contains_key(n)
                    && matches!(self.m.folded(*id), Ok(Some(_)))
                {
                    return Lookup::Opaque(written);
                }
                let def = src.replacements.get(n).unwrap_or(&op.name);
                Lookup::Def(Callee {
                    written,
                    def: src.display(def),
                    params: &d.params,
                    body: body(d, src.substituted.contains(def)),
                    env: None,
                })
            }
            Some(ExprKind::Local(s) | ExprKind::CallLocal(s, _)) => {
                let (b, frame) = lookup(env, *s);
                let Binding::Let(l, ..) = b else {
                    return Lookup::Opaque(Written::NotDefinition);
                };
                let d = self.sites.locals[&l.body.id()];
                Lookup::Def(Callee {
                    written: Written::Definition(name.clone()),
                    def: name,
                    params: &d.params,
                    body: body(
                        d,
                        l.instance == warpspec_syntax::lower::InstanceRole::SubstitutedCopy,
                    ),
                    env: Some(frame.clone()),
                })
            }
            Some(ExprKind::Var(_) | ExprKind::Fresh(_)) => Lookup::Opaque(Written::NotDefinition),
            Some(ExprKind::Builtin(..))
                if matches!(site, Ast::Bin(..))
                    && warpspec_sema::level::JavaOp::named(n).is_none() =>
            {
                Lookup::BuiltIn
            }
            Some(
                ExprKind::Builtin(..)
                | ExprKind::Lit(_)
                | ExprKind::Const(_)
                | ExprKind::Unsupported(_),
            ) => Lookup::Opaque(written),
            _ => Lookup::BuiltIn,
        }
    }
    fn level(&self, a: &'p Ast, env: &Env<'p>) -> Level {
        self.sites.get(a).map_or(Level::Constant, |e| {
            expr_level(
                self.m.prog.hir.ops.defs(),
                e,
                env,
                LevelSemantics::SanyLexical,
                Outer::Formal,
            )
        })
    }
    fn eval(&mut self, a: &'p Ast, env: &Env<'p>) -> Result<Arg<'p>> {
        let e = self.sites.get(a).ok_or_else(|| {
            HostError::Refuses(Fault::unsupported("an unresolved action argument"))
        })?;
        match &e.kind {
            ExprKind::OpRef(id) => return Ok(Arg::Op(Closure::Global(*id))),
            ExprKind::Lambda(l) => return Ok(Arg::Op(Closure::Lambda(l, env.clone()))),
            ExprKind::Local(s) => {
                let (b, f) = lookup(env, *s);
                match b {
                    Binding::Op(c) => return Ok(Arg::Op(c.clone())),
                    Binding::Let(d, ..) if !d.params.is_empty() => {
                        return Ok(Arg::Op(Closure::Let(d, f.clone())));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        self.m
            .eval(e, env, &Ctx::CONSTANT)
            .map(Arg::Val)
            .map_err(fault)
    }
    fn domains(&mut self, bs: &'p [Bound], env: &Env<'p>) -> Result<Vec<Self::Domain>> {
        let mut last = None;
        bs.iter()
            .map(|b| {
                let v = self
                    .sites
                    .bounds
                    .get(&std::ptr::from_ref(b))
                    .ok_or_else(|| {
                        HostError::Refuses(Fault::unsupported("an unresolved action domain"))
                    })?;
                let set = match &last {
                    Some(s) if b.shares_set => s,
                    _ => last.insert(self.m.eval(&v.set, env, &Ctx::CONSTANT).map_err(fault)?),
                };
                Ok((Members::normalized(set, self.m.budget()).map_err(fault)?, 0))
            })
            .collect()
    }
    fn next_member(&mut self, (xs, i): &mut Self::Domain) -> Result<Option<Arg<'p>>> {
        if *i == xs.len() {
            return Ok(None);
        }
        let budget = self.m.budget();
        budget.tick().map_err(fault)?;
        let v = xs.get(*i, budget).map_err(fault)?;
        *i += 1;
        Ok(Some(Arg::Val(v)))
    }
    fn reset(&mut self, d: &mut Self::Domain) -> Result<()> {
        d.1 = 0;
        Ok(())
    }
    fn bind(&mut self, env: &Env<'p>, b: &'p Bound, v: Arg<'p>) -> Result<Env<'p>> {
        let Arg::Val(v) = v else { unreachable!() };
        Ok(push(
            env,
            bind_slots(self.sites.bounds[&std::ptr::from_ref(b)], &v).map_err(fault)?,
        ))
    }
    fn bind_let(&self, env: &Env<'p>, ds: &'p [Arc<Def>]) -> Env<'p> {
        let_frame(self.sites.groups[&ds.as_ptr()], env, LetFrom::Action)
    }
    fn bind_args(&self, c: &Callee<'p, Env<'p>, String>, args: &[Arg<'p>]) -> Env<'p> {
        if args.is_empty() {
            return c.env.clone();
        }
        push(
            &c.env,
            args.iter()
                .map(|a| match a {
                    Arg::Val(v) => Binding::Val(v.clone()),
                    Arg::Op(c) => Binding::Op(c.clone()),
                })
                .collect(),
        )
    }
}

pub(crate) enum SplitFailure {
    Startup(String),
    Refused(Fault),
}

impl<'p> Machine<'p> {
    pub(crate) fn next_actions(&self) -> std::result::Result<&[Planned<'p>], SplitFailure> {
        if let Some(actions) = self.actions.get() {
            return Ok(actions);
        }
        let src = &self.prog.action_source;
        let mut sites = Sites::default();
        for (d, op) in src.defs.iter().zip(self.prog.hir.ops.defs()) {
            sites.index(&d.body, &op.body);
        }
        let Some(next) = &self.prog.plan.next else {
            return Ok(self.actions.get_or_init(Vec::new));
        };
        let (root, name) = match (&src.spec, &next.kind) {
            (Some(a), _) => {
                sites.index(a, next);
                (Body::Plain(a), None)
            }
            (None, ExprKind::Call(id, _)) => {
                let d = &src.defs[id.index()];
                let n = src.replacements.get(&d.name).unwrap_or(&d.name);
                (body(d, src.substituted.contains(n)), Some(src.display(n)))
            }
            _ => return Ok(self.actions.get_or_init(Vec::new)),
        };
        let mut host = Host { m: self, sites };
        self.startup.splitting_actions.set(true);
        let actions = self.with_levels(1, None, || actions::split(&mut host, root, &None, name));
        self.startup.splitting_actions.set(false);
        let actions = actions.map_err(|e| match e {
            actions::SplitError::Throws(t) => match t {
                actions::Thrown::NotDefinition { name } => SplitFailure::Refused(
                    Fault::unsupported(format!("action {name} is not an operator definition")),
                ),
                actions::Thrown::NotBoolean => SplitFailure::Startup(
                    "The next state relation is not a boolean expression".into(),
                ),
                actions::Thrown::Eval(f) => SplitFailure::Startup(f.message().to_string()),
            },
            actions::SplitError::Refused(actions::Refusal::Host(f)) => SplitFailure::Refused(f),
            _ => SplitFailure::Refused(Fault::unsupported(format!(
                "splitting Next into TLC actions: {e:?}"
            ))),
        })?;
        let plan = actions
            .into_iter()
            .enumerate()
            .map(|(i, a)| {
                // a trace dump reads the arguments back from the action label
                let args = a.name_args().filter(|xs| !xs.is_empty());
                for arg in args.into_iter().flatten() {
                    if let Arg::Val(v) = arg {
                        crate::value::check_replay_text(v)?;
                    }
                }
                let args = args.map(|xs| {
                    let values = xs
                        .iter()
                        .map(|v| match v {
                            Arg::Val(v) => Some(v.clone()),
                            Arg::Op(_) => None,
                        })
                        .collect::<Option<Vec<_>>>();
                    if let Some(values) = values {
                        return LabelArgs::Values(values.into());
                    }
                    let shown = xs
                        .iter()
                        .map(|v| {
                            let name = match v {
                                Arg::Val(v) => return v.to_string(),
                                Arg::Op(Closure::Global(id)) => {
                                    src.display(&self.prog.hir.ops[*id].name)
                                }
                                Arg::Op(Closure::Lambda(..)) => "LAMBDA".into(),
                                Arg::Op(Closure::Let(d, _)) => src.display(&d.name),
                                // only a -postCondition module passes one, and it has no actions
                                Arg::Op(Closure::Undefined) => "with no definition".into(),
                            };
                            format!("<Operator {name}>")
                        })
                        .collect::<Vec<_>>();
                    LabelArgs::WithOperator(Rc::from(shown.join(", ")))
                });
                let act = Act {
                    name: Rc::from(a.name.as_deref().unwrap_or("Next")),
                    args,
                    split: i as u64,
                };
                let pred = host
                    .sites
                    .get(a.pred)
                    .ok_or_else(|| Fault::unsupported("an unresolved action predicate"))?;
                Ok(Planned {
                    pred,
                    env: a.env,
                    act,
                })
            })
            .collect::<R<Vec<_>>>()
            .map_err(SplitFailure::Refused)?;
        Ok(self.actions.get_or_init(|| plan))
    }
}
