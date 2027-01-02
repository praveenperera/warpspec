//! Pair split sites with their resolved expressions while the machine borrows the program

use super::{Act, Called, LabelArgs};
use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Env, LetFrom, Machine, Members, bind_slots, let_frame, lookup, push,
};
use crate::list::List;
use crate::value::Value;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use warpspec_sema::actions::{self, ActionHost, Body, Callee, HostError, Lookup, Written};
use warpspec_sema::hir::{Bind, Expr, ExprId, ExprKind, LetGroup, OpId};
use warpspec_sema::level::{
    AstLevelContext, Global, JavaOp, Level, LevelSemantics, LexScope, Resolved, ast_level,
};
use warpspec_syntax::lower::{Ast, Bound, Def, Name, SiteId, strip_hygiene_suffix};

pub(crate) struct Source {
    pub(crate) defs: Vec<Arc<Def>>,
    pub(crate) spec: Option<Ast>,
    /// Pre-cfg written definitions by lowered name, for SANY's lexical level
    pub(crate) written_defs: HashMap<String, OpId>,
    /// The definition each occurrence of a name several definitions share reads
    pub(crate) shared: HashMap<SiteId, OpId>,
    /// Declared state variables, for SANY's lexical level
    pub(crate) variables: HashSet<String>,
    /// Pre-cfg standard/library Java operators with non-constant minLevel, by lowered name
    pub(crate) java_ops: HashMap<String, JavaOp>,
    pub(crate) declared: HashSet<String>,
    pub(crate) origins: HashMap<String, String>,
    pub(crate) replacements: HashMap<String, String>,
}

impl Source {
    pub(crate) fn is_wrapped(&self, n: &str) -> bool {
        self.written_defs
            .get(n)
            .is_some_and(|id| self.defs[id.index()].is_wrapped())
    }

    fn display(&self, n: &str) -> String {
        let original = if self.is_wrapped(n) {
            n
        } else {
            self.origins.get(n).map_or(n, String::as_str)
        };
        strip_hygiene_suffix(original).to_string()
    }
}

/// How TLC names an action it split Next into (`Action.getName`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Naming {
    /// A definition names it, and its [`Act`] holds that name
    Defined,
    /// A disjunct the SPECIFICATION writes out in place, which no definition names. Its [`Act`]
    /// holds the name traces show it by
    Unnamed,
}

pub(crate) struct Planned<'p> {
    pub(super) pred: &'p Expr,
    pub(super) env: Env<'p>,
    pub(crate) act: Act,
    naming: Naming,
}

impl<'p> Planned<'p> {
    /// The action's predicate and the scope startup resolved it in, as a compiler reads them
    pub(crate) fn predicate(&self) -> (&'p Expr, &Env<'p>) {
        (self.pred, &self.env)
    }

    /// An action startup split on another machine, with the predicate and scope this one has
    pub(crate) fn thawed(
        pred: &'p Expr,
        env: Env<'p>,
        (name, naming): (&str, Naming),
        args: Option<LabelArgs<List<Value>, Rc<str>>>,
        split: u64,
    ) -> Self {
        let act = Act::called(Called {
            name: Rc::from(name),
            args,
            split,
        });
        Self {
            pred,
            env,
            act,
            naming,
        }
    }

    pub(crate) fn naming(&self) -> Naming {
        self.naming
    }

    /// The name TLC's messages give the action
    pub(crate) fn tlc_name(&self) -> &str {
        match self.naming {
            Naming::Defined => &self.act.name,
            Naming::Unnamed => "UnnamedAction",
        }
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

/// Evaluation frames paired with SANY's pre-cfg lexical scope for `ActionHost::level`
#[derive(Clone)]
struct SplitEnv<'p> {
    eval: Env<'p>,
    lex: LexScope<'p, ()>,
    lets: Option<Rc<LetScope<'p>>>,
}

struct LetScope<'p> {
    frame: usize,
    lex: LexScope<'p, ()>,
    up: Option<Rc<LetScope<'p>>>,
}

impl<'p> SplitEnv<'p> {
    fn top() -> Self {
        Self {
            eval: None,
            lex: LexScope::new(()),
            lets: None,
        }
    }

    fn find_let(&self, frame: usize) -> Option<Rc<LetScope<'p>>> {
        let mut cur = self.lets.as_ref();
        while let Some(node) = cur {
            if node.frame == frame {
                return Some(node.clone());
            }
            cur = node.up.as_ref();
        }
        None
    }
}

/// SANY's pre-cfg lexical level context over the written AST (ignoring cfg `=`/`<-` bindings)
#[derive(Clone, Copy)]
struct SanyLevels<'p>(&'p Source);

impl<'p> AstLevelContext<'p> for SanyLevels<'p> {
    type Env = LexScope<'p, ()>;

    fn resolve(
        &self,
        n: &'p Name,
        args: &'p [Ast],
        env: &Self::Env,
        sem: LevelSemantics,
    ) -> Resolved<'p, Self::Env> {
        if let Some(r) = env.resolve_local(n, args, sem) {
            return r;
        }
        let global = if self.0.variables.contains(n.as_str()) {
            Global::Variable
        } else if self.0.declared.contains(n.as_str()) {
            Global::Constant
        } else if let Some(&op) = self.0.java_ops.get(n.as_str()) {
            Global::Java(op)
        } else if let Some(&id) =
            (self.0.shared.get(&n.site())).or_else(|| self.0.written_defs.get(n.as_str()))
        {
            Global::Def(&self.0.defs[id.index()])
        } else {
            JavaOp::named(n).map_or(Global::Opaque(Level::Constant), Global::Java)
        };
        global.resolve(args, env, (), sem)
    }

    fn bind_let(&self, env: &Self::Env, defs: &'p [Arc<Def>]) -> Self::Env {
        env.bind_let(defs)
    }

    fn bind_constants(&self, env: &Self::Env, names: &[&'p str]) -> Self::Env {
        env.constants(names.iter().copied())
    }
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
    type Env = SplitEnv<'p>;
    type Value = Arg<'p>;
    type Op = String;
    type Fault = Fault;
    type Domain = (Members, u128);
    fn lookup(
        &self,
        site: &'p Ast,
        n: &'p str,
        env: &SplitEnv<'p>,
    ) -> Lookup<'p, SplitEnv<'p>, String> {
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
                    body: body(d, d.is_wrapped()),
                    env: SplitEnv {
                        eval: self.m.definition_env(*id, &env.eval),
                        ..SplitEnv::top()
                    },
                })
            }
            Some(ExprKind::Local(s) | ExprKind::CallLocal(s, _)) => {
                let (b, frame) = lookup(&env.eval, *s);
                let Binding::Let(l, from, _) = b else {
                    return Lookup::Opaque(Written::NotDefinition);
                };
                let d = self.sites.locals[&l.body.id()];
                let found = env.find_let(Rc::as_ptr(frame) as usize);
                let callee_env = SplitEnv {
                    eval: if l.params.is_empty() {
                        self.m.let_env(l, *from, frame)
                    } else {
                        Some(frame.clone())
                    },
                    lex: found
                        .as_ref()
                        .map_or_else(|| LexScope::new(()), |n| n.lex.for_let_def(d)),
                    lets: found,
                };
                Lookup::Def(Callee {
                    written: Written::Definition(name.clone()),
                    def: name,
                    params: &d.params,
                    body: body(d, l.instance.is_wrapped()),
                    env: callee_env,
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
    fn level(&self, a: &'p Ast, env: &SplitEnv<'p>) -> Level {
        ast_level(
            SanyLevels(&self.m.prog.action_source),
            a,
            &env.lex,
            LevelSemantics::SanyLexical,
        )
    }
    fn eval(&mut self, a: &'p Ast, env: &SplitEnv<'p>) -> Result<Arg<'p>> {
        let e = self.sites.get(a).ok_or_else(|| {
            HostError::Refuses(Fault::unsupported("an unresolved action argument"))
        })?;
        match &e.kind {
            ExprKind::OpRef(id) => return Ok(Arg::Op(Closure::Global(*id))),
            ExprKind::Lambda(l) => return Ok(Arg::Op(Closure::Lambda(l, env.eval.clone()))),
            ExprKind::Local(s) => {
                let (b, f) = lookup(&env.eval, *s);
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
            .eval(e, &env.eval, &Ctx::CONSTANT)
            .map(Arg::Val)
            .map_err(fault)
    }
    fn domains(&mut self, bs: &'p [Bound], env: &SplitEnv<'p>) -> Result<Vec<Self::Domain>> {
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
                    _ => last.insert(
                        self.m
                            .eval(&v.set, &env.eval, &Ctx::CONSTANT)
                            .map_err(fault)?,
                    ),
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
    fn bind(&mut self, env: &SplitEnv<'p>, b: &'p Bound, v: Arg<'p>) -> Result<SplitEnv<'p>> {
        let Arg::Val(v) = v else { unreachable!() };
        Ok(SplitEnv {
            eval: push(
                &env.eval,
                bind_slots(self.sites.bounds[&std::ptr::from_ref(b)], &v).map_err(fault)?,
            ),
            lex: env.lex.constants(b.names.iter().map(String::as_str)),
            lets: env.lets.clone(),
        })
    }
    fn bind_let(&self, env: &SplitEnv<'p>, ds: &'p [Arc<Def>]) -> SplitEnv<'p> {
        let eval = let_frame(self.sites.groups[&ds.as_ptr()], &env.eval, LetFrom::Action);
        let lex = env.lex.bind_let(ds);
        let lets = eval.as_ref().map(|frame| {
            Rc::new(LetScope {
                frame: Rc::as_ptr(frame) as usize,
                lex: lex.clone(),
                up: env.lets.clone(),
            })
        });
        SplitEnv { eval, lex, lets }
    }
    fn bind_args(&self, c: &Callee<'p, SplitEnv<'p>, String>, args: &[Arg<'p>]) -> SplitEnv<'p> {
        if args.is_empty() {
            return c.env.clone();
        }
        SplitEnv {
            eval: push(
                &c.env.eval,
                args.iter()
                    .map(|a| match a {
                        Arg::Val(v) => Binding::Val(v.clone()),
                        Arg::Op(c) => Binding::Op(c.clone()),
                    })
                    .collect(),
            ),
            lex: c.env.lex.constants(c.params.iter().map(String::as_str)),
            lets: c.env.lets.clone(),
        }
    }
}

pub(crate) enum SplitFailure {
    Startup(String),
    Refused(Fault),
}

impl<'p> Machine<'p> {
    /// Runs `split` as SpecProcessor and `Tool.getActions` do, before any checker exists
    pub(crate) fn splitting<T>(&self, split: impl FnOnce() -> T) -> T {
        let outer = self.startup.splitting.replace(true);
        let out = split();
        self.startup.splitting.set(outer);
        out
    }

    /// Records where the spec writes each action for the captions of a trace, or that one name
    /// covers different actions
    pub(crate) fn name_actions(&self, actions: &[Planned<'_>]) {
        let mut messages = self.output.messages.borrow_mut();
        for action in actions {
            let at = self
                .prog
                .locations
                .get(&action.predicate().0.id())
                .map(crate::load::SpecLoc::location);
            messages
                .diagnostic_actions
                .entry(action.act.name.to_string())
                .and_modify(|previous| {
                    if *previous != at {
                        *previous = None
                    }
                })
                .or_insert(at);
        }
    }

    /// Takes over the split another machine of the run made, each action in its own place,
    /// before this one splits Next itself
    pub(crate) fn install_actions(&self, actions: Vec<Planned<'p>>) -> R<()> {
        let placed = actions.iter().zip(0..).all(|(a, at)| a.act.split == at);
        if !placed || self.actions.set(actions).is_err() {
            return Err(Fault::Internal(
                "a split of Next whose actions are out of place".into(),
            ));
        }
        Ok(())
    }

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
                (body(d, d.is_wrapped()), Some(src.display(n)))
            }
            _ => return Ok(self.actions.get_or_init(Vec::new)),
        };
        let mut host = Host { m: self, sites };
        let top = SplitEnv::top();
        let actions = self.splitting(|| {
            self.with_levels(1, None, || actions::split(&mut host, root, &top, name))
        });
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
            actions::SplitError::Refused(_) => SplitFailure::Refused(Fault::unsupported(format!(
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
                let (name, naming) = match a.name.as_deref() {
                    Some(name) => (name, Naming::Defined),
                    None => ("Next", Naming::Unnamed),
                };
                let act = Act::called(Called {
                    name: Rc::from(name),
                    args,
                    split: i as u64,
                });
                let pred = host
                    .sites
                    .get(a.pred)
                    .ok_or_else(|| Fault::unsupported("an unresolved action predicate"))?;
                Ok(Planned {
                    pred,
                    env: a.env.eval,
                    act,
                    naming,
                })
            })
            .collect::<R<Vec<_>>>()
            .map_err(SplitFailure::Refused)?;
        Ok(self.actions.get_or_init(|| plan))
    }
}
