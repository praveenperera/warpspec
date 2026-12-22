//! The split of Next into TLC's actions (`warpspec_sema::actions`), over specs SANY accepts,
//! resolved through the shared `Scopes` and `SpecProcessor`
//!
//! Cases marked "TLC:" were run through `tla2tools.jar` with `-coverage 1`, whose report lists
//! each action by name and location, and whose states-generated count shows an action reached
//! twice; the expected lists here are what TLC printed

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_sema::actions::{
    ActionHost, Body, CallThrew, Callee, HostAction, HostError, Lookup, Overridden, Refusal,
    SplitError, Step, Stop, Thrown, Written, split,
};
use warpspec_sema::binding::{InitialBindings, LoadedModules, LookupSite, SpecProcessor};
use warpspec_sema::cfg::{Value as CfgValue, from_config};
use warpspec_sema::scopes::{Node, Scopes, SymKind};
use warpspec_sema::shadow::is_standard_module;
use warpspec_sema::{Level, MAX_SPLIT_DEPTH};
use warpspec_syntax::lower::{self, Ast, Bound, Def, Module};
use warpspec_syntax::{Library, cfg as syntax_cfg, check_file};

static SEQ: AtomicUsize = AtomicUsize::new(0);

/// The modules of a spec SANY accepts, lowered, with its cfg
struct Spec {
    user: HashMap<String, Result<Module, String>>,
    std: HashMap<String, (Module, bool)>,
    cfg: warpspec_sema::cfg::Cfg,
    sany: LoadedModules,
}

fn load(root: &str, extra: &[(&'static str, &'static str)], cfg: &str) -> Spec {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-sema-actions-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("Root.tla");
    std::fs::write(&path, root).unwrap();
    let lib = extra
        .iter()
        .fold(Library::default(), |l, &(n, s)| l.with_module(n, s));
    let checked = check_file(&path, &lib);
    let loaded = warpspec_syntax::tlc_loaded_modules(&path, &lib, false);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(checked.accepted(), "{:?}", checked.errors());
    let sany = LoadedModules::of(&checked.spec().unwrap(), &loaded.unwrap()).unwrap();
    let user = checked
        .sources()
        .iter()
        .filter(|f| !is_standard_module(&f.name))
        .map(|f| {
            let m = lower::lower(&f.module).map_err(|e| e.to_string());
            (f.name.to_string(), m)
        })
        .collect();
    let parsed = syntax_cfg::parse("Root.cfg", cfg).unwrap();
    Spec {
        user,
        std: HashMap::new(),
        cfg: from_config(parsed).unwrap(),
        sany,
    }
}

/// A value of the test evaluator
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum V {
    Bool(bool),
    Int(i64),
    Str(String),
    Tuple(Vec<V>),
    Set(Vec<V>),
    /// An operator passed as an argument
    Op(String),
}

impl fmt::Display for V {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let list = |f: &mut fmt::Formatter<'_>, xs: &[V]| {
            let shown: Vec<String> = xs.iter().map(ToString::to_string).collect();
            write!(f, "{}", shown.join(", "))
        };
        match self {
            V::Bool(b) => write!(f, "{}", if *b { "TRUE" } else { "FALSE" }),
            V::Int(i) => write!(f, "{i}"),
            V::Str(s) => write!(f, "{s:?}"),
            V::Tuple(xs) => {
                write!(f, "<<")?;
                list(f, xs)?;
                write!(f, ">>")
            }
            V::Set(xs) => {
                write!(f, "{{")?;
                list(f, xs)?;
                write!(f, "}}")
            }
            V::Op(n) => write!(f, "{n}"),
        }
    }
}

/// A scope of the test evaluator: a module's names, under the names the split bound
#[derive(Clone)]
struct Env<'a> {
    module: &'a str,
    frames: Option<Rc<Frame<'a>>>,
}

struct Frame<'a> {
    bind: Binding<'a>,
    up: Option<Rc<Frame<'a>>>,
}

enum Binding<'a> {
    Value(&'a str, V),
    Lets(&'a [Arc<Def>]),
}

enum Local<'a> {
    Value(V),
    Let(&'a Def, Env<'a>),
}

impl<'a> Env<'a> {
    fn top(module: &'a str) -> Self {
        Env {
            module,
            frames: None,
        }
    }

    fn with(&self, bind: Binding<'a>) -> Self {
        Env {
            module: self.module,
            frames: Some(Rc::new(Frame {
                bind,
                up: self.frames.clone(),
            })),
        }
    }

    fn local(&self, n: &str) -> Option<Local<'a>> {
        let mut f = self.frames.clone();
        while let Some(fr) = f {
            match &fr.bind {
                Binding::Value(m, v) if *m == n => return Some(Local::Value(v.clone())),
                Binding::Lets(defs) => {
                    if let Some(d) = defs.iter().find(|d| d.name == n) {
                        let env = Env {
                            module: self.module,
                            frames: Some(fr.clone()),
                        };
                        return Some(Local::Let(d, env));
                    }
                }
                Binding::Value(..) => {}
            }
            f = fr.up.clone();
        }
        None
    }
}

/// What a module-level name is to the test evaluator
enum Global<'a> {
    Variable,
    Constant(Option<V>),
    /// A declaration with a definition to unfold: its own, or for a declared constant the one
    /// a cfg `<-` puts in its place
    Def {
        kind: SymKind,
        def: &'a Def,
        module: &'a str,
        substituted: bool,
        over: Overridden<&'a str>,
    },
}

/// An engine over the lowered syntax tree, as small as the tests need
struct Host<'a> {
    spec: &'a Spec,
    scopes: &'a Scopes<'a>,
    plan: &'a InitialBindings,
    /// The constant definitions TLC computes at startup, which the split never unfolds
    held: HashSet<&'static str>,
    /// How many arguments the split evaluated
    evals: Cell<usize>,
    prints: RefCell<Vec<V>>,
    omit_domain: bool,
}

type R<T> = Result<T, HostError<String>>;

fn throws<T>(why: impl Into<String>) -> R<T> {
    Err(HostError::Throws(why.into()))
}

/// A name the scopes hand back by value, kept for as long as the syntax tree it names
fn keep(s: &str) -> &'static str {
    Box::leak(s.to_string().into_boxed_str())
}

impl<'a> Host<'a> {
    fn module(&self, m: &str) -> &'a Module {
        let spec: &'a Spec = self.spec;
        spec.user[m].as_ref().unwrap()
    }

    fn def_in(&self, m: &str, n: &str) -> &'a Def {
        self.module(m)
            .defs
            .iter()
            .find(|d| d.name == n)
            .unwrap_or_else(|| panic!("{m} defines {n}"))
    }

    fn root(&self) -> &'static str {
        keep(self.scopes.root_name())
    }

    fn global(&self, m: &'a str, n: &'a str) -> Option<Global<'a>> {
        let resolved = self
            .plan
            .lookup(LookupSite::Occurrence { module: m, name: n });
        // a `<-` of a valued name binds the value, so only a written definition reaches here
        let over = Overridden::of(resolved, |w| {
            let y = self.plan.written().get(w).name();
            let sym = self.scopes.resolve_symbol(self.root(), y)?;
            (sym.kind == SymKind::Definition && !sym.standard && !self.held.contains(y))
                .then(|| keep(y))
        });
        if let Overridden::Replaced(y) = over {
            let target = self.scopes.resolve_symbol(self.root(), y)?;
            let module = keep(target.node.origin_module());
            let kind = if n.contains('!') {
                self.scopes.resolve_qualified(m, n)?.1.kind
            } else {
                self.scopes.resolve_symbol(m, n)?.kind
            };
            return Some(Global::Def {
                kind,
                def: self.def_in(module, y),
                module,
                substituted: matches!(target.body, Node::Copied { .. }),
                over,
            });
        }
        if n.contains('!') {
            let (op, sym) = self.scopes.resolve_qualified(m, n)?;
            let inst = n.split('!').next().unwrap();
            let target = &self
                .module(m)
                .instances
                .iter()
                .find(|i| i.name == inst)
                .unwrap()
                .module;
            // SANY substitutes every constant and variable the instantiated module declares
            let params = self
                .scopes
                .scope(target)
                .is_some_and(|s| s.values().any(|s| s.kind != SymKind::Definition));
            let origin = keep(sym.node.origin_module());
            return Some(Global::Def {
                kind: sym.kind,
                def: self.def_in(origin, &op),
                module: origin,
                substituted: params || matches!(sym.body, Node::Copied { .. }),
                over,
            });
        }
        let sym = self.scopes.resolve_symbol(m, n)?;
        Some(match (sym.kind, over) {
            (SymKind::Variable, _) => Global::Variable,
            (SymKind::Constant, _) => Global::Constant(self.constant(n)),
            (SymKind::Definition, _) => {
                let origin = keep(sym.node.origin_module());
                Global::Def {
                    kind: sym.kind,
                    def: self.def_in(origin, n),
                    module: origin,
                    // a bare INSTANCE that substitutes wraps the body it copies
                    substituted: matches!(sym.body, Node::Copied { .. }),
                    over,
                }
            }
        })
    }

    fn constant(&self, n: &str) -> Option<V> {
        let (_, v) = self.spec.cfg.base.constants.iter().find(|(k, _)| k == n)?;
        Some(match v {
            CfgValue::Int(i) => V::Int(*i),
            CfgValue::Bool(b) => V::Bool(*b),
            CfgValue::Str(s) => V::Str(s.clone()),
            other => panic!("cfg value {other:?}"),
        })
    }

    fn eval_in(&self, a: &'a Ast, env: &Env<'a>) -> R<V> {
        let int = |v: V| match v {
            V::Int(i) => Ok(i),
            v => throws(format!("{v} is not a number")),
        };
        match a {
            Ast::Num(i) => Ok(V::Int(*i)),
            Ast::Bool(b) => Ok(V::Bool(*b)),
            Ast::Str(s) => Ok(V::Str(s.clone())),
            Ast::Ident(n) => self.eval_name(n, &[], env),
            Ast::Apply(n, args) if n == "PrintT" => {
                let value = self.eval_in(&args[0], env)?;
                self.prints.borrow_mut().push(value);
                Ok(V::Bool(true))
            }
            Ast::Apply(n, args) => self.eval_name(n, args, env),
            Ast::SetEnum(xs) => {
                let mut vs = xs
                    .iter()
                    .map(|x| self.eval_in(x, env))
                    .collect::<R<Vec<_>>>()?;
                vs.sort();
                vs.dedup();
                Ok(V::Set(vs))
            }
            Ast::Tuple(xs) => Ok(V::Tuple(
                xs.iter().map(|x| self.eval_in(x, env)).collect::<R<_>>()?,
            )),
            Ast::Bin(op, l, r) => {
                let (l, r) = (self.eval_in(l, env)?, self.eval_in(r, env)?);
                match *op {
                    "=" => Ok(V::Bool(l == r)),
                    "+" => Ok(V::Int(int(l)? + int(r)?)),
                    ".." => Ok(V::Set((int(l)?..=int(r)?).map(V::Int).collect())),
                    "\\div" => match int(r)? {
                        0 => throws("The second argument of \\div is 0"),
                        d => Ok(V::Int(int(l)?.div_euclid(d))),
                    },
                    _ => Err(HostError::Refuses(format!("operator {op}"))),
                }
            }
            Ast::Choose(b, body) => {
                for m in self.members(&b.set, env)? {
                    let inner = bind_bound(env, b, m.clone())?;
                    if self.eval_in(body, &inner)? == V::Bool(true) {
                        return Ok(m);
                    }
                }
                throws("no element of the CHOOSE domain satisfies its predicate")
            }
            Ast::Prime(_) => throws("a primed variable read with no state"),
            other => Err(HostError::Refuses(format!("{other:?}"))),
        }
    }

    /// The value of `n` applied to `args`; an operator named without its arguments is an
    /// operator value, as an argument naming one is
    fn eval_name(&self, n: &'a str, args: &'a [Ast], env: &Env<'a>) -> R<V> {
        let call = |def: &'a Def, denv: Env<'a>| -> R<V> {
            if def.params.len() != args.len() {
                return Ok(V::Op(n.to_string()));
            }
            let mut inner = denv;
            for (p, a) in def.params.iter().zip(args) {
                inner = inner.with(Binding::Value(p, self.eval_in(a, env)?));
            }
            self.eval_in(&def.body, &inner)
        };
        match env.local(n) {
            Some(Local::Value(v)) => return Ok(v),
            Some(Local::Let(d, denv)) => return call(d, denv),
            None => {}
        }
        match self.global(env.module, n) {
            Some(Global::Variable) => throws(format!("the variable {n} read with no state")),
            Some(Global::Constant(Some(v))) => Ok(v),
            Some(Global::Constant(None)) => throws(format!("the constant {n} has no value")),
            Some(Global::Def { def, module, .. }) => call(def, Env::top(module)),
            None => throws(format!("unknown name {n}")),
        }
    }

    fn members(&self, set: &'a Ast, env: &Env<'a>) -> R<Vec<V>> {
        match self.eval_in(set, env)? {
            V::Set(vs) => Ok(vs),
            v => throws(format!("{v} is not an enumerable set")),
        }
    }

    /// SANY's level, as small as the tests need: a variable is a state, a prime an action, a
    /// bound name a constant, and a name the level of what it stands for
    fn level_in(&self, a: &'a Ast, env: &Env<'a>, depth: u32) -> Level {
        if depth > 32 {
            return Level::Constant;
        }
        let most = |xs: Vec<Level>| xs.into_iter().max().unwrap_or(Level::Constant);
        match a {
            Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) => Level::Action,
            Ast::Temporal("ENABLED", _, _) => Level::State,
            Ast::Temporal("<<>>_", _, _) => Level::Action,
            Ast::Temporal(..) => Level::Temporal,
            Ast::Ident(n) | Ast::Apply(n, _) => {
                let args: &'a [Ast] = match a {
                    Ast::Apply(_, args) => args,
                    _ => &[],
                };
                let of_args = most(args.iter().map(|x| self.level_in(x, env, depth)).collect());
                let of_name = match env.local(n) {
                    Some(Local::Value(_)) => Level::Constant,
                    Some(Local::Let(d, denv)) => self.level_in(&d.body, &denv, depth + 1),
                    None => match self.global(env.module, n) {
                        Some(Global::Variable) => Level::State,
                        Some(Global::Def { def, module, .. }) => {
                            self.level_in(&def.body, &Env::top(module), depth + 1)
                        }
                        _ => Level::Constant,
                    },
                };
                of_name.max(of_args)
            }
            Ast::Let(defs, body) => self.level_in(body, &env.with(Binding::Lets(defs)), depth),
            _ => most(
                lower::children(a)
                    .into_iter()
                    .map(|x| self.level_in(x, env, depth))
                    .collect(),
            ),
        }
    }
}

fn bind_bound<'a>(env: &Env<'a>, b: &'a Bound, v: V) -> R<Env<'a>> {
    if !b.tuple {
        return Ok(env.with(Binding::Value(&b.names[0], v)));
    }
    match v {
        V::Tuple(xs) if xs.len() == b.names.len() => Ok(b
            .names
            .iter()
            .zip(xs)
            .fold(env.clone(), |e, (n, x)| e.with(Binding::Value(n, x)))),
        v => throws(format!("{v} is no tuple of {} components", b.names.len())),
    }
}

#[derive(Clone)]
struct Domain<'a> {
    members: Vec<V>,
    at: usize,
    filter: Option<(&'a Bound, &'a Ast, Env<'a>)>,
}

impl<'a> ActionHost<'a> for Host<'a> {
    type Env = Env<'a>;
    type Value = V;
    type Op = String;
    type Fault = String;
    type Domain = Domain<'a>;
    const MAX_SPLIT_WORK: usize = 16_384;

    fn lookup(&self, _: &'a Ast, n: &'a str, env: &Env<'a>) -> Lookup<'a, Env<'a>, String> {
        match env.local(n) {
            Some(Local::Value(_)) => return Lookup::Opaque(Written::NotDefinition),
            Some(Local::Let(d, denv)) => {
                return Lookup::Def(Callee {
                    written: Written::Definition(n.to_string()),
                    def: n.to_string(),
                    params: &d.params,
                    body: Body::Plain(&d.body),
                    env: denv,
                });
            }
            None => {}
        }
        if matches!(
            n,
            "=" | "#"
                | "\\in"
                | "\\notin"
                | "=>"
                | "<=>"
                | "\\subseteq"
                | "\\cup"
                | "\\cap"
                | "\\"
                | "\\cdot"
        ) {
            return Lookup::BuiltIn;
        }
        if matches!(n, "TRUE" | "FALSE" | "BOOLEAN" | "STRING")
            || warpspec_sema::overrides::JavaOverride::lookup("Integers", n).is_some()
        {
            return Lookup::Opaque(Written::Definition(n.to_string()));
        }
        let Some(Global::Def {
            kind,
            def,
            module,
            substituted,
            over,
        }) = self.global(env.module, n)
        else {
            return Lookup::Opaque(Written::NotDefinition);
        };
        let written = Written::declared(kind, n.to_string());
        let callee = |name: &str, def: &'a Def, module: &'a str, substituted: bool| Callee {
            written: written.clone(),
            def: name.to_string(),
            params: &def.params,
            body: if substituted {
                Body::Substituted(&def.body)
            } else {
                Body::Plain(&def.body)
            },
            env: Env::top(module),
        };
        match over {
            Overridden::Opaque => Lookup::Opaque(written),
            Overridden::Replaced(y) => Lookup::Def(callee(y, def, module, substituted)),
            Overridden::AsWritten if self.held.contains(n) => Lookup::Opaque(written),
            Overridden::AsWritten => Lookup::Def(callee(n, def, module, substituted)),
        }
    }

    fn level(&self, arg: &'a Ast, env: &Env<'a>) -> Level {
        self.level_in(arg, env, 0)
    }

    fn eval(&mut self, arg: &'a Ast, env: &Env<'a>) -> R<V> {
        self.evals.set(self.evals.get() + 1);
        self.eval_in(arg, env)
    }

    fn domains(&mut self, bounds: &'a [Bound], env: &Env<'a>) -> R<Vec<Domain<'a>>> {
        let mut out: Vec<Domain<'a>> = Vec::new();
        for b in bounds {
            let d = match (b.shares_set, out.last()) {
                (true, Some(prev)) => prev.clone(),
                _ => {
                    let (set, filter) = match &b.set {
                        Ast::SetFilter(bound, pred) => (
                            &bound.set,
                            Some((bound.as_ref(), pred.as_ref(), env.clone())),
                        ),
                        set => (set, None),
                    };
                    Domain {
                        members: self.members(set, env)?,
                        at: 0,
                        filter,
                    }
                }
            };
            out.push(d);
        }
        if self.omit_domain {
            out.pop();
        }
        Ok(out)
    }

    fn next_member(&mut self, domain: &mut Domain<'a>) -> R<Option<V>> {
        while let Some(v) = domain.members.get(domain.at) {
            domain.at += 1;
            if let Some((bound, pred, env)) = &domain.filter {
                let inner = bind_bound(env, bound, v.clone())?;
                if self.eval_in(pred, &inner)? != V::Bool(true) {
                    continue;
                }
            }
            return Ok(Some(v.clone()));
        }
        Ok(None)
    }

    fn reset(&mut self, domain: &mut Domain<'a>) -> R<()> {
        domain.at = 0;
        Ok(())
    }

    fn bind(&mut self, env: &Env<'a>, bound: &'a Bound, value: V) -> R<Env<'a>> {
        bind_bound(env, bound, value)
    }

    fn bind_let(&self, env: &Env<'a>, defs: &'a [Arc<Def>]) -> Env<'a> {
        env.with(Binding::Lets(defs))
    }

    fn bind_args(&self, callee: &Callee<'a, Env<'a>, String>, args: &[V]) -> Env<'a> {
        callee
            .params
            .iter()
            .zip(args)
            .fold(callee.env.clone(), |e, (p, v)| {
                e.with(Binding::Value(p, v.clone()))
            })
    }
}

/// An action as the tests compare it: its name, the arguments a trace lists, the `\E` values
/// it was reached under, and why it stopped where that is not a form of the language
fn show<'a>(a: &HostAction<'a, Host<'a>>) -> String {
    let mut s = a.name.clone().unwrap_or_else(|| "<unnamed>".into());
    if let Some(args) = a.name_args().filter(|xs| !xs.is_empty()) {
        let shown: Vec<String> = args.iter().map(ToString::to_string).collect();
        s.push_str(&format!("({})", shown.join(", ")));
    }
    for step in &a.path {
        if let Step::Exists { values, .. } = step {
            let shown: Vec<String> = values.iter().map(ToString::to_string).collect();
            s.push_str(&format!(" @{}", shown.join(",")));
        }
    }
    let stop = match &a.stop {
        Stop::Form => return s,
        Stop::Opaque => "opaque".to_string(),
        Stop::StateArgument { index } => format!("state argument {index}"),
        Stop::CallThrew(CallThrew::Argument { index, .. }) => format!("argument {index} threw"),
        Stop::CallThrew(CallThrew::Body { kept, .. }) => format!("body threw, {kept} kept"),
        Stop::Substituted => "substituted".to_string(),
        Stop::EmptyDomain => "empty domain".to_string(),
        Stop::ExistsThrew(_) => "exists threw".to_string(),
    };
    format!("{s} [{stop}]")
}

/// What a split gave, and how many arguments it evaluated
struct Run {
    actions: Result<Vec<String>, SplitError<String>>,
    evals: usize,
    prints: Vec<V>,
}

/// The split of `Next` in the module `root`, with the modules `extra`, the cfg lines `cfg` and
/// the constant definitions TLC computes at startup `held`
fn run_root(
    root: &str,
    extra: &[(&'static str, &'static str)],
    cfg: &str,
    held: &[&'static str],
) -> Run {
    run_seed(root, extra, cfg, held, |host, next| {
        split(
            host,
            Body::Plain(next),
            &Env::top("Root"),
            Some("Next".into()),
        )
    })
}

fn run_seed(
    root: &str,
    extra: &[(&'static str, &'static str)],
    cfg: &str,
    held: &[&'static str],
    seed: impl for<'a> FnOnce(
        &mut Host<'a>,
        &'a Ast,
    ) -> Result<Vec<HostAction<'a, Host<'a>>>, SplitError<String>>,
) -> Run {
    let spec = load(root, extra, &format!("INIT Init\nNEXT Next\n{cfg}"));
    let scopes = Scopes::new(&spec.user, &spec.std, "Root");
    let plan =
        SpecProcessor::plan(spec.sany.clone(), &spec.cfg.base, &spec.cfg.scoped_values).unwrap();
    let mut host = Host {
        spec: &spec,
        scopes: &scopes,
        plan: &plan,
        held: held.iter().copied().collect(),
        evals: Cell::new(0),
        prints: RefCell::default(),
        omit_domain: false,
    };
    let next = &host.def_in("Root", "Next").body;
    let actions = seed(&mut host, next).map(|v| v.iter().map(show).collect());
    Run {
        actions,
        evals: host.evals.get(),
        prints: host.prints.into_inner(),
    }
}

/// [`run_root`] of a module extending Naturals with the declarations `decls` and `next` as Next
fn run_with(
    decls: &str,
    next: &str,
    extra: &[(&'static str, &'static str)],
    cfg: &str,
    held: &[&'static str],
) -> Run {
    let root = format!("---- MODULE Root ----\nEXTENDS Naturals\n{decls}\nNext == {next}\n====\n");
    run_root(&root, extra, cfg, held)
}

const BASE: &str = "VARIABLE x, y
Init == x = 0 /\\ y = FALSE
A == x < 2 /\\ x' = x + 1 /\\ y' = y
B(n) == x' = n /\\ y' = y
C == x' = 0 /\\ y' = y
D == x' = 1 /\\ y' = y
Step(i, j, k) == x' = i + j + k /\\ y' = y
K(n) == FALSE
Bad(n) == x' = 0 /\\ y' = y";

fn with_base(more: &str) -> String {
    format!("{BASE}\n{more}")
}

fn actions(next: &str) -> Vec<String> {
    run_with(BASE, next, &[], "", &[]).actions.unwrap()
}

fn fails(next: &str) -> SplitError<String> {
    run_with(BASE, next, &[], "", &[]).actions.unwrap_err()
}

fn strs(xs: &[&str]) -> Vec<String> {
    xs.iter().map(ToString::to_string).collect()
}

#[test]
fn disjunctions_split_left_to_right_at_any_nesting() {
    assert_eq!(
        actions("A \\/ (C \\/ (D \\/ B(4)))"),
        strs(&["A", "C", "D", "B(4)"])
    );
    assert_eq!(
        actions("\\/ A\n        \\/ \\/ C\n           \\/ D\n        \\/ B(4)"),
        strs(&["A", "C", "D", "B(4)"])
    );
    // a disjunction in a definition splits under the names of what it calls
    let run = run_with(&with_base("Sub == C \\/ D"), "A \\/ Sub", &[], "", &[]);
    assert_eq!(run.actions.unwrap(), strs(&["A", "C", "D"]));
}

#[test]
fn labels_and_lets_pass_through() {
    // TLC: `L:: LET y == 7 IN (B(y) \/ B(8))` as a disjunct is two actions named B
    assert_eq!(
        actions("A \\/ L:: LET z == 7 IN (B(z) \\/ B(8))"),
        strs(&["A", "B(7)", "B(8)"])
    );
    // a LET definition is a definition: it names a form its body holds, and passes the split
    // on to a disjunction
    assert_eq!(
        actions("LET Set5 == x' = 5 /\\ y' = y IN Set5 \\/ A"),
        strs(&["Set5", "A"])
    );
    assert_eq!(
        actions("LET Both == C \\/ D IN Both \\/ A"),
        strs(&["C", "D", "A"])
    );
    // a LET operator's parameters take the call's values
    assert_eq!(
        actions("LET Pick(n) == B(n + 1) \\/ B(n + 2) IN Pick(10)"),
        strs(&["B(11)", "B(12)"])
    );
}

#[test]
fn exists_over_constant_domains_splits_first_bound_fastest() {
    // TLC: PrintT in the argument printed <<1, 3, 5>>, <<1, 3, 6>>, <<2, 3, 5>>, ... once
    // each at startup: the first bound name varies fastest, and a nested `\E` splits inside
    // each binding of the outer one
    let run = run_with(
        BASE,
        "\\E i \\in {1, 2}, j \\in {3, 4} : \\E k \\in {5, 6} : Step(i, j, k)",
        &[],
        "",
        &[],
    );
    assert_eq!(
        run.actions.unwrap(),
        strs(&[
            "Step(1, 3, 5) @1,3 @5",
            "Step(1, 3, 6) @1,3 @6",
            "Step(2, 3, 5) @2,3 @5",
            "Step(2, 3, 6) @2,3 @6",
            "Step(1, 4, 5) @1,4 @5",
            "Step(1, 4, 6) @1,4 @6",
            "Step(2, 4, 5) @2,4 @5",
            "Step(2, 4, 6) @2,4 @6",
        ])
    );
    // each argument evaluated once per action, its value bound for the action's lifetime
    assert_eq!(run.evals, 8 * 3);
    // `a, b \in S` reads S once for both names
    assert_eq!(
        actions("\\E a, b \\in {1, 2} : B(a + b)"),
        strs(&["B(2) @1,1", "B(3) @2,1", "B(3) @1,2", "B(4) @2,2"])
    );
    // a tuple binding takes the components
    assert_eq!(
        actions("\\E <<a, b>> \\in {<<1, 2>>, <<3, 4>>} : B(a + b)"),
        strs(&["B(3) @<<1, 2>>", "B(7) @<<3, 4>>"])
    );
    // with no definition inside, each binding is an action of the enclosing name
    assert_eq!(
        actions("\\E i \\in 1..2 : x' = i /\\ y' = y"),
        strs(&["Next @1", "Next @2"])
    );
}

#[test]
fn exists_that_cannot_split_is_one_action() {
    // TLC: `\E i \in {} : Step(i)` and `\E i \in {x} : Step(i)` are each one action named Next
    assert_eq!(
        actions("A \\/ \\E i \\in {} : B(i)"),
        strs(&["A", "Next [empty domain]"])
    );
    assert_eq!(
        actions("\\E i \\in {x} : B(i)"),
        strs(&["Next [exists threw]"])
    );
    // an empty domain among several leaves no binding at all
    assert_eq!(
        actions("\\E i \\in {1}, j \\in {} : B(i)"),
        strs(&["Next [empty domain]"])
    );
    // TLC: `\E b \in {FALSE} : (A \/ b)` drops the A it split off and is one action, as the
    // bound name stood as an action and its cast threw
    assert_eq!(
        actions("A \\/ \\E b \\in {FALSE} : (A \\/ b)"),
        strs(&["A", "Next [exists threw]"])
    );
    // a value of the wrong shape for a tuple binding throws, which the `\E` catches
    assert_eq!(
        actions("\\E <<a, b>> \\in {1} : B(a)"),
        strs(&["Next [exists threw]"])
    );
    // an unbounded `\E` is a form TLC never splits
    assert_eq!(actions("\\E i : B(i)"), strs(&["Next"]));
}

#[test]
fn other_forms_are_one_action_under_the_current_name() {
    // TLC: `IF x = 0 THEN B(9) ELSE B(10)` is one action named Next
    assert_eq!(actions("IF x = 0 THEN B(9) ELSE B(10)"), strs(&["Next"]));
    assert_eq!(
        actions("CASE x = 0 -> B(9) [] OTHER -> B(10)"),
        strs(&["Next"])
    );
    assert_eq!(actions("A /\\ (C \\/ D)"), strs(&["Next"]));
    assert_eq!(actions("\\A i \\in {1} : B(i)"), strs(&["Next"]));
    assert_eq!(actions("[A]_x \\/ TRUE"), strs(&["Next", "TRUE [opaque]"]));
    // inside a definition, the definition names the form, with the call's values
    let run = run_with(
        &with_base("Guarded(n) == IF n = 0 THEN C ELSE D"),
        "Guarded(0) \\/ Guarded(1)",
        &[],
        "",
        &[],
    );
    assert_eq!(run.actions.unwrap(), strs(&["Guarded(0)", "Guarded(1)"]));
}

#[test]
fn predefined_values_name_their_own_actions() {
    for value in ["TRUE", "FALSE", "BOOLEAN", "STRING"] {
        assert_eq!(
            actions(&format!("A \\/ {value}")),
            ["A".to_string(), format!("{value} [opaque]")]
        );
    }
}

#[test]
fn calls_unfold_only_with_constant_arguments() {
    // TLC: `A(x)` is one action named A at the call
    assert_eq!(
        actions("B(5) \\/ B(x) \\/ B(x' + 1)"),
        strs(&["B(5)", "B [state argument 0]", "B [state argument 0]"])
    );
    // TLC: `Bad(1 \div 0)` is one action named Bad at the call
    assert_eq!(
        actions("Bad(1 \\div 0) \\/ Bad(CHOOSE v \\in {} : TRUE)"),
        strs(&["Bad [argument 0 threw]", "Bad [argument 0 threw]"])
    );
    // a LET definition of state level is a state argument, a constant one is not
    assert_eq!(
        actions("LET s == x\n            c == 3\n        IN B(s) \\/ B(c)"),
        strs(&["B [state argument 0]", "B(3)"])
    );
    // a bound name is constant whatever its value
    assert_eq!(
        actions("\\E i \\in {1} : LET j == i + 1 IN B(j)"),
        strs(&["B(2) @1"])
    );
}

#[test]
fn a_call_whose_split_throws_keeps_what_it_split_off() {
    // TLC: `Do2(F(_)) == A \/ F(x)` called as `Do2(K)` lists A, then the whole call named Do2,
    // whose successors are A's again: 7 states generated where A has 2
    let run = run_with(
        &with_base("Do2(F(_)) == A \\/ F(x)"),
        "Do2(K)",
        &[],
        "",
        &[],
    );
    assert_eq!(
        run.actions.unwrap(),
        strs(&["A", "Do2 [body threw, 1 kept]"])
    );
    // TLC: `LET z == 3 IN z` splits to the whole call of z, then fails evaluating it
    assert_eq!(
        actions("A \\/ (LET z == 3 IN z)"),
        strs(&["A", "z [body threw, 0 kept]"])
    );
    // the innermost call around the throw catches it, and the split goes on past it
    let run = run_with(
        &with_base("Do2(F(_)) == A \\/ F(x)\nOuter == C \\/ Do2(K) \\/ D"),
        "Outer",
        &[],
        "",
        &[],
    );
    assert_eq!(
        run.actions.unwrap(),
        strs(&["C", "A", "Do2 [body threw, 1 kept]", "D"])
    );
}

#[test]
fn an_operator_argument_is_never_unfolded() {
    // TLC: `Do3(F(_)) == F(1) \/ F(2)` called as `Do3(K)` is one action named Do3: the
    // parameter holds an operator value, not a definition, so its call throws; with an
    // operator of action level as the argument the call stays whole at once
    let run = run_with(
        &with_base("Do3(F(_)) == F(1) \\/ F(2)"),
        "Do3(K) \\/ Do3(B)",
        &[],
        "",
        &[],
    );
    assert_eq!(
        run.actions.unwrap(),
        strs(&["Do3 [body threw, 0 kept]", "Do3 [state argument 0]"])
    );
}

#[test]
fn cfg_replacement_names_the_replacing_definition() {
    // TLC: with `A <- B`, `A(5)` is an action named B and `A(x)` one named A
    let decls = with_base("E(n) == x' = n + 100 /\\ y' = y");
    let run = run_with(&decls, "E(5) \\/ E(x)", &[], "CONSTANT E <- B\n", &[]);
    assert_eq!(
        run.actions.unwrap(),
        strs(&["B(5)", "E [state argument 0]"])
    );
    // TLC: a declared operator constant replaced by a definition unfolds the same way, but
    // kept whole it is no definition to name the action by: a ClassCastException
    let decls = format!("CONSTANT Op(_)\n{BASE}");
    let run = run_with(&decls, "Op(5)", &[], "CONSTANT Op <- B\n", &[]);
    assert_eq!(run.actions.unwrap(), strs(&["B(5)"]));
    let run = run_with(&decls, "B(1) \\/ Op(x)", &[], "CONSTANT Op <- B\n", &[]);
    assert_eq!(
        run.actions.unwrap_err(),
        SplitError::Throws(Thrown::NotDefinition { name: "Op".into() })
    );
    // a cfg value on a definition is held whole, named by the definition
    let decls = with_base("Never == x' = 9 /\\ y' = y");
    let run = run_with(&decls, "A \\/ Never", &[], "CONSTANT Never = FALSE\n", &[]);
    assert_eq!(run.actions.unwrap(), strs(&["A", "Never [opaque]"]));
}

#[test]
fn a_constant_definition_tlc_computes_at_startup_is_held_whole() {
    // TLC: `Skip == FALSE` is one action named Skip at the call, not split into its body
    let run = run_with(
        &with_base("Skip == FALSE"),
        "A \\/ Skip",
        &[],
        "",
        &["Skip"],
    );
    assert_eq!(run.actions.unwrap(), strs(&["A", "Skip [opaque]"]));
}

const P: &str = "---- MODULE P ----
CONSTANT N
VARIABLE x
MA == x' = 1
MB == x' = 2
MNext == MA \\/ MB
====
";

const PURE: &str = "---- MODULE Pure ----
PA == FALSE
PB(n) == n = 100
PNext(n) == PA \\/ PB(n)
LNext(n) == PA \\/ PB(n)
====
";

#[test]
fn instances_with_substitutions_are_never_split() {
    // TLC: `INSTANCE P` of a module with a constant and a variable makes MNext one action
    let decls = "CONSTANT N\nVARIABLE x\nINSTANCE P\nInit == x = 0";
    let run = run_with(decls, "MNext", &[("P", P)], "CONSTANT N = 1\n", &[]);
    assert_eq!(run.actions.unwrap(), strs(&["MNext [substituted]"]));
    // TLC: so does `J == INSTANCE P` for `J!MNext`
    let decls = "CONSTANT N\nVARIABLE x\nJ == INSTANCE P\nInit == x = 0";
    let run = run_with(decls, "J!MNext", &[("P", P)], "CONSTANT N = 1\n", &[]);
    assert_eq!(run.actions.unwrap(), strs(&["J!MNext [substituted]"]));
}

#[test]
fn instances_without_parameters_split_like_definitions() {
    // TLC: `I == INSTANCE Pure` and `LOCAL INSTANCE Pure` unfold `I!PNext(1)` and `LNext(7)`
    // into PA, which TLC computed at startup, and PB
    let decls = "VARIABLE x\nI == INSTANCE Pure\nLOCAL INSTANCE Pure\nInit == x = 0";
    let run = run_with(
        decls,
        "I!PNext(1) \\/ LNext(7)",
        &[("Pure", PURE)],
        "",
        &["PA"],
    );
    assert_eq!(
        run.actions.unwrap(),
        strs(&["PA [opaque]", "PB(1)", "PA [opaque]", "PB(7)"])
    );
}

#[test]
fn extended_and_local_definitions_split_as_written() {
    let base =
        "---- MODULE Base ----\nVARIABLE x\nBA == x' = 1\nBB == x' = 2\nBNext == BA \\/ BB\n====\n";
    let root = "---- MODULE Root ----\nEXTENDS Base\nInit == x = 0\nLOCAL Hidden == BNext \\/ BA\nNext == Hidden\n====\n";
    let run = run_root(root, &[("Base", base)], "", &[]);
    assert_eq!(run.actions.unwrap(), strs(&["BA", "BB", "BA"]));
}

#[test]
fn throws_no_handler_catches_fail_like_tlc() {
    // TLC: a variable as a disjunct of Next is a ClassCastException at startup
    assert_eq!(
        fails("A \\/ y"),
        SplitError::Throws(Thrown::NotDefinition { name: "y".into() })
    );
    // TLC: "The next state relation is not a boolean expression"
    assert_eq!(fails("B(1) \\/ 3"), SplitError::Throws(Thrown::NotBoolean));
    assert_eq!(fails("\"s\""), SplitError::Throws(Thrown::NotBoolean));
}

#[test]
fn recursion_past_the_split_depth_is_refused() {
    // TLC: overflows its stack, and keeps thousands of copies of A
    let decls = with_base("RECURSIVE Rec(_)\nRec(n) == A \\/ Rec(n + 1)");
    // the refusal names the first call past the bound, here the A in the deepest Rec
    let run = run_with(&decls, "Rec(1)", &[], "", &[]);
    assert_eq!(
        run.actions.unwrap_err(),
        SplitError::Refused(Refusal::TooDeep { name: "A".into() })
    );
    // `D0 == A`, `D1 == D0`, ... down to A: a call at the cap unfolds, the next depth is refused
    let chain = |n: u32| {
        let mut d = with_base("D0 == A");
        for i in 1..n {
            d.push_str(&format!("\nD{i} == D{}", i - 1));
        }
        d
    };
    let top = MAX_SPLIT_DEPTH - 1;
    let run = run_with(&chain(top + 1), &format!("D{top}"), &[], "", &[]);
    assert_eq!(run.actions.unwrap(), strs(&["A"]));
    let run = run_with(&chain(top + 2), &format!("D{}", top + 1), &[], "", &[]);
    assert_eq!(
        run.actions.unwrap_err(),
        SplitError::Refused(Refusal::TooDeep { name: "A".into() })
    );
}

#[test]
fn a_host_refusal_passes_every_handler() {
    // the test evaluator does not compute `\X`, which is no throw TLC would catch
    for next in [
        "Bad({1} \\X {2})",
        "\\E i \\in {1} : Bad({1} \\X {2})",
        "\\E i \\in {1} \\X {2} : A",
    ] {
        let err = fails(next);
        assert!(
            matches!(&err, SplitError::Refused(Refusal::Host(why)) if why.contains("Product")),
            "{next}: {err:?}"
        );
    }
}

#[test]
fn an_unexpanded_let_instance_is_refused() {
    let run = run_with(
        BASE,
        "LET J == INSTANCE Pure IN J!PNext(1)",
        &[("Pure", PURE)],
        "",
        &[],
    );
    assert_eq!(
        run.actions.unwrap_err(),
        SplitError::Refused(Refusal::UnexpandedInstance)
    );
}

#[test]
fn override_resolution_maps_onto_lookup() {
    let root = "---- MODULE Root ----\nEXTENDS Sequences\nVARIABLE x\nX == 1\nY == 2\nV == 3\n\
                T(a) == a\nInit == x = 0\nNext == x' = x\n====\n";
    let spec = load(
        root,
        &[],
        "INIT Init\nNEXT Next\nCONSTANTS\nX <- Y\nV = 1\nT(1) = 2\n",
    );
    let plan = SpecProcessor::plan(spec.sany, &spec.cfg.base, &spec.cfg.scoped_values).unwrap();
    let at = |name| {
        plan.lookup(LookupSite::Occurrence {
            module: "Root",
            name,
        })
    };
    let name = |w| Some(plan.written().get(w).name().to_owned());
    // `X <- Y` binds Y's written body, which the split unfolds in X's place
    assert_eq!(
        Overridden::of(at("X"), name),
        Overridden::Replaced("Y".to_owned())
    );
    // a replacing definition the host cannot unfold is opaque
    assert_eq!(Overridden::of(at("X"), |_| None::<()>), Overridden::Opaque);
    // a value, a table and a Java method are never unfolded
    for opaque in ["V", "T", "Len"] {
        assert_eq!(
            Overridden::of(at(opaque), name),
            Overridden::Opaque,
            "{opaque}"
        );
    }
    for written in ["Y", "x"] {
        assert_eq!(
            Overridden::of(at(written), name),
            Overridden::AsWritten,
            "{written}"
        );
    }
    assert_eq!(
        Written::declared(SymKind::Definition, "X"),
        Written::Definition("X")
    );
    assert_eq!(
        Written::declared(SymKind::Constant, "X"),
        Written::NotDefinition
    );
    assert_eq!(
        Written::declared(SymKind::Variable, "X"),
        Written::NotDefinition
    );
}

#[test]
fn infix_and_prefix_calls_use_the_written_operator() {
    let run = run_with(
        &with_base("a ++ b == x' = a \\/ x' = b"),
        "1 ++ 2",
        &[],
        "",
        &[],
    );
    assert_eq!(run.actions.unwrap(), strs(&["++(1, 2)", "++(1, 2)"]));
    assert_eq!(run.evals, 2);
    let run = run_with(
        "VARIABLE x\nInit == x = 0\nInc == x' = 1\nDec == x' = 0\nA ++ B == A \\/ B",
        "Inc ++ Dec",
        &[],
        "",
        &[],
    );
    assert_eq!(run.actions.unwrap(), strs(&["++ [state argument 0]"]));
    assert_eq!(actions("x < 3"), strs(&["< [opaque]"]));
    assert_eq!(actions("x' = 1"), strs(&["Next"]));
    let root =
        "---- MODULE Root ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == -x\n====\n";
    assert_eq!(
        run_root(root, &[], "", &[]).actions.unwrap(),
        strs(&["-. [opaque]"])
    );
}

#[test]
fn specification_can_start_unnamed_or_substituted() {
    let root = "---- MODULE Root ----\nVARIABLE x\nInit == x = 0\nInc == x' = 1\nNext == x' = 0 \\/ Inc\n====\n";
    let run = run_seed(root, &[], "", &[], |host, next| {
        split(host, Body::Plain(next), &Env::top("Root"), None)
    });
    assert_eq!(run.actions.unwrap(), strs(&["<unnamed>", "Inc"]));
    let run = run_seed(root, &[], "", &[], |host, next| {
        split(host, Body::Substituted(next), &Env::top("Root"), None)
    });
    assert_eq!(run.actions.unwrap(), strs(&["<unnamed> [substituted]"]));
}

#[test]
fn enumeration_advances_before_the_body_and_resets_on_carry() {
    let root = "---- MODULE Root ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nB(p) == x' = 1\nNext == \\E i \\in {j \\in 1..3 : PrintT(j)}, k \\in {10,20} : B(PrintT(i+k))\n====\n";
    let run = run_root(root, &[], "", &[]);
    assert_eq!(run.actions.unwrap().len(), 6);
    assert_eq!(
        run.prints,
        [1, 2, 11, 3, 12, 1, 13, 2, 21, 3, 22, 1, 23].map(V::Int)
    );
}

#[test]
fn wrong_domain_count_is_a_refusal() {
    let root =
        "---- MODULE Root ----\nVARIABLE x\nInit == x = 0\nNext == \\E i \\in {1} : x' = i\n====\n";
    let run = run_seed(root, &[], "", &[], |host, next| {
        host.omit_domain = true;
        split(host, Body::Plain(next), &Env::top("Root"), None)
    });
    assert_eq!(
        run.actions.unwrap_err(),
        SplitError::Refused(Refusal::DomainCount {
            bounds: 1,
            domains: 0
        })
    );
}

#[test]
fn recursive_whole_call_uses_the_enclosing_formals() {
    let decls =
        with_base("RECURSIVE R(_)\nR(n) == (n = 0 /\\ x' = 1) \\/ (\\E i \\in 1..n : R(x))");
    let run = run_with(&decls, "R(1)", &[], "", &[]);
    assert_eq!(
        run.actions.unwrap(),
        strs(&["R(1)", "R(1) @1 [state argument 0]"])
    );
}

#[test]
fn replacement_uses_the_installed_object() {
    let decls = with_base("X(n) == A\nY(n) == C \\/ D");
    let run = run_with(&decls, "X(1)", &[], "CONSTANT X <- Y\n", &[]);
    assert_eq!(run.actions.unwrap(), strs(&["C", "D"]));
    let decls = format!("CONSTANT Flag\n{BASE}\nX == A \\/ C");
    let run = run_with(
        &decls,
        "X",
        &[],
        "CONSTANT Flag = FALSE\nCONSTANT X <- Flag\n",
        &[],
    );
    assert_eq!(run.actions.unwrap(), strs(&["X [opaque]"]));
}

#[test]
fn exponential_disjunctions_stop_before_materializing_every_path() {
    let mut decls = with_base("D0 == x' = 0");
    for i in 0..30 {
        decls.push_str(&format!("\nD{} == D{i} \\/ D{i}", i + 1));
    }
    let run = run_with(&decls, "D30", &[], "", &[]);
    assert_eq!(
        run.actions.unwrap_err(),
        SplitError::Refused(Refusal::WorkLimit {
            limit: Host::MAX_SPLIT_WORK
        })
    );
}
