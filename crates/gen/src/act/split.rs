//! Resolve TLC actions before staging any successor branches

use crate::level::{DeclaredLevels, Level, Levels};
use crate::stage::{Act, ActionMember, Bind, Cx, Env, Gen, V, bind, lookup_scoped};
use crate::startup::{StartupBinding, StartupScope};
use crate::univ::{Fault, R, Value};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use warpspec_sema::actions::{self, ActionHost, Body, Callee, HostError, Lookup, Written};
use warpspec_syntax::lower::{Ast, Bound, Def, strip_hygiene_suffix};

struct Host<'g, 'a> {
    g: &'g Gen<'a>,
    startup: &'g StartupScope<'g>,
    origins: HashMap<&'g str, &'g str>,
    operator_params: RefCell<HashSet<u64>>,
}

#[derive(Clone)]
enum Argument<'a> {
    Value(Value),
    Member(Rc<[ActionMember]>, usize),
    Operator(Bind<'a>, String),
}

impl<'a> Argument<'a> {
    fn binding(&self) -> Bind<'a> {
        match self {
            Self::Value(v) => Bind::Val(V::C(v.clone())),
            Self::Member(..) => unreachable!("domain member used as a call argument"),
            Self::Operator(op, _) => op.clone(),
        }
    }
    fn display(&self) -> String {
        match self {
            Self::Value(Value::Str(s)) => format!("\"{s}\""),
            Self::Value(v) => v.to_string(),
            Self::Member(..) => unreachable!("domain member used as a call argument"),
            Self::Operator(_, n) => format!("<Operator {n}>"),
        }
    }
}

type Result<T> = std::result::Result<T, HostError<String>>;

fn fault(m: Fault) -> HostError<String> {
    if m.is_tlc_error() {
        HostError::Throws(m.to_string())
    } else {
        HostError::Refuses(m.to_string())
    }
}

impl<'a> Host<'_, 'a> {
    fn display(&self, n: &str) -> String {
        let original = if self.g.substituted_copies.contains(n) {
            n
        } else {
            self.origins.get(n).copied().unwrap_or(n)
        };
        strip_hygiene_suffix(original).to_string()
    }
    fn evaluate<T>(&self, eval: impl FnOnce(&Gen<'a>, &mut Cx) -> R<T>) -> Result<T> {
        let g = self.g;
        let reads = g.state_reads.get();
        let mut cx = Cx::default();
        let result = eval(g, &mut cx);
        if cx.always_raises().is_some() {
            return Err(HostError::Throws("action evaluation failed".into()));
        }
        if !cx.checks.is_empty() || !cx.effects.run().is_empty() {
            return Err(HostError::Refuses(
                "runtime checks in a startup expression".into(),
            ));
        }
        if g.state_reads.get() != reads {
            if result.is_ok() {
                return Err(HostError::Refuses(
                    "a startup expression folded after reading state".into(),
                ));
            }
            return Err(HostError::Throws(
                "state read during the action split".into(),
            ));
        }
        let value = result.map_err(fault)?;
        g.promote_unconditional_fn_norms(&cx);
        Ok(value)
    }
    fn value(&self, a: &'a Ast, env: &Env<'a>) -> Result<Value> {
        self.evaluate(|p, cx| {
            let v = p.ev(cx, env, a)?;
            p.const_cv(&v)
                .ok_or_else(|| "a nonconstant value during the action split".into())
        })
    }
}

impl<'a> ActionHost<'a> for Host<'_, 'a> {
    type Env = Env<'a>;
    type Op = String;
    type Value = Argument<'a>;
    type Fault = String;
    type Domain = (Rc<[ActionMember]>, usize);

    fn lookup(&self, _: &'a Ast, n: &'a str, env: &Env<'a>) -> Lookup<'a, Env<'a>, String> {
        let g = self.g;
        let display = self.display(n);
        let body = |name: &str, a: &'a Ast| {
            if crate::stage::instance_role(env, name).map_or_else(
                || g.substituted_copies.contains(name),
                |role| role == warpspec_syntax::lower::InstanceRole::SubstitutedCopy,
            ) {
                Body::Substituted(a)
            } else {
                Body::Plain(a)
            }
        };
        if let Some((b, scope_id)) = lookup_scoped(env, n) {
            if matches!(b, Bind::Op(..)) && self.operator_params.borrow().contains(&scope_id) {
                return Lookup::Opaque(Written::NotDefinition);
            }
            let (params, a, scope) = match b {
                Bind::Lazy(a, scope, from) if from.is_action_scope() => (&[][..], *a, scope),
                Bind::Op(params, _, a, scope) => (*params, *a, scope),
                _ => return Lookup::Opaque(Written::NotDefinition),
            };
            return Lookup::Def(Callee {
                written: Written::Definition(display.clone()),
                def: display,
                params,
                body: body(n, a),
                env: scope.clone(),
            });
        }
        let target = g.resolved(n);
        let written = if g.defs.contains_key(n)
            || matches!(n, "TRUE" | "FALSE" | "STRING" | "BOOLEAN")
            || Levels(g).java(n).is_some() && !g.subst.contains_key(n)
        {
            Written::Definition(display)
        } else {
            Written::NotDefinition
        };
        if g.consts.contains_key(n)
            || g.consts.contains_key(target)
            || g.java_defs.contains(target)
            || g.java_methods.contains_key(n)
            || matches!(
                g.startup_done.borrow().get(target),
                Some(crate::alias::StartupDef::Cached(_))
            )
            || matches!(target, "TRUE" | "FALSE" | "BOOLEAN" | "STRING")
            || Levels(g).java(n).is_some()
        {
            return Lookup::Opaque(written);
        }
        if let Some(d) = g.defs.get(target) {
            // lookup must not repeat a definition's startup effects. Only probe deferred
            // pure values; TLC unfolds definitions whose startup evaluation threw
            let opaque = match self.startup.binding(g, n) {
                StartupBinding::Builtin(_) => true,
                StartupBinding::ConstantDef(_) => {
                    let cached = g.memo.borrow().contains_key(target);
                    cached
                        || !g.startup_done.borrow().contains_key(target)
                            && g.pure_probe(|p| {
                                let mut cx = Cx::default();
                                p.ev(&mut cx, &None, &d.body).is_ok_and(|v| {
                                    cx.checks.is_empty()
                                        && cx.effects.run().is_empty()
                                        && p.const_cv(&v).is_some()
                                })
                            }) == (true, false)
                }
                StartupBinding::SubstitutedDef | StartupBinding::StateDef => false,
            };
            if opaque {
                return Lookup::Opaque(written);
            }
            if matches!(&d.body,Ast::Ident(v) if crate::cfg::is_def_value_name(v)) {
                return Lookup::Opaque(written);
            }
            return Lookup::Def(Callee {
                written,
                def: self.display(target),
                params: &d.params,
                body: body(target, &d.body),
                env: None,
            });
        }
        if g.vars.iter().any(|v| v == n) || g.subst.contains_key(n) {
            Lookup::Opaque(written)
        } else {
            Lookup::BuiltIn
        }
    }
    fn level(&self, a: &'a Ast, env: &Env<'a>) -> Level {
        DeclaredLevels(self.g).sany(a, env)
    }
    fn eval(&mut self, a: &'a Ast, env: &Env<'a>) -> Result<Self::Value> {
        if matches!(a, Ast::Lambda(..) | Ast::Ident(_))
            && let Ok(op @ Bind::Op(params, ..)) = self.g.op_arg(env, a)
            && !params.is_empty()
        {
            let name = match a {
                Ast::Ident(n) => self.display(n),
                _ => "LAMBDA".into(),
            };
            return Ok(Argument::Operator(op, name));
        }
        self.value(a, env).map(Argument::Value)
    }
    fn domains(&mut self, bs: &'a [Bound], env: &Env<'a>) -> Result<Vec<Self::Domain>> {
        let mut out: Vec<Self::Domain> = Vec::new();
        for b in bs {
            let xs = match out.last() {
                Some((xs, _)) if b.shares_set => xs.clone(),
                _ => self.evaluate(|p, cx| p.action_domain(cx, env, b))?.into(),
            };
            out.push((xs, 0));
        }
        Ok(out)
    }
    fn next_member(&mut self, (xs, i): &mut Self::Domain) -> Result<Option<Self::Value>> {
        if *i == xs.len() {
            return Ok(None);
        }
        let v = Argument::Member(xs.clone(), *i);
        *i += 1;
        Ok(Some(v))
    }
    fn reset(&mut self, d: &mut Self::Domain) -> Result<()> {
        d.1 = 0;
        Ok(())
    }
    fn bind(&mut self, env: &Env<'a>, b: &'a Bound, v: Self::Value) -> Result<Env<'a>> {
        let Argument::Member(xs, i) = v else {
            unreachable!()
        };
        self.g
            .bind_action_member(env, b, xs[i].clone())
            .map_err(fault)
    }
    fn bind_let(&self, env: &Env<'a>, ds: &'a [Rc<Def>]) -> Env<'a> {
        self.g.bind_action_let(env, ds)
    }
    fn bind_args(&self, c: &Callee<'a, Env<'a>, String>, args: &[Self::Value]) -> Env<'a> {
        c.params.iter().zip(args).fold(c.env.clone(), |e, (n, x)| {
            let next = bind(&e, n, x.binding());
            if matches!(x, Argument::Operator(..)) {
                self.operator_params
                    .borrow_mut()
                    .insert(lookup_scoped(&next, n).expect("just bound").1);
            }
            next
        })
    }
}

pub(crate) struct Plan<'a> {
    pub(crate) pred: &'a Ast,
    pub(crate) env: Env<'a>,
    pub(crate) act: Act,
}

pub(crate) fn plan<'a>(
    g: &Gen<'a>,
    next: &'a Ast,
    env: &Env<'a>,
    name: Option<&str>,
    startup: &StartupScope,
    modules: &[warpspec_syntax::lower::Module],
) -> color_eyre::Result<Vec<Plan<'a>>> {
    let name = name.map(|n| g.resolved(n).to_string());
    let body = if name
        .as_ref()
        .is_some_and(|n| g.substituted_copies.contains(n))
    {
        Body::Substituted(next)
    } else {
        Body::Plain(next)
    };
    let mut host = Host {
        g,
        startup,
        operator_params: Default::default(),
        origins: modules
            .iter()
            .flat_map(|m| {
                m.origins
                    .iter()
                    .map(|(n, (_, original))| (n.as_str(), original.as_str()))
            })
            .collect(),
    };
    let name = name.map(|n| host.display(&n));
    // Tool.getActions catches evaluation errors without undoing earlier effects
    const FRAME: &str = "Next action split";
    g.builtins
        .enter(crate::const_eval::FrameKind::ActionSplit, FRAME);
    let actions = actions::split(&mut host, body, env, name);
    g.builtins
        .leave(true, FRAME)
        .map_err(|m| color_eyre::eyre::eyre!(m))?;
    g.builtins
        .check_draw_order()
        .map_err(|m| color_eyre::eyre::eyre!(m))?;
    let actions = actions.map_err(|e| match e {
        actions::SplitError::Throws(t) => {
            color_eyre::Report::from(crate::Rejected::ActionSplit(t.message(Clone::clone)))
        }
        actions::SplitError::Refused(r) => {
            color_eyre::eyre::eyre!("splitting Next into TLC actions: {r:?}")
        }
    })?;
    actions
        .into_iter()
        .enumerate()
        .map(|(i, a)| {
            let id = u32::try_from(i)?;
            let mut name = a.name.clone().unwrap_or_else(|| "Next".into());
            if let Some(args) = a.name_args().filter(|xs| !xs.is_empty()) {
                name = format!(
                    "{name}({})",
                    args.iter()
                        .map(Argument::display)
                        .collect::<Vec<_>>()
                        .join(",")
                );
            }
            Ok(Plan {
                pred: a.pred,
                env: a.env,
                act: Act {
                    id,
                    name: Some(name),
                },
            })
        })
        .collect()
}
