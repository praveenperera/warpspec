//! `ALIAS`: each counterexample state printed through the cfg's ALIAS operator, as TLC prints
//! it (`Tool.evalAlias`, `RecordValue.PrintTLCState`)
//!
//! The ALIAS changes no generated code. After a run, `--eval-alias` reads the states of every
//! trace as the TLA+ text the trace printed, binds the variables to those values and the
//! primed variables to the next state's, and folds the ALIAS with the same staged evaluation
//! the model was generated with, so every backend's trace is aliased the same way. TLC's
//! rules follow:
//!
//! - a record prints its fields in place of the variables, in the order the record
//!   constructor that built it writes them, `/\ f = v` per field, or `f = v` for a record of
//!   one field; records nested in it, picked out of one by `.f`, or built by a function
//!   constructor's body keep their constructors' order too
//! - a function on strings prints as a record, and a function constructor over an empty
//!   domain that is no interval as a record without fields
//! - a `_format` field is a Java format string each other field is written through, with the
//!   name as its first argument and the value as its second
//! - an evaluation error, a failed `Assert` and a `CASE` with no true condition included,
//!   prints the state's variables and `_ALIASEvalError` with the message
//! - a value that is no record, `<<>>` included, prints the state's variables
//! - an ALIAS of constant level, or one the cfg gives a value, prints the state's variables
//!   and an `_ALIASEvalError` saying so; one the cfg substitutes is evaluated whatever its
//!   level, as TLC does
//!
//! What the stager cannot fold, or a `_format` Java rejects, is no TLC trace: such a state
//! prints its variables, and the check reports why

use crate::univ::Staged;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use serde_json::{Map, Value as JsonValue, json};
use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_syntax::lower::{Ast, Bound, Def};
use warpspec_syntax::resolved::Level;
use warpspec_trace::Val;

use crate::layout::value;
use crate::stage::{
    Bind, Cx, Env, Gen, Kind, LazyFrom, NextLevel, SetX, StepLevels, V, lookup, lookup_scoped,
};
use crate::univ::{Lazy, R, Value, eval_error};

/// The ALIAS's error where a check TLC raises fails evaluating it
const ALIAS_CHECK_FAILS: &str =
    "evaluating the ALIAS fails here: an Assert is FALSE, or a CASE has no true condition";

/// Why the ALIAS is refused where a check of it is not constant
const ALIAS_BEYOND: &str =
    "its value depends on more than the state's variables and their successors";

/// The levels of a trace step's state and of the state it steps to, as TLC numbers the
/// states it prints: the next state of a trace's last state is the state itself
#[derive(Clone, Copy, Debug)]
pub struct StepLevel {
    pub cur: i64,
    pub next: i64,
}

/// The field TLC reads a format string from
const FORMAT: &str = "_format";

/// The field TLC reports an error evaluating the ALIAS in
const EVAL_ERROR_FIELD: &str = "_ALIASEvalError";

/// How deep `Alias::shaped` and `hint` follow constructors, definitions and calls before they
/// take the rest as a value, whose records then print with sorted fields
const MAX_SHAPE_DEPTH: u32 = 64;

/// The widest a `_format` pads a field; Java pads up to 2^31 - 1 characters, which is no
/// trace anyone reads
const MAX_PAD: usize = 1 << 16;

/// The cfg's ALIAS, checked to name an operator TLC can evaluate on a state
pub struct Alias<'a> {
    name: String,
    /// The definition evaluated, through the cfg's substitutions; None when the cfg gives the
    /// name a value (constant) or the operator is not defined in the spec
    def: Option<&'a Def>,
    /// When the ALIAS name is not defined in the spec, TLC still runs the check and reports
    /// this error in `_ALIASEvalError` on each state if a trace is printed
    undefined: Option<String>,
    level: Level,
}

/// What one state aliases to
#[derive(Debug, PartialEq)]
pub enum Aliased {
    /// All fields in TLC order, including the optional display format
    Fields { fields: Vec<(String, Val)> },
    /// TLC's evaluation error, which prints the state's variables and the message
    EvalError(String),
    /// A value that is no record, which prints the state's variables
    NotRecord(Value),
    /// A state the stager cannot fold the ALIAS on, which TLC would evaluate, or whose
    /// `_format` cannot print it; it prints the state's variables, and the check reports why
    Refused(String),
}

/// The record field order a constructor writes into a value built from it without
/// evaluating which arm of an `IF` it takes, as a function constructor's body gives each of
/// the function's values
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Hint {
    /// A record constructor's fields, in the order written
    Rec(Vec<(String, Hint)>),
    /// A tuple constructor's items
    Tup(Vec<Hint>),
    /// A function constructor's values, each built by its body
    Elems(Box<Hint>),
    /// Nothing known: records keep the sorted fields TLC normalizes them to
    None,
}

impl Hint {
    /// The hint for field `f` of a value this hint describes
    fn field(&self, f: &str) -> Hint {
        match self {
            Hint::Rec(hs) => hs
                .iter()
                .find(|(n, _)| n == f)
                .map_or(Hint::None, |(_, h)| h.clone()),
            Hint::Elems(h) => (**h).clone(),
            _ => Hint::None,
        }
    }
}

/// `v` with each record `h` describes in its constructor's field order
fn order(v: Val, h: &Hint) -> Val {
    match (v, h) {
        (Val::Rec(mut fs), Hint::Rec(hs))
            if fs.len() == hs.len() && hs.iter().all(|(n, _)| fs.iter().any(|(m, _)| m == n)) =>
        {
            Val::Rec(
                hs.iter()
                    .map(|(n, h)| {
                        let i = fs.iter().position(|(m, _)| m == n).expect("a field");
                        let (n, v) = fs.swap_remove(i);
                        (n, order(v, h))
                    })
                    .collect(),
            )
        }
        (Val::Seq(xs), Hint::Tup(hs)) if xs.len() == hs.len() => {
            Val::Seq(xs.into_iter().zip(hs).map(|(x, h)| order(x, h)).collect())
        }
        (Val::Rec(fs), Hint::Elems(h)) => {
            Val::Rec(fs.into_iter().map(|(n, v)| (n, order(v, h))).collect())
        }
        (Val::Seq(xs), Hint::Elems(h)) => Val::Seq(xs.into_iter().map(|x| order(x, h)).collect()),
        (Val::Fun(kv), Hint::Elems(h)) => {
            Val::Fun(kv.into_iter().map(|(k, v)| (k, order(v, h))).collect())
        }
        (v, _) => v,
    }
}

/// A value with the field order of the record constructors that built it, which TLC prints,
/// where a [`Value`]'s record fields are sorted
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum Shaped {
    /// A record constructor's fields, in the order written
    Rec(Vec<(String, Shaped)>),
    /// A tuple constructor's items
    Tup(Vec<Shaped>),
    /// Any other value, with what is known of its records' order
    Val {
        value: Value,
        hint: Hint,
        /// Built by a function constructor over a domain that is no interval, which TLC
        /// holds as a function even when the domain is empty, where `<<>>` and a function
        /// on `1..0` are tuples
        fun: bool,
    },
}

impl Shaped {
    fn plain(value: Value) -> Self {
        Shaped::Val {
            value,
            hint: Hint::None,
            fun: false,
        }
    }

    fn to_hint(&self) -> Hint {
        match self {
            Shaped::Rec(fs) => {
                Hint::Rec(fs.iter().map(|(n, v)| (n.clone(), v.to_hint())).collect())
            }
            Shaped::Tup(xs) => Hint::Tup(xs.iter().map(Shaped::to_hint).collect()),
            Shaped::Val { hint, .. } => hint.clone(),
        }
    }

    fn cv(&self, order: &crate::stage::TlcOrder) -> Value {
        match self {
            Shaped::Rec(fs) => {
                order.record(fs.iter().map(|(n, v)| (n.clone(), v.cv(order))).collect())
            }
            Shaped::Tup(xs) => Value::tuple_entries(xs.iter().map(|s| s.cv(order)).collect()),
            Shaped::Val { value, .. } => value.clone(),
        }
    }

    fn val(&self) -> Val {
        match self {
            Shaped::Rec(fs) => Val::Rec(fs.iter().map(|(n, v)| (n.clone(), v.val())).collect()),
            Shaped::Tup(xs) => Val::Seq(xs.iter().map(Shaped::val).collect()),
            Shaped::Val { value: c, hint, .. } => order(value(c), hint),
        }
    }

    /// The fields TLC prints the value as, None when it is no record
    fn fields(self) -> Option<Vec<(String, Val)>> {
        match self {
            Shaped::Rec(fs) => Some(fs.into_iter().map(|(n, v)| (n, v.val())).collect()),
            Shaped::Tup(_) => None,
            Shaped::Val {
                value: Value::Seq(xs, _),
                fun: true,
                ..
            } if xs.is_empty() => Some(Vec::new()),
            v @ Shaped::Val {
                value: Value::Rec(_, _) | Value::Fun(_, _),
                ..
            } => match v.val() {
                Val::Rec(fs) => Some(fs),
                // a function on strings that are no names prints as pairs, but is a record
                Val::Fun(kv) => kv
                    .into_iter()
                    .map(|(k, v)| match k {
                        Val::Str(n) => Some((n, v)),
                        _ => None,
                    })
                    .collect(),
                _ => None,
            },
            Shaped::Val { .. } => None,
        }
    }

    /// Field `f` of this value, if it is a record that has it
    fn field(&self, f: &str) -> Option<Shaped> {
        match self {
            Shaped::Rec(fs) => fs.iter().find(|(n, _)| n == f).map(|(_, v)| v.clone()),
            Shaped::Val { value, hint, .. } => value.field_of(f).map(|v| Shaped::Val {
                value: v,
                hint: hint.field(f),
                fun: false,
            }),
            Shaped::Tup(_) => None,
        }
    }
}

impl<'a> Alias<'a> {
    /// The ALIAS `name`, through the cfg's substitutions (`Original <- Replacement`) and
    /// values (`A = 7`), refused unless it names an operator without parameters whose level
    /// is below temporal; `levels` gives SANY's level of each definition in scope
    pub fn new(g: &Gen<'a>, name: &str, levels: &HashMap<String, Level>) -> R<Self> {
        // the cfg's value for the name is a constant, whatever the spec defines it as
        if g.consts.contains_key(name) {
            return Ok(Self {
                name: name.to_string(),
                def: None,
                undefined: None,
                level: Level::Constant,
            });
        }
        let mut op = name;
        let mut seen = vec![name];
        while let Some(r) = g.subst.get(op).filter(|r| *r != op) {
            if seen.contains(&r.as_str()) {
                return Err(format!(
                    "ALIAS {name}: the cfg's substitutions {} loop",
                    seen.join(" <- ")
                )
                .into());
            }
            seen.push(r);
            op = r;
        }
        let named = if op == name {
            name.to_string()
        } else {
            format!("{name} (substituted by {op})")
        };
        let Some(&def) = g.defs.get(op) else {
            return Ok(Self {
                name: name.to_string(),
                def: None,
                undefined: Some(op.to_string()),
                level: Level::State,
            });
        };
        if !def.params.is_empty() {
            return Err(
                format!("ALIAS {named}: {op} takes parameters, and an ALIAS must not").into(),
            );
        }
        if levels.get(op) == Some(&Level::Temporal) {
            return Err(format!(
                "ALIAS {named}: {op} is a temporal formula, which TLC cannot evaluate on a state"
            )
            .into());
        }
        // TLC tells a constant ALIAS by the level of the definition the cfg names, and one it
        // substitutes is evaluated whatever its level
        let level = match op == name {
            true => levels.get(name).copied().unwrap_or(Level::State),
            false => Level::State,
        };
        Ok(Self {
            name: name.to_string(),
            def: Some(def),
            undefined: None,
            level,
        })
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    /// The ALIAS on the step from `cur` to `next` (the state itself for a trace's last
    /// state), at `levels`, the places of the two in their behavior, which `TLCGet("level")`
    /// and `TLCGet("level")'` read; an error is something the stager cannot fold, which TLC
    /// would evaluate
    pub fn eval(
        &self,
        g: &Gen<'a>,
        cur: &BTreeMap<String, Value>,
        next: &BTreeMap<String, Value>,
        levels: StepLevel,
    ) -> R<Aliased> {
        if let Some(op) = &self.undefined {
            return Ok(Aliased::EvalError(format!(
                "The alias {op} specified in the configuration file\nis not defined in the specification."
            )));
        }
        let (Some(def), false) = (self.def, self.level == Level::Constant) else {
            return Ok(Aliased::EvalError(format!(
                "The alias {} cannot be a constant.",
                self.name
            )));
        };
        // each variable read as the model read it (`Gen::read_printed`); the ALIAS refuses
        // where it reads one whose places the model's reps do not follow
        let cur = g.read_printed_state(cur);
        let next = g.read_printed_state(next);
        // the unprimed variables read `over`, as B's do in `A \cdot B`, and the primed ones
        // read the successor's values as assigned
        let mut cx = Cx {
            over: Some(Rc::new(cur)),
            assigns: next.vals,
            unreadable_next: Rc::new(next.unreadable),
            level: Some(levels.cur),
            step_levels: StepLevels {
                now: 0,
                next: NextLevel::Past(levels.next - levels.cur),
            },
            ..Default::default()
        };
        let v = shaped(g, &mut cx, &None, &def.body, 0, false);
        // a check that stops the evaluation comes before the value or later error the staging
        // went on to
        match first_stop(&cx.checks) {
            Some(FirstStop::Raises(_)) => return Ok(Aliased::EvalError(ALIAS_CHECK_FAILS.into())),
            Some(FirstStop::Unsure(_)) => return Err(self.refusal(ALIAS_BEYOND).into()),
            Some(FirstStop::Placeholder(c)) => {
                return Err(self.refusal(&format!(
                    "the model stops on its own limit evaluating it, past which TLC's value is unknown: {c}"
                )).into());
            }
            None => {}
        }
        let v = match v {
            Ok(v) => v,
            Err(m) => {
                return match crate::univ::eval_message(&m) {
                    Some(m) => Ok(Aliased::EvalError(m.to_string())),
                    None => Err(self.refusal(m.message()).into()),
                };
            }
        };
        if let Some(f) = cx.failed.take() {
            return Ok(Aliased::EvalError(f.message().to_owned()));
        }
        // over constants each check the stager raised is a constant too: one that fails is an
        // error TLC raises on this state, such as a failed Assert under ENABLED
        for (code, kind) in &cx.checks {
            match (const_bool(code.code()), kind) {
                (Some(true), _) => {}
                (Some(false), Kind::Error(_) | Kind::Assert) => {
                    return Ok(Aliased::EvalError(ALIAS_CHECK_FAILS.into()));
                }
                _ => return Err(self.refusal(ALIAS_BEYOND).into()),
            }
        }
        let Some(fields) = v.clone().fields() else {
            return Ok(Aliased::NotRecord(v.cv(&g.order)));
        };
        Ok(Aliased::Fields { fields })
    }

    /// The ALIAS on one step as `--eval-alias` reports it: what it aliased to (`kind`), the
    /// state's text and its JSON `tla` and `vars`, and for a state printed through its
    /// variables why
    pub fn step(
        &self,
        g: &Gen<'a>,
        cur: &BTreeMap<String, Value>,
        next: &BTreeMap<String, Value>,
        levels: StepLevel,
        state: &[(String, Value)],
    ) -> JsonValue {
        let aliased = self
            .eval(g, cur, next, levels)
            .unwrap_or_else(|m| Aliased::Refused(m.message().to_owned()));
        let (aliased, p) = match print(&aliased, state) {
            Ok(p) => (aliased, p),
            Err(m) => {
                let refused = Aliased::Refused(format!("ALIAS {}: {}", self.name, m.message()));
                let p = print(&refused, state).expect("a state's variables print");
                (refused, p)
            }
        };
        let mut out = json!({"text": p.text, "tla": p.tla, "vars": p.vars});
        match aliased {
            Aliased::Fields { .. } => out["kind"] = "fields".into(),
            Aliased::EvalError(m) => {
                out["kind"] = "eval_error".into();
                out["message"] = m.into();
            }
            Aliased::NotRecord(v) => {
                out["kind"] = "not_record".into();
                out["value"] = value(&v).to_tla().into();
            }
            Aliased::Refused(m) => {
                out["kind"] = "refused".into();
                out["message"] = m.into();
            }
        }
        out
    }

    fn refusal(&self, why: &str) -> String {
        format!(
            "ALIAS {} cannot be evaluated: {why}; rewrite the ALIAS, or remove it from the cfg to print the state's variables",
            self.name
        )
    }
}

/// What the startup pass did with one `startup` definition it evaluated
#[derive(Debug, Clone)]
pub(crate) enum StartupDef {
    /// Its value, cached as TLC caches a constant definition, with its record field order
    Cached(Shaped),
    /// A register operation needs the checker, so TLC retries the body at each use
    Retry,
    /// Its evaluation failed or was not constant, so TLC computes it again at each use
    Lazy,
}

/// Evaluates the body selected by this startup slot and records its outcome in
/// [`Gen::startup_done`]. Direct references reuse that result, but replacement slots
/// evaluate the target body even when it already has a value
pub(crate) fn eval_one_startup(g: &Gen<'_>, n: &str, slot: DefinitionSlot) -> Option<R<Shaped>> {
    if (slot == DefinitionSlot::Own
        && (g.memo.borrow().contains_key(n) || g.startup_done.borrow().contains_key(n)))
        || g.subst.contains_key(n)
        || g.consts.contains_key(n)
        || g.vars.iter().any(|v| v == n)
    {
        return None;
    }
    let d = g.defs.get(n).copied()?;
    if !d.params.is_empty() {
        return None;
    }
    let mut cx = Cx::default();
    let before = g.state_reads.get();
    let raised = (cx.raised, cx.unlogged);
    let pending = g.startup_pending.borrow().contains(n);
    let frame = g.builtins.enter_definition(n, pending);
    let v = g.nested(n, || shaped(g, &mut cx, &None, &d.body, 0, true));
    if v.is_ok() {
        g.promote_unconditional_fn_norms(&cx);
    }
    let constant = v.is_ok()
        && g.state_reads.get() == before
        && (cx.raised, cx.unlogged) == raised
        && cx.checks.is_empty();
    let outcome = g.builtins.leave(constant, &frame);
    // the caller reads this value, but the definition still needs its own startup turn
    if pending {
        return Some(outcome.and(v));
    }
    let done = match (outcome, &v) {
        (Ok(crate::const_eval::Leave::Memoize), Ok(s)) => {
            g.memo.borrow_mut().insert(n.to_string(), s.cv(&g.order));
            StartupDef::Cached(s.clone())
        }
        (Ok(crate::const_eval::Leave::Retry), _) => StartupDef::Retry,
        _ => StartupDef::Lazy,
    };
    g.startup_done.borrow_mut().insert(n.to_string(), done);
    Some(v)
}

/// `e`'s value, following the record and tuple constructors, IF and CASE arms, LETs,
/// definitions, calls and field selections TLC builds it through, so each record keeps
/// the field order its constructor writes; anything else is staged as a value
fn shaped<'a>(
    g: &Gen<'a>,
    cx: &mut Cx,
    env: &Env<'a>,
    e: &'a Ast,
    depth: u32,
    in_startup: bool,
) -> R<Shaped> {
    // `e`'s value, reusing the values `known` holds for the parts this call has already
    // evaluated, so an effectful condition or argument runs once
    let leaf_after = |cx: &mut Cx, known: Vec<(&'a Ast, V)>| -> R<Value> {
        fold(&g.order, g.with_known(known, || g.ev(cx, env, e))?).ok_or_else(|| {
            "its value depends on more than the state's variables and their successors".into()
        })
    };
    let leaf = |cx: &mut Cx| leaf_after(cx, Vec::new());
    if depth > MAX_SHAPE_DEPTH {
        return leaf(cx).map(Shaped::plain);
    }
    let d = depth + 1;
    match e {
        Ast::Record(fs) => {
            let mut out = Vec::new();
            for (n, x) in fs {
                crate::univ::Record::check_name(n)?;
                out.push((n.clone(), shaped(g, cx, env, x, d, in_startup)?));
            }
            Ok(Shaped::Rec(out))
        }
        Ast::Tuple(xs) => {
            let mut out = Vec::new();
            for x in xs {
                out.push(shaped(g, cx, env, x, d, in_startup)?);
            }
            Ok(Shaped::Tup(out))
        }
        Ast::FuncCons(bounds, body) => Ok(Shaped::Val {
            value: leaf(cx)?,
            hint: Hint::Elems(Box::new(hint(g, env, body, d))),
            fun: matches!(&bounds[..], [b] if !is_interval(g, env, b, d)),
        }),
        Ast::Field(r, _) if g.is_io_env(env, r) => leaf(cx).map(Shaped::plain),
        Ast::Field(r, f) => {
            let rec = shaped(g, cx, env, r, d, in_startup)?;
            match rec.field(f) {
                Some(v) => Ok(v),
                // TLC's error for a field the value lacks
                None => leaf_after(cx, vec![(&**r, V::C(rec.cv(&g.order)))]).map(Shaped::plain),
            }
        }
        Ast::If(c, a, b) => match g.ev(cx, env, c)? {
            V::C(Value::Bool(true)) => shaped(g, cx, env, a, d, in_startup),
            V::C(Value::Bool(false)) => shaped(g, cx, env, b, d, in_startup),
            cv => leaf_after(cx, vec![(&**c, cv)]).map(Shaped::plain),
        },
        // TLC takes the first arm whose condition holds
        Ast::Case(arms, other) => {
            let mut known = Vec::new();
            for (c, x) in arms {
                match g.ev(cx, env, c)? {
                    V::C(Value::Bool(true)) => return shaped(g, cx, env, x, d, in_startup),
                    V::C(Value::Bool(false)) => known.push((c, V::C(Value::Bool(false)))),
                    cv => {
                        known.push((c, cv));
                        return leaf_after(cx, known).map(Shaped::plain);
                    }
                }
            }
            match other {
                Some(o) => shaped(g, cx, env, o, d, in_startup),
                None => Err(eval_error(
                    "Attempted to evaluate a CASE with no conditions true.".into(),
                )),
            }
        }
        Ast::Let(defs, body) => {
            let env2 = g.bind_let(env, defs);
            shaped(g, cx, &env2, body, d, in_startup)
        }
        Ast::Ident(n) => match lookup_scoped(env, n) {
            Some((Bind::Lazy(a, e2, from), scope)) => {
                let (a, e2, expr) = (*a, e2.clone(), from.caches_expression());
                if !expr {
                    return shaped(g, cx, &e2, a, d, in_startup);
                }
                // TLC's evalAppl caches an argument's value at its first read in that call
                let key = (a as *const Ast as usize, scope);
                if let Some(s) = cx.shaped_args.as_ref().and_then(|m| m.get(&key)) {
                    return Ok(s.clone());
                }
                let s = shaped(g, cx, &e2, a, d, in_startup)?;
                Rc::make_mut(cx.shaped_args.get_or_insert_default()).insert(key, s.clone());
                Ok(s)
            }
            Some(_) => leaf(cx).map(Shaped::plain),
            // a replacement reruns only its own body, not the definitions it reads
            None if g.startup.iter().any(|s| s == n) => {
                let first = if in_startup {
                    eval_one_startup(g, n, DefinitionSlot::Own)
                } else {
                    None
                };
                let done = g.startup_done.borrow().get(n).cloned();
                match (done, first) {
                    (None, Some(result)) => result,
                    (Some(StartupDef::Cached(s)), _) => {
                        g.builtins.read_def(n);
                        Ok(s)
                    }
                    (_, Some(Err(m))) => Err(m),
                    // computed at its use, as TLC computes a definition it could not cache;
                    // one just evaluated without caching raised checks this use must raise too
                    _ => leaf(cx).map(Shaped::plain),
                }
            }
            None => match global_body(g, n) {
                Some(body) => shaped(g, cx, &None, body, d, in_startup),
                None => leaf(cx).map(Shaped::plain),
            },
        },
        // TLC's own message, where the stager raises a check
        Ast::Apply(n, args) if n == "Assert" && args.len() == 2 && lookup(env, n).is_none() => {
            match g.ev(cx, env, &args[0])? {
                V::C(Value::Bool(false)) => {
                    let out = fold(&g.order, g.ev(cx, env, &args[1])?)
                        .map_or_else(String::new, |m| value(&m).to_tla());
                    Err(eval_error(format!(
                        "The first argument of Assert evaluated to FALSE; the second argument was:\n{out}"
                    )))
                }
                // the Assert holds, or the stager raises its check, from the value just
                // computed rather than by running the argument's prints and writes again
                c => leaf_after(cx, vec![(&args[0], c)]).map(Shaped::plain),
            }
        }
        // a recursive operator is staged as a value, as the stager calls it by value; the
        // arguments of a call in an expression are evaluated once, as TLC caches a LazyValue
        Ast::Apply(n, args) if !g.is_recursive_name(env, n) => {
            match g.user_call_from(env, n, args, LazyFrom::Expr)? {
                Some((body, e2)) => shaped(g, cx, &e2, body, d, in_startup),
                None => leaf(cx).map(Shaped::plain),
            }
        }
        _ => leaf(cx).map(Shaped::plain),
    }
}

/// The record field order `e` writes into each value it builds, read from its syntax
/// alone: through LETs, definitions, calls and field selections, and through an IF or CASE
/// only when every arm writes the same order
fn hint<'a>(g: &Gen<'a>, env: &Env<'a>, e: &'a Ast, depth: u32) -> Hint {
    if depth > MAX_SHAPE_DEPTH {
        return Hint::None;
    }
    let d = depth + 1;
    let same = |hs: Vec<Hint>| match &hs[..] {
        [first, rest @ ..] if rest.iter().all(|h| h == first) => first.clone(),
        _ => Hint::None,
    };
    match e {
        Ast::Record(fs) => Hint::Rec(
            fs.iter()
                .map(|(n, x)| (n.clone(), hint(g, env, x, d)))
                .collect(),
        ),
        Ast::Tuple(xs) => Hint::Tup(xs.iter().map(|x| hint(g, env, x, d)).collect()),
        Ast::FuncCons(_, body) => Hint::Elems(Box::new(hint(g, env, body, d))),
        Ast::Field(r, f) => hint(g, env, r, d).field(f),
        Ast::If(_, a, b) => same(vec![hint(g, env, a, d), hint(g, env, b, d)]),
        Ast::Case(arms, other) => same(
            arms.iter()
                .map(|(_, x)| x)
                .chain(other.as_deref())
                .map(|x| hint(g, env, x, d))
                .collect(),
        ),
        Ast::Let(defs, body) => hint(g, &g.bind_let(env, defs), body, d),
        Ast::Ident(n) => match lookup(env, n) {
            Some(Bind::Lazy(a, e2, _)) => hint(g, e2, a, d),
            Some(_) => Hint::None,
            None if g.startup.iter().any(|s| s == n) => match g.startup_done.borrow().get(n) {
                Some(StartupDef::Cached(s)) => s.to_hint(),
                _ => Hint::None,
            },
            None => global_body(g, n).map_or(Hint::None, |b| hint(g, &None, b, d)),
        },
        Ast::Apply(n, args) if !g.is_recursive_name(env, n) => match g.user_call(env, n, args) {
            Ok(Some((body, e2))) => hint(g, &e2, body, d),
            _ => Hint::None,
        },
        _ => Hint::None,
    }
}

/// Whether bound `b` ranges over an interval `a..b`, written so or named by a definition,
/// which TLC holds as a sequence's domain
fn is_interval<'a>(g: &Gen<'a>, env: &Env<'a>, b: &'a Bound, depth: u32) -> bool {
    fn walk<'a>(g: &Gen<'a>, env: &Env<'a>, e: &'a Ast, depth: u32) -> bool {
        match e {
            _ if depth > MAX_SHAPE_DEPTH => false,
            Ast::Bin("..", ..) => true,
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2, _)) => walk(g, e2, a, depth + 1),
                Some(_) => false,
                None => global_body(g, n).is_some_and(|b| walk(g, &None, b, depth + 1)),
            },
            _ => false,
        }
    }
    !b.tuple && walk(g, env, &b.set, depth)
}

/// What stops an evaluation over a known state first, in evaluation order: the staging goes
/// on past a failed check, so the value or later error it reaches is not TLC's
pub enum FirstStop<'c> {
    /// A check of this kind raising TLC's error fails
    Raises(Kind),
    /// A check raising TLC's error is not constant, so whether TLC raises it is unknown
    Unsure(&'c crate::stage::Cond),
    /// The model stops on its own limit where the staging went on with a placeholder
    /// (`Kind::early_overflow`), such as a membership test in a set whose TLC form the
    /// generator does not know: what TLC evaluates past it is unknown
    Placeholder(&'c crate::stage::Cond),
}

/// The first check in `checks` that stops an evaluation over a known state, if any
pub fn first_stop(checks: &[(crate::stage::Cond, Kind)]) -> Option<FirstStop<'_>> {
    let (c, k) = checks
        .iter()
        .find(|(c, k)| (k.raises() || k.early_overflow()) && const_bool(c.code()) != Some(true))?;
    Some(if k.early_overflow() {
        FirstStop::Placeholder(c)
    } else if const_bool(c.code()).is_none() {
        FirstStop::Unsure(c)
    } else {
        FirstStop::Raises(*k)
    })
}

/// The value of a check's condition the stager wrote over constants: `true` and `false`
/// joined by `!`, `&`, `|`, `&&`, `||` and parentheses; None for anything that reads the
/// state at run time
pub fn const_bool(code: &str) -> Option<bool> {
    fn or(t: &mut &str) -> Option<bool> {
        let mut v = and(t)?;
        loop {
            *t = t.trim_start();
            match t.strip_prefix("||").or_else(|| t.strip_prefix('|')) {
                Some(rest) => {
                    *t = rest;
                    let w = and(t)?;
                    v = v || w;
                }
                None => return Some(v),
            }
        }
    }
    fn and(t: &mut &str) -> Option<bool> {
        let mut v = not(t)?;
        loop {
            *t = t.trim_start();
            match t.strip_prefix("&&").or_else(|| t.strip_prefix('&')) {
                Some(rest) => {
                    *t = rest;
                    let w = not(t)?;
                    v = v && w;
                }
                None => return Some(v),
            }
        }
    }
    fn not(t: &mut &str) -> Option<bool> {
        *t = t.trim_start();
        if let Some(rest) = t.strip_prefix('!') {
            *t = rest;
            return not(t).map(|v| !v);
        }
        if let Some(rest) = t.strip_prefix('(') {
            *t = rest;
            let v = or(t)?;
            *t = t.trim_start().strip_prefix(')')?;
            return Some(v);
        }
        for (word, v) in [("true", true), ("false", false)] {
            if let Some(rest) = t.strip_prefix(word)
                && !rest.starts_with(|c: char| c.is_alphanumeric() || c == '_')
            {
                *t = rest;
                return Some(v);
            }
        }
        None
    }
    let mut t = code;
    let v = or(&mut t)?;
    t.trim().is_empty().then_some(v)
}

/// The body of the module-level definition without parameters `n` names, through the cfg's
/// substitutions, as the stager reads a name no LET or parameter binds; None for a variable,
/// a constant the cfg gives a value, or anything else
fn global_body<'a>(g: &Gen<'a>, n: &str) -> Option<&'a Ast> {
    let mut n = n;
    for _ in 0..=g.subst.len() {
        if g.vars.iter().any(|v| v == n) || g.consts.contains_key(n) {
            return None;
        }
        match g.subst.get(n) {
            Some(r) if r != n => n = r,
            _ => {
                let d = g.defs.get(n).filter(|d| d.params.is_empty())?;
                return Some(&d.body);
            }
        }
    }
    None
}

/// `v` as a constant, when every part of it is one
pub fn fold(order: &crate::stage::TlcOrder, v: V) -> Option<Value> {
    Some(match v {
        V::C(c) => c,
        V::Rec(fs) => order
            .try_record(
                fs.into_iter()
                    .map(|(k, v)| Some((k, fold(order, v)?)))
                    .collect::<Option<_>>()?,
            )
            .ok()?,
        V::Fun(kv) => order.tracker.fold_graph(
            &kv,
            kv.iter()
                .cloned()
                .map(|(k, v)| Some((k, fold(order, v)?)))
                .collect::<Option<_>>()?,
        ),
        V::Tup(xs) => Value::tuple_entries(
            xs.into_iter()
                .map(|v| fold(order, v))
                .collect::<Option<_>>()?,
        ),
        V::Elems(xs) => order.tracker.stage_set(
            xs.into_iter()
                .map(|v| fold(order, v))
                .collect::<Option<_>>()?,
        ),
        V::Map { keys, repr, .. } if keys.is_empty() => repr.empty_value()?,
        // a set read from a state variable is its members, as the trace prints it
        V::X(sx) => match *sx {
            SetX::Tagged { set, .. } => fold(order, *set)?,
            _ => return None,
        },
        _ => return None,
    })
}

/// One state as TLC prints it through the ALIAS, and as the trace's JSON `tla` and `vars`
pub struct Printed {
    pub text: String,
    pub tla: JsonValue,
    pub vars: JsonValue,
}

/// `a` printed as TLC prints it, `state` being the state's variables in declaration order.
/// The text is what TLC prints before the newline that ends a state: a line per field, or
/// whatever a `_format` writes; a `_format` that is no string, or that Java rejects, is an
/// error
pub fn print(a: &Aliased, state: &[(String, Value)]) -> R<Printed> {
    let raw =
        || -> Vec<(String, Val)> { state.iter().map(|(n, v)| (n.clone(), value(v))).collect() };
    let (fields, format) = match a {
        Aliased::Fields { fields } => {
            let format = fields.iter().find(|(n, _)| n == FORMAT).map(|(_, v)| v);
            (fields.clone(), format)
        }
        Aliased::EvalError(m) => {
            let mut fs = raw();
            fs.push((EVAL_ERROR_FIELD.to_string(), Val::Str(m.clone())));
            (fs, None)
        }
        Aliased::NotRecord(_) | Aliased::Refused(_) => (raw(), None),
    };
    let format = match format {
        None => None,
        Some(Val::Str(f)) => Some(f.as_str()),
        Some(v) => {
            return Err(format!(
                "its {FORMAT} field is {}, where TLC needs a string",
                v.to_tla()
            )
            .into());
        }
    };
    let shown: Vec<(&str, String)> = fields
        .iter()
        .filter(|(n, _)| format.is_none() || n != FORMAT)
        .map(|(n, v)| (n.as_str(), v.to_tla()))
        .collect();
    let mut text = String::new();
    for (n, v) in &shown {
        match format {
            Some(f) => text.push_str(&java_format(f, n, v)?),
            None if shown.len() == 1 => text.push_str(&format!("{n} = {v}\n")),
            None => text.push_str(&format!("/\\ {n} = {v}\n")),
        }
    }
    let object = |f: &dyn Fn(&Val) -> JsonValue| {
        JsonValue::Object(
            fields
                .iter()
                .map(|(n, v)| (n.clone(), f(v)))
                .collect::<Map<_, _>>(),
        )
    };
    Ok(Printed {
        text,
        tla: object(&|v| json!(v.to_tla())),
        vars: object(&Val::to_json),
    })
}

/// Java's `String.format(f, name, value)` for the conversions a TLC `_format` can use:
/// `%[index$][<][-][width][.precision]s` (and `S`), `%n` and `%%`. Anything else Java rejects
/// or formats as no string is refused, as Java's exception stops TLC's trace, and so is a
/// width past `MAX_PAD`
fn java_format(f: &str, name: &str, value: &str) -> R<String> {
    let args = [name, value];
    let bad = |spec: &str| {
        format!(
            "the ALIAS's {FORMAT} {f:?} uses {spec}, where only %s and %S (with an argument index or <, a - flag with a width, a width and a precision), %n and %% are supported"
        )
    };
    let digits = |cs: &mut std::iter::Peekable<std::str::CharIndices>| {
        let mut d = String::new();
        while let Some((_, c)) = cs.next_if(|(_, c)| c.is_ascii_digit()) {
            d.push(c);
        }
        d
    };
    // Java reads an index, width and precision as an int
    let int = |d: &str, spec: &str| -> R<usize> {
        d.parse::<i32>()
            .ok()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or_else(|| bad(spec).into())
    };
    let mut out = String::new();
    let mut next = 0;
    let mut last = None;
    let mut cs = f.char_indices().peekable();
    while let Some((i, c)) = cs.next() {
        if c != '%' {
            out.push(c);
            continue;
        }
        // Java's `%(\d+\$)?([-#+ 0,(<]*)(\d+)?(\.\d+)?([a-zA-Z%])`: a run of digits is an
        // argument index when a `$` follows it, and a leading 0 is a flag, not a width
        let spec_end = |cs: &mut std::iter::Peekable<std::str::CharIndices>| {
            cs.peek().map_or(f.len(), |(j, _)| *j)
        };
        let mut index = None;
        if cs.peek().is_some_and(|(_, c)| matches!(c, '1'..='9')) {
            let save = cs.clone();
            let d = digits(&mut cs);
            if cs.next_if(|(_, c)| *c == '$').is_some() {
                index = Some(int(&d, &f[i..spec_end(&mut cs)])?);
            } else {
                cs = save;
            }
        }
        let mut flags = String::new();
        while let Some((_, c)) = cs.next_if(|(_, c)| "-#+ 0,(<".contains(*c)) {
            flags.push(c);
        }
        let width = digits(&mut cs);
        let precision = cs.next_if(|(_, c)| *c == '.').map(|_| digits(&mut cs));
        let Some((_, conv)) = cs.next() else {
            return Err(bad(&f[i..]).into());
        };
        let spec = &f[i..spec_end(&mut cs)];
        let bare = index.is_none() && flags.is_empty() && width.is_empty() && precision.is_none();
        match conv {
            'n' if bare => out.push('\n'),
            '%' if bare => out.push('%'),
            's' | 'S' => {
                // `<` reuses the argument before; a - flag needs a width, and no other flag
                // applies to a string
                let previous = flags.contains('<');
                let flags: String = flags.chars().filter(|c| *c != '<').collect();
                if !(flags.is_empty() || flags == "-" && !width.is_empty()) {
                    return Err(bad(spec).into());
                }
                let precision = match precision {
                    Some(p) => Some(int(&p, spec)?),
                    None => None,
                };
                let k = match (previous, index) {
                    (true, _) => last.ok_or_else(|| bad(spec))?,
                    (false, Some(0)) => return Err(bad(spec).into()),
                    (false, Some(k)) => k - 1,
                    (false, None) => {
                        next += 1;
                        next - 1
                    }
                };
                last = Some(k);
                let arg = args.get(k).ok_or_else(|| {
                    format!("the ALIAS's {FORMAT} {f:?} formats more than a name and a value")
                })?;
                let mut arg: String = match precision {
                    Some(p) => arg.chars().take(p).collect(),
                    None => arg.to_string(),
                };
                if conv == 'S' {
                    arg = arg.to_uppercase();
                }
                let width = if width.is_empty() {
                    0
                } else {
                    int(&width, spec)?
                };
                if width > MAX_PAD {
                    return Err(format!(
                        "the ALIAS's {FORMAT} {f:?} pads a field to {width} characters, past warpspec's {MAX_PAD}"
                    ).into());
                }
                let pad = " ".repeat(width.saturating_sub(arg.chars().count()));
                if flags == "-" {
                    out.push_str(&arg);
                    out.push_str(&pad);
                } else {
                    out.push_str(&pad);
                    out.push_str(&arg);
                }
            }
            _ => return Err(bad(spec).into()),
        }
    }
    Ok(out)
}

/// Reads each state variable as `req["stored_sets"]`, the record of how TLC holds the sets
/// it stores that the model's generation wrote, says, so an evaluation over a printed state,
/// which lists every set, reads it as the model did. A request without one comes from a check
/// no generation settled, whose printed sets are read as listed
pub fn hold_stored_sets(g: &Gen, req: &JsonValue) -> color_eyre::Result<()> {
    if let Some(sets) = req.get("stored_sets").filter(|s| !s.is_null()) {
        let sets: warpspec_trace::gen_meta::StoredSets = serde_json::from_value(sets.clone())
            .map_err(|e| color_eyre::eyre::eyre!("the request's stored_sets: {e}"))?;
        g.hold_stored_sets(&sets, &model_values(g));
    }
    Ok(())
}

/// The model values the cfg gives the constants, which a trace prints by name; a model value
/// may be named as a set is, such as `Nat`
pub fn model_values(g: &Gen) -> HashSet<String> {
    fn walk(c: &Value, out: &mut HashSet<String>) {
        match c {
            Value::Model(m) => {
                out.insert(m.to_string());
            }
            Value::Seq(xs, _) | Value::Set(xs) => xs.iter().for_each(|x| walk(x, out)),
            Value::Rec(fs, _) => fs.iter().for_each(|(_, x)| walk(x, out)),
            Value::Fun(kv, _) => kv.iter().for_each(|(k, x)| {
                walk(k, out);
                walk(x, out);
            }),
            _ => {}
        }
    }
    let mut out = HashSet::new();
    g.consts.values().for_each(|c| walk(c, &mut out));
    out
}

/// A printed trace, register or startup value read back for replay only
///
/// `models` are the model values a name reads as before any set it could name
pub fn parse_value(
    order: &crate::stage::TlcOrder,
    text: &str,
    models: &HashSet<String>,
) -> R<Value> {
    parse_value_with_bound(order, text, models, crate::univ::DEFAULT_MAX_SET_SIZE)
}

/// [`parse_value`] keeping integer intervals longer than `value_vec_bound` symbolic
/// (`Lazy::Interval`), matching how the stager represents constant intervals
pub fn parse_value_with_bound(
    order: &crate::stage::TlcOrder,
    text: &str,
    models: &HashSet<String>,
    value_vec_bound: u64,
) -> R<Value> {
    let mut p = Parser {
        order,
        s: text.as_bytes(),
        at: 0,
        text,
        models,
        value_vec_bound,
    };
    let v = p.value()?;
    p.ws();
    if p.at != p.s.len() {
        return Err(p.err("the end of the value").into());
    }
    Ok(v)
}

struct Parser<'t> {
    order: &'t crate::stage::TlcOrder,
    s: &'t [u8],
    at: usize,
    text: &'t str,
    models: &'t HashSet<String>,
    value_vec_bound: u64,
}

impl Parser<'_> {
    fn err(&self, want: &str) -> String {
        format!(
            "cannot read the state value {:?}: expected {want} at byte {}",
            self.text, self.at
        )
    }

    fn ws(&mut self) {
        while self.s.get(self.at).is_some_and(u8::is_ascii_whitespace) {
            self.at += 1;
        }
    }

    fn eat(&mut self, t: &str) -> bool {
        self.ws();
        if self.s[self.at..].starts_with(t.as_bytes()) {
            self.at += t.len();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, t: &str) -> R<()> {
        if self.eat(t) {
            Ok(())
        } else {
            Err(self.err(&format!("{t:?}")).into())
        }
    }

    /// Values separated by `sep` up to `close`, which may come first
    fn list(&mut self, sep: &str, close: &str, mut item: impl FnMut(&mut Self) -> R<()>) -> R<()> {
        if self.eat(close) {
            return Ok(());
        }
        loop {
            item(self)?;
            if self.eat(close) {
                return Ok(());
            }
            self.expect(sep)?;
        }
    }

    /// Trace records print field names verbatim, including empty names and spaces
    fn record(&mut self) -> R<Value> {
        self.at += 1;
        let mut fs = Vec::new();
        if self.s.get(self.at) == Some(&b']') {
            return Err("an empty trace record that TLC prints unlike <<>>".into());
        }
        loop {
            let (raw, _) = self.text[self.at..]
                .split_once("|->")
                .ok_or_else(|| self.err("a record field followed by |->"))?;
            self.at += raw.len() + "|->".len();
            // remove only the two separator spaces the printer supplies
            let field = raw.strip_suffix(' ').unwrap_or(raw);
            fs.push((self.order.name(field.to_owned()), self.value()?));
            if self.eat("]") {
                break;
            }
            self.expect(",")?;
            if self.s.get(self.at) == Some(&b' ') {
                self.at += 1;
            }
        }
        let b = warpspec_tlc_value::Budget::OUTSIDE_EVAL;
        // search-only names have no rank in the replay interner. Normalizing
        // their storage slots would replace the observed order with text order
        let names: Vec<_> = fs.iter().map(|(name, _)| name.as_str()).collect();
        if self.order.fields(&names).is_none() {
            Value::replayed_record(fs, b)
        } else {
            Value::insertion_record(fs, b)
        }
    }

    fn name(&mut self) -> R<String> {
        self.ws();
        let start = self.at;
        while self
            .s
            .get(self.at)
            .is_some_and(|c| c.is_ascii_alphanumeric() || *c == b'_')
        {
            self.at += 1;
        }
        if start == self.at {
            return Err(self.err("a name").into());
        }
        Ok(self.text[start..self.at].to_string())
    }

    fn value(&mut self) -> R<Value> {
        self.ws();
        let Some(&c) = self.s.get(self.at) else {
            return Err(self.err("a value").into());
        };
        match c {
            b'{' => {
                self.at += 1;
                let mut xs = Vec::new();
                self.list(",", "}", |p| {
                    xs.push(p.value()?);
                    Ok(())
                })?;
                Ok(self.order.tracker.stage_set(xs))
            }
            b'<' => {
                self.expect("<<")?;
                let mut xs = Vec::new();
                self.list(",", ">>", |p| {
                    xs.push(p.value()?);
                    Ok(())
                })?;
                Ok(Value::tuple_entries(xs))
            }
            b'[' => self.record(),
            b'(' => {
                self.at += 1;
                let mut kv = Vec::new();
                self.list("@@", ")", |p| {
                    let k = p.value()?;
                    p.expect(":>")?;
                    kv.push((k, p.value()?));
                    Ok(())
                })?;
                self.order.tlc(|b| Value::insertion_function(kv, b))
            }
            b'"' => self.string(),
            b'-' | b'0'..=b'9' => {
                let lo = self.int()?;
                if self.eat("..") {
                    let hi = self.int()?;
                    if hi < lo {
                        return Ok(Value::set_entries(Vec::new()));
                    }
                    let span = i128::from(hi) - i128::from(lo) + 1;
                    if span > i128::from(self.value_vec_bound) {
                        Ok(self.order.tracker.describe(Lazy::Interval(lo, hi)))
                    } else if span > i128::from(warpspec_value::LIST_LIMIT) {
                        Err(format!(
                            "cannot read the state value {:?}: the interval {lo}..{hi} has {span} members, more than the {} warpspec lists",
                            self.text,
                            warpspec_value::LIST_LIMIT
                        ).into())
                    } else {
                        Ok(Value::set_entries((lo..=hi).map(Value::Int).collect()))
                    }
                } else {
                    Ok(Value::Int(lo))
                }
            }
            _ => {
                let n = self.name()?;
                Ok(match n.as_str() {
                    "TRUE" => Value::Bool(true),
                    "FALSE" => Value::Bool(false),
                    _ if self.models.contains(&n) => Value::Model(self.order.name(n)),
                    // a set the trace printed by its description
                    "Nat" => self.order.tracker.describe(Lazy::Nat),
                    "Int" => self.order.tracker.describe(Lazy::Int),
                    "STRING" => self.order.tracker.describe(Lazy::Strings),
                    "Real" | "BOOLEAN" | "SUBSET" | "UNION" | "Seq" => {
                        return Err(format!(
                            "cannot read the state value {:?}: it holds a set printed as its description",
                            self.text
                        ).into());
                    }
                    _ => Value::Model(self.order.name(n)),
                })
            }
        }
    }

    fn int(&mut self) -> R<i64> {
        self.ws();
        let start = self.at;
        if self.s.get(self.at) == Some(&b'-') {
            self.at += 1;
        }
        let digits = self.at;
        while self.s.get(self.at).is_some_and(u8::is_ascii_digit) {
            self.at += 1;
        }
        if self.at == digits {
            return Err(self.err("an integer").into());
        }
        self.text[start..self.at]
            .parse()
            .map_err(|_| self.err("an integer").into())
    }

    fn string(&mut self) -> R<Value> {
        self.at += 1;
        let mut out = String::new();
        let mut chars = self.text[self.at..].char_indices();
        while let Some((i, c)) = chars.next() {
            match c {
                '"' => {
                    self.at += i + 1;
                    return Ok(self.order.string(out));
                }
                '\\' => out.push(match chars.next().map(|(_, c)| c) {
                    Some('"') => '"',
                    Some('\\') => '\\',
                    Some('n') => '\n',
                    Some('t') => '\t',
                    Some('r') => '\r',
                    Some('f') => '\x0c',
                    _ => return Err(self.err("an escape such as \\n").into()),
                }),
                c => out.push(c),
            }
        }
        Err(self.err("the closing quote").into())
    }
}

/// Whether a packed trace lost the distinction between a listed set and a SUBSET
/// expression TLC displays by its base, including inside a tuple, record or function
pub fn ambiguous_powerset(step: &JsonValue) -> bool {
    use warpspec_tlc_value::val::TLC_LISTED_SUBSET_BASE;

    // avoid parsing ordinary traces. A listed powerset has a power of two members,
    // each of which is a set, including the empty set
    fn candidate(v: &JsonValue) -> bool {
        match v {
            JsonValue::Object(fs) => fs.values().any(candidate),
            JsonValue::Array(xs) => {
                (xs.len() >= 1 << TLC_LISTED_SUBSET_BASE
                    && xs.len().is_power_of_two()
                    && xs.iter().all(JsonValue::is_array))
                    || xs.iter().any(candidate)
            }
            _ => false,
        }
    }
    fn ambiguous(v: &Value) -> bool {
        match v {
            warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
            Value::Set(xs) => {
                (xs.len() >= 1 << TLC_LISTED_SUBSET_BASE && v.powerset_base().is_some())
                    || xs.iter().any(ambiguous)
            }
            Value::Seq(xs, _) => xs.iter().any(ambiguous),
            Value::Rec(fs, _) => fs.iter().any(|(_, x)| ambiguous(x)),
            Value::Fun(fs, _) => fs.iter().any(|(k, x)| ambiguous(k) || ambiguous(x)),
            Value::Bool(_) | Value::Int(_) | Value::Model(_) | Value::Str(_) | Value::Lazy(_) => {
                false
            }
        }
    }
    step["vars"].as_object().is_some_and(|vars| {
        vars.iter().any(|(name, v)| {
            candidate(v)
                && step["tla"][name]
                    .as_str()
                    .and_then(|s| parse_value(&Default::default(), s, &HashSet::new()).ok())
                    .is_none_or(|v| ambiguous(&v))
        })
    })
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replay_keeps_nested_fields_in_trace_order() {
        let order = crate::stage::TlcOrder::new(["a".into(), "z".into()]);
        let text = "[z |-> [z |-> 2, a |-> 1], a |-> 0]";
        let record = parse_value(&order, text, &HashSet::new()).unwrap();
        assert_eq!(value(&record).to_tla(), text);
        assert_eq!(crate::const_eval::to_tlc_string(&record), text);

        order.close();
        let text = "[z_dyn |-> [y_dyn |-> 2, b_dyn |-> 1], a_dyn |-> 0]";
        let record = parse_value(&order, text, &HashSet::new()).unwrap();
        order.tlc(|b| record.deep_normalize(b)).unwrap();
        assert_eq!(value(&record).to_tla(), text);
        assert_eq!(crate::const_eval::to_tlc_string(&record), text);
        assert_eq!(order.names(), ["a", "z"]);
    }

    #[test]
    fn values_read_back_as_traces_print_them() {
        let none = HashSet::new();
        let cases = [
            "0",
            "-3",
            "TRUE",
            "p1",
            r#""say \"hi\"\n\\""#,
            "{}",
            "{1, 2}",
            "<<>>",
            "<<1, <<a, b>>>>",
            "[n |-> 0, who |-> p1]",
            "[0 |-> 1]",
            "<<[ |-> 1], [a b |-> [a-b |-> 2]], [  λ  |-> 3]>>",
            r#"("node-1" :> 0 @@ "ok" :> -3)"#,
            "(p :> 1 @@ q :> {FALSE, TRUE})",
            "(q :> 1 @@ p :> 2)",
            "([a |-> 0] :> 0 @@ <<0, 0>> :> 0)",
            "{[a |-> {}], [a |-> {1}]}",
            "Nat",
        ];
        for text in cases {
            let cv = parse_value(&Default::default(), text, &none)
                .unwrap_or_else(|e| panic!("{text}: {e}"));
            assert_eq!(value(&cv).to_tla(), text, "{cv:?}");
        }
        // TLC's equalities hold on the values read: a function on 1..n is a tuple, and one
        // on names a record
        assert_eq!(
            parse_value(&Default::default(), "(1 :> a @@ 2 :> b)", &none).unwrap(),
            parse_value(&Default::default(), "<<a, b>>", &none).unwrap()
        );
        assert_eq!(
            parse_value(&Default::default(), r#"("a" :> 1)"#, &none).unwrap(),
            parse_value(&Default::default(), "[a |-> 1]", &none).unwrap()
        );
        // a name is the set it names unless the cfg declares a model value of that name
        assert_eq!(
            parse_value(&Default::default(), "Nat", &none).unwrap(),
            crate::univ::OrderTracker::default().describe(Lazy::Nat)
        );
        let models = HashSet::from(["Nat".to_string(), "BOOLEAN".to_string()]);
        assert_eq!(
            parse_value(&Default::default(), "<<Nat, BOOLEAN>>", &models).unwrap(),
            Value::tuple_entries(vec![
                crate::stage::TlcOrder::default().model("Nat".into()),
                crate::stage::TlcOrder::default().model("BOOLEAN".into())
            ])
        );
        // intervals read back as sets (or symbolic intervals past value_vec_bound),
        // including inside aggregates
        assert_eq!(
            parse_value(&Default::default(), "1..2", &none).unwrap(),
            Value::set_entries(vec![Value::Int(1), Value::Int(2)])
        );
        assert_eq!(
            parse_value(&Default::default(), "-2..0", &none).unwrap(),
            Value::set_entries(vec![Value::Int(-2), Value::Int(-1), Value::Int(0)])
        );
        assert_eq!(
            parse_value(&Default::default(), "2..1", &none).unwrap(),
            Value::set_entries(Vec::new())
        );
        assert_eq!(
            parse_value(&Default::default(), "<<1..2, [r |-> -1..0]>>", &none).unwrap(),
            parse_value(&Default::default(), "<<{1, 2}, [r |-> {-1, 0}]>>", &none).unwrap()
        );
        assert_eq!(
            parse_value(&Default::default(), "{1..2, {1, 2}}", &none).unwrap(),
            parse_value(&Default::default(), "{{1, 2}}", &none).unwrap()
        );
        assert_eq!(
            parse_value(&Default::default(), "(1..2 :> 3)", &none).unwrap(),
            parse_value(&Default::default(), "({1, 2} :> 3)", &none).unwrap()
        );
        assert_eq!(
            parse_value_with_bound(&Default::default(), "1..20", &none, 10).unwrap(),
            crate::univ::OrderTracker::default().describe(Lazy::Interval(1, 20))
        );
        assert_eq!(
            parse_value(&Default::default(), "0..1000000", &none).unwrap(),
            crate::univ::OrderTracker::default().describe(Lazy::Interval(0, 1_000_000))
        );
        for bad in [
            "Real",
            "SUBSET {a}",
            "{1,",
            "\"open",
            "[a |-> ]",
            "[]",
            "1 2",
            "1..",
            "1..2..3",
            "1..a",
        ] {
            assert!(
                parse_value(&Default::default(), bad, &none).is_err(),
                "{bad}"
            );
        }
    }

    #[test]
    fn records_print_as_tlc_prints_an_aliased_state() {
        let two = Aliased::Fields {
            fields: vec![("sum".into(), Val::Int(2)), ("nx".into(), Val::Int(0))],
        };
        let p = print(&two, &[]).unwrap();
        assert_eq!(p.text, "/\\ sum = 2\n/\\ nx = 0\n");
        assert_eq!(p.tla.to_string(), r#"{"sum":"2","nx":"0"}"#);
        assert_eq!(p.vars.to_string(), r#"{"sum":2,"nx":0}"#);

        let one = Aliased::Fields {
            fields: vec![("a".into(), Val::Str("q\"z".into()))],
        };
        assert_eq!(print(&one, &[]).unwrap().text, "a = \"q\\\"z\"\n");
        let empty = Aliased::Fields { fields: Vec::new() };
        assert_eq!(print(&empty, &[]).unwrap().text, "");

        let state = [("x".to_string(), Value::Int(1))];
        let err = Aliased::EvalError("The second argument of \\div is 0.".into());
        let p = print(&err, &state).unwrap();
        assert_eq!(
            p.text,
            "/\\ x = 1\n/\\ _ALIASEvalError = \"The second argument of \\\\div is 0.\"\n"
        );
        assert_eq!(
            p.vars["_ALIASEvalError"],
            "The second argument of \\div is 0."
        );
        let p = print(&Aliased::NotRecord(Value::Int(7)), &state).unwrap();
        assert_eq!(p.text, "x = 1\n");
        assert_eq!(p.vars.to_string(), r#"{"x":1}"#);
        let p = print(&Aliased::Refused("why".into()), &state).unwrap();
        assert_eq!(p.text, "x = 1\n");

        // a record nested in a field keeps the order it was written in
        let nested = Aliased::Fields {
            fields: vec![(
                "r".into(),
                Val::Rec(vec![("z".into(), Val::Int(0)), ("a".into(), Val::Int(1))]),
            )],
        };
        assert_eq!(
            print(&nested, &[]).unwrap().text,
            "r = [z |-> 0, a |-> 1]\n"
        );

        let fmt = Aliased::Fields {
            fields: vec![
                (FORMAT.into(), Val::Str("%2$s<-%1$s%n".into())),
                ("a".into(), Val::Int(0)),
                ("b".into(), Val::Int(2)),
            ],
        };
        assert_eq!(print(&fmt, &[]).unwrap().text, "0<-a\n2<-b\n");
        let line = Aliased::Fields {
            fields: vec![
                ("a".into(), Val::Int(0)),
                (FORMAT.into(), Val::Str("%s=%s".into())),
                ("b".into(), Val::Int(2)),
            ],
        };
        assert_eq!(print(&line, &[]).unwrap().text, "a=0b=2");
        let not_text = Aliased::Fields {
            fields: vec![(FORMAT.into(), Val::Int(1))],
        };
        assert!(print(&not_text, &[]).is_err());
    }

    #[test]
    fn formats_as_java_does_or_refuses() {
        assert_eq!(java_format("%s := %s\n", "a", "1").unwrap(), "a := 1\n");
        assert_eq!(java_format("%-4s|%3s%%", "a", "1").unwrap(), "a   |  1%");
        assert_eq!(java_format("%S=%1$s", "ab", "1").unwrap(), "AB=ab");
        assert_eq!(java_format("%.1s%2$10s", "ab", "1").unwrap(), "a         1");
        assert_eq!(java_format("%-3.1S|", "ab", "1").unwrap(), "A  |");
        assert_eq!(
            java_format("%1$s=%2$s (%<s)%n", "x", "1").unwrap(),
            "x=1 (1)\n"
        );
        assert_eq!(java_format("%s %<S", "ab", "1").unwrap(), "ab AB");
        // Java throws on each, which stops TLC's trace, and the last pads past MAX_PAD
        for bad in [
            "%d",
            "%s %s %s",
            "50%",
            "%0s",
            "%05s",
            "%-s",
            "%+s",
            "%#s",
            "%0$s",
            "%3$s",
            "%<s",
            "%5n",
            "%18446744073709551615s",
            "%.99999999999s",
            "%99999999999$s",
            "%70000s",
        ] {
            assert!(java_format(bad, "a", "1").is_err(), "{bad}");
        }
    }

    #[test]
    fn checks_over_constants_fold() {
        assert_eq!(const_bool("true"), Some(true));
        assert_eq!(const_bool("!(true) || (false)"), Some(false));
        assert_eq!(const_bool("!(false) || (false)"), Some(true));
        assert_eq!(const_bool("(true & !false) && (false | true)"), Some(true));
        for code in ["t1", "!(t1) || (false)", "truex", "(true", "true false"] {
            assert_eq!(const_bool(code), None, "{code}");
        }
    }

    #[test]
    fn hints_reorder_the_records_they_describe() {
        let rec = |fs: &[(&str, i64)]| {
            Val::Rec(
                fs.iter()
                    .map(|(n, v)| (n.to_string(), Val::Int(*v)))
                    .collect(),
            )
        };
        let za = Hint::Rec(vec![("z".into(), Hint::None), ("a".into(), Hint::None)]);
        assert_eq!(
            order(rec(&[("a", 1), ("z", 2)]), &za),
            rec(&[("z", 2), ("a", 1)])
        );
        // a record of other fields keeps its sorted order
        assert_eq!(
            order(rec(&[("a", 1), ("b", 2)]), &za),
            rec(&[("a", 1), ("b", 2)])
        );
        let elems = Hint::Elems(Box::new(za));
        let f = Val::Rec(vec![("k".into(), rec(&[("a", 1), ("z", 2)]))]);
        assert_eq!(
            order(f, &elems),
            Val::Rec(vec![("k".into(), rec(&[("z", 2), ("a", 1)]))])
        );
    }
}
