//! `POSTCONDITION`: operators TLC evaluates once the run ends (`Tool.checkPostCondition`),
//! with no current state and the run's counts and counterexample
//!
//! A POSTCONDITION changes no generated code. Generating the model only checks each name as
//! TLC resolves it (`Spec.getPostConditionSpecs`): a definition of the spec, with no
//! parameters, that TLC does not evaluate to a constant before the run. After the run,
//! `--eval-postcondition` reads what the run found and folds each POSTCONDITION with the same
//! staged evaluation the model was generated with, in a `FrameKind::PostCondition` frame:
//!
//! - `TLCGet("distinct")`, `"generated"`, `"diameter"`, `"queue"`, `"duration"` and
//!   `"stats"` read the run's counts, or fail as TLC fails reading them in that mode (the
//!   simulator keeps no distinct or generated count for the main thread); `TLCGet("level")`
//!   is 0 and `TLCGet("config")` describes the run. A count warpspec does not keep, such as
//!   the simulator's `stats`, whose level mean and variance TLC updates racily, leaves the
//!   POSTCONDITION unchecked
//! - `TLCExt!CounterExample` is the run's counterexample, `[state |-> {<<i, s>>, ...},
//!   action |-> {<<<<i, s>>, a, <<j, t>>>>, ...}]` with each state a record of the variables
//!   and each action a record of its name and the location of its definition's right-hand
//!   side, or `[action |-> {}, state |-> {}]` after a run with no violation
//! - `TLCExt!Trace` fails, as TLC has no current state there to trace
//!
//! The POSTCONDITIONs are evaluated in order, and the first that is FALSE or fails to
//! evaluate ends the check, as in TLC. One the stager cannot fold, which TLC would evaluate,
//! is reported unchecked rather than as a verdict

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;

use serde_json::{Value, json};
use warpspec_syntax::lower::Ast;
use warpspec_syntax::resolved::Level;

use crate::alias::parse_value;
use crate::const_eval::{self, FrameKind, PostRun, no_counterexample};
use crate::cv::{CV, EVAL_ERROR, R};
use crate::locate::{Source, Span};
use crate::stage::{Cx, Gen, V};

/// TLC's Java operators whose value is not constant (`minLevel = 1`), so a definition that
/// reaches one is evaluated after the run rather than once before it
const RUNTIME: &[&str] = &["TLCGet", "CounterExample", "Trace"];

/// Checks each POSTCONDITION `names` as TLC resolves it before the run: defined, without
/// parameters, and not of constant level, which TLC evaluates once before the run and then
/// refuses as a constant
pub fn check_names(g: &Gen, names: &[String], levels: &HashMap<String, Level>) -> R<()> {
    for n in names {
        let Some(d) = g.defs.get(n.as_str()) else {
            return Err(format!(
                "The post condition {n} specified in the configuration file is not defined in the specification."
            ));
        };
        if !d.params.is_empty() {
            return Err(format!(
                "The post condition {n} requires {} arguments, but the configuration file gives none.",
                d.params.len()
            ));
        }
        let constant = levels.get(n.as_str()).is_none_or(|l| *l == Level::Constant);
        if constant && !reaches_runtime(n, g, &mut HashSet::new()) {
            return Err(format!("The post condition {n} cannot be a constant."));
        }
    }
    Ok(())
}

/// Whether the definition `n` reaches a variable or one of TLC's operators in `RUNTIME`
fn reaches_runtime(n: &str, g: &Gen, seen: &mut HashSet<String>) -> bool {
    if RUNTIME.contains(&n) || g.vars.iter().any(|v| v == n) {
        return true;
    }
    if !seen.insert(n.to_string()) {
        return false;
    }
    let Some(d) = g.defs.get(n) else {
        return false;
    };
    let mut names = Vec::new();
    idents(&d.body, &mut names);
    names.into_iter().any(|m| reaches_runtime(m, g, seen))
}

fn idents<'a>(a: &'a Ast, out: &mut Vec<&'a str>) {
    if let Ast::Ident(x) | Ast::Apply(x, _) = a {
        out.push(x);
    }
    for c in warpspec_syntax::lower::children(a) {
        idents(c, out);
    }
}

/// How one POSTCONDITION came out
#[derive(Debug, PartialEq)]
enum Outcome {
    True,
    /// FALSE: TLC's `Postcondition P at L is false.`
    False,
    /// TLC's evaluation fails: `Evaluating postcondition P at L failed.` and the message
    Error(String),
    /// The stager cannot fold it, though TLC evaluates it
    Unchecked(String),
}

/// What the run found, as `--eval-postcondition` reads it: each count as TLA+ text
/// (`{"tla": ..}`), the error TLC raises reading it (`{"error": ..}`) or why the run does not
/// have it (`{"unavailable": ..}`), `TLCGet("config")` as TLA+ text, and the
/// counterexample's states (each variable as TLA+ text) and steps `[from, action, to]` by
/// index, or why there is none (`{"unavailable": ..}`)
pub fn read_run(
    input: &Path,
    g: &Gen,
    spec: &Path,
    deadlock: bool,
) -> color_eyre::eyre::Result<PostRun> {
    use color_eyre::eyre::eyre;
    let req: Value = serde_json::from_str(&std::fs::read_to_string(input)?)?;
    let models = crate::alias::model_values(g);
    let text = |v: &Value, what: &str| -> color_eyre::eyre::Result<CV> {
        let t = v
            .as_str()
            .ok_or_else(|| eyre!("{what} is not given as TLA+ text"))?;
        parse_value(t, &models).map_err(|m| eyre!("{what}: {m}"))
    };
    let mut counts = BTreeMap::new();
    if let Some(c) = req["counts"].as_object() {
        for (k, v) in c {
            let r = match (v.get("tla"), v.get("error"), v.get("unavailable")) {
                (Some(t), _, _) => Ok(text(t, &format!("TLCGet(\"{k}\")"))?),
                (_, Some(Value::String(e)), _) => Err(crate::cv::eval_error(e.clone())),
                (_, _, Some(Value::String(why))) => {
                    Err(format!("TLCGet(\"{k}\") after this run: {why}"))
                }
                _ => return Err(eyre!("TLCGet(\"{k}\") has no value, error or reason")),
            };
            counts.insert(k.clone(), r);
        }
    }
    let config = match &req["simulate"] {
        Value::Null => None,
        sim => Some(simulate_config(sim, deadlock)?),
    };
    let counterexample = match &req["counterexample"] {
        Value::Null => Ok(no_counterexample()),
        ce => match ce.get("unavailable").and_then(Value::as_str) {
            Some(why) => Err(format!("TLCExt!CounterExample after this run: {why}")),
            None => Ok(counterexample(ce, g, spec, &models)?),
        },
    };
    Ok(PostRun {
        counts,
        config,
        counterexample,
        vars: g.vars.clone(),
    })
}

/// `TLCGet("config")` of a `--simulate` run (`Simulator.createConfig`), from its
/// `{"depth", "traces", "seed", "no_deadlock"}`; `deadlock` is the cfg's CHECK_DEADLOCK
fn simulate_config(sim: &Value, deadlock: bool) -> color_eyre::eyre::Result<CV> {
    use color_eyre::eyre::eyre;
    let num = |k: &str| {
        sim[k]
            .as_u64()
            .ok_or_else(|| eyre!("the simulation's {k} is not a number"))
    };
    let no_deadlock = sim["no_deadlock"].as_bool().unwrap_or(false);
    Ok(CV::rec(vec![
        ("mode".into(), CV::Str("simulate".into())),
        ("depth".into(), CV::Int(num("depth")? as i64)),
        // TLC multiplies num=N by its workers; warpspec walks N behaviors on any count
        ("traces".into(), CV::Int(num("traces")? as i64)),
        ("deadlock".into(), CV::Bool(deadlock && !no_deadlock)),
        ("seed".into(), CV::Str(num("seed")?.to_string())),
        ("aril".into(), CV::Str("0".into())),
        ("worker".into(), CV::Int(1)),
        ("install".into(), CV::Str(String::new())),
        ("sched".into(), CV::Str("random".into())),
    ]))
}

/// TLC's `CounterExample` value of the run's counterexample
fn counterexample(
    ce: &Value,
    g: &Gen,
    spec: &Path,
    models: &HashSet<String>,
) -> color_eyre::eyre::Result<CV> {
    use color_eyre::eyre::eyre;
    let mut states = Vec::new();
    for s in ce["states"]
        .as_array()
        .ok_or(eyre!("no counterexample states"))?
    {
        let s = s.as_object().ok_or(eyre!("a state is not an object"))?;
        let mut fields = Vec::new();
        for v in &g.vars {
            let t = s
                .get(v)
                .and_then(Value::as_str)
                .ok_or_else(|| eyre!("a counterexample state gives no TLA+ text for {v}"))?;
            fields.push((
                v.clone(),
                parse_value(t, models).map_err(|m| eyre!("{v}: {m}"))?,
            ));
        }
        states.push(CV::rec(fields));
    }
    let numbered = |i: usize| -> color_eyre::eyre::Result<CV> {
        let s = states
            .get(i)
            .ok_or_else(|| eyre!("no counterexample state {i}"))?;
        Ok(CV::Tup(vec![CV::Int(i as i64 + 1), s.clone()]))
    };
    let src = Source::read(spec);
    let mut actions = Vec::new();
    for st in ce["steps"]
        .as_array()
        .ok_or(eyre!("no counterexample steps"))?
    {
        let ix = |k: usize| {
            st.get(k)
                .and_then(Value::as_u64)
                .map(|i| i as usize)
                .ok_or(eyre!("a counterexample step is not [state, action, state]"))
        };
        let name = st.get(1).and_then(Value::as_str);
        actions.push(CV::Tup(vec![
            numbered(ix(0)?)?,
            action(name, src.as_ref()),
            numbered(ix(2)?)?,
        ]));
    }
    let all = (0..states.len())
        .map(numbered)
        .collect::<color_eyre::eyre::Result<Vec<_>>>()?;
    Ok(CV::rec(vec![
        ("action".into(), CV::set(actions)),
        ("state".into(), CV::set(all)),
    ]))
}

/// TLC's record of an action, `[name |-> "A", location |-> [beginLine |-> .., ..]]`, located
/// at the right-hand side of the root module's definition of A; TLC's `UnnamedAction` at
/// no location when the step has no named action, such as the stuttering that closes a lasso
fn action(name: Option<&str>, src: Option<&Source>) -> CV {
    let span = name.and_then(|n| src?.body(n));
    let (name, span) = match (name, span) {
        (Some(n), Some(s)) => (n, s),
        (Some(n), None) => (n, builtins_span()),
        (None, _) => ("UnnamedAction", builtins_span()),
    };
    let int = |i: u32| CV::Int(i64::from(i));
    CV::rec(vec![
        ("name".into(), CV::Str(name.to_string())),
        (
            "location".into(),
            CV::rec(vec![
                ("beginLine".into(), int(span.begin_line)),
                ("beginColumn".into(), int(span.begin_col)),
                ("endLine".into(), int(span.end_line)),
                ("endColumn".into(), int(span.end_col)),
                ("module".into(), CV::Str(span.module)),
            ]),
        ),
    ])
}

/// TLC's location of what no module defines
fn builtins_span() -> Span {
    Span {
        begin_line: 0,
        begin_col: 0,
        end_line: 0,
        end_col: 0,
        module: "--TLA+ BUILTINS--".into(),
    }
}

/// Folds POSTCONDITION `name` in a postcondition frame
fn eval_one(g: &Gen, name: &str) -> Outcome {
    let mut cx = Cx::default();
    g.builtins.take_failed();
    g.builtins.enter(FrameKind::PostCondition, name);
    let v = g.ev(&mut cx, &None, &Ast::Ident(name.to_string()));
    let left = g.builtins.leave(true, name);
    let failed = g.builtins.take_failed();
    match (v, left) {
        (_, Err(m)) => Outcome::Unchecked(m),
        // a check raised while staging is an error TLC would report if it were reached
        (Ok(_), _) if !cx.checks.is_empty() => {
            Outcome::Unchecked("it raises runtime checks".into())
        }
        (Ok(V::C(CV::Bool(true))), _) => Outcome::True,
        (Ok(V::C(CV::Bool(false))), _) => Outcome::False,
        (Ok(V::C(v)), _) => Outcome::Error(format!(
            "TLC expected a boolean value, but did not find one: {}",
            const_eval::to_tlc_string(&v)
        )),
        (Ok(_), _) => Outcome::Unchecked(
            "it reads a state variable, which TLC leaves undefined there and reports as an evaluation error (exit 10) at the variable's location, which warpspec does not track".into(),
        ),
        (Err(m), _) if failed || m.starts_with(EVAL_ERROR) => {
            Outcome::Error(m.trim_start_matches(EVAL_ERROR).to_string())
        }
        (Err(m), _) => Outcome::Unchecked(m),
    }
}

/// Evaluates `names` in order, stopping at the first that is FALSE or fails, as TLC does;
/// the result per POSTCONDITION reached and what they printed
pub fn eval_all(g: &Gen, names: &[String], spec: &Path) -> R<Value> {
    let src = Source::read(spec);
    let mut results = Vec::new();
    for n in names {
        let out = eval_one(g, n);
        let stop = matches!(out, Outcome::False | Outcome::Error(_));
        let (result, message) = match out {
            Outcome::True => ("true", None),
            Outcome::False => ("false", None),
            Outcome::Error(m) => ("error", Some(m)),
            Outcome::Unchecked(m) => ("unchecked", Some(m)),
        };
        let location = src.as_ref().and_then(|s| s.body(n)).map(|s| s.to_string());
        results
            .push(json!({"name": n, "location": location, "result": result, "message": message}));
        if stop {
            break;
        }
    }
    let io = g.builtins.take_io();
    io.apply()?;
    Ok(json!({"postconditions": results, "printed": io.printed, "effects": io.effects}))
}
