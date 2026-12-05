//! `POSTCONDITION`: operators TLC evaluates once a check has finished
//! (`Tool.checkPostConditions`), after the search, the liveness pass or the simulation, and
//! after a violation too
//!
//! A POSTCONDITION changes no generated code. After the run, `--eval-postcondition` reads what
//! the run counted and the counterexample it printed, and evaluates each POSTCONDITION in cfg
//! order with the same staged evaluation the model was generated with, up to the first that
//! does not hold, as TLC stops there. TLC's rules follow:
//!
//! - it is evaluated with constant control, outside any state: `TLCGet("level")` is 0, and a
//!   variable has no value
//! - `TLCGet("distinct")`, `"generated"`, `"diameter"`, `"queue"`, `"duration"` and `"stats"`
//!   read the finished run's counts; under `-simulate` TLC leaves `distinct`, `generated` and
//!   `queue` undefined, and `stats` holds the simulator's counts
//! - `TLCGet("config")` holds the run's mode, seed, workers and deadlock check, and under
//!   `-simulate` its traces and depth
//! - TLCExt's `CounterExample` is `[state |-> {<<i, s>>}, action |-> {<<<<i, s>>, a, <<j, t>>>>}]`
//!   over the states and steps of the counterexample the run printed, each action `a` a
//!   record `[name, location]`, and `[state |-> {}, action |-> {}]` when there is none; a
//!   lasso's steps include the one closing its cycle, a stuttering one TLC's `UnnamedAction`.
//!   `ToTrace(CounterExample)` is its states in order
//! - `Trace` has no current state to end at, so evaluating it is an error
//! - what it prints is printed, and the files it writes are written
//! - the definitions TLC computed once at startup keep the values they had then: they are
//!   computed again as the check's generation computed them, reading files as its
//!   `--io-replay` record says they were, and what they printed and wrote is not done again
//!
//! A POSTCONDITION that is FALSE, that is not a Boolean, or whose evaluation fails, is TLC's
//! "Postcondition P ... is false" or "Evaluating postcondition P ... failed" (exit 10). One
//! the stager cannot fold, which TLC would evaluate, is refused with the reason

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Value, json};
use warpspec_syntax::lower::{Ast, Module};

use crate::const_eval::{self, Finished, FrameKind};
use crate::cv::{CV, EVAL_ERROR};
use crate::stage::{self, Cx, V};
use crate::{CfgValues, Front, alias, builtins_config, front, new_gen, replay_startup};

/// How one POSTCONDITION came out
enum Outcome {
    True,
    False,
    /// TLC's evaluation fails with this message
    Error(String),
    /// The generator cannot evaluate it, for this reason, where TLC would
    Refused(String),
}

/// `--eval-postcondition`: each POSTCONDITION of the cfg over the finished run in `input`,
/// written to `args.out`
pub fn evaluate(args: &crate::Args, input: &Path) -> Result<()> {
    let Front {
        modules,
        mut uses,
        cfg,
        scoped_values,
        cdot,
        order,
        tables,
        ..
    } = front(args)?;
    let mut g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        CfgValues {
            scoped: &scoped_values,
            tables,
        },
        cdot,
        order.clone(),
        const_eval::Builtins::new(builtins_config(args, &cfg, &scoped_values)?, order),
    );
    let startup = replay_startup(&mut g, &modules)?;
    let req: Value = serde_json::from_str(&std::fs::read_to_string(input)?)?;
    let models = alias::model_values(&g);
    let next = cfg.next.as_deref().unwrap_or("Next");
    g.builtins.set_finished(Finished {
        mode: req["mode"].as_str().unwrap_or("bfs").to_string(),
        counters: ints(&req["counters"])?.into_iter().collect(),
        stats: match &req["stats"] {
            Value::Null => None,
            v => Some(CV::rec(ints(v)?)),
        },
        missing: req["missing"].as_str().map(str::to_string),
        config: req["config"]
            .as_object()
            .into_iter()
            .flatten()
            .map(|(k, v)| {
                let v = match v {
                    Value::Bool(b) => CV::Bool(*b),
                    Value::String(t) => CV::Str(t.clone()),
                    Value::Number(n) => CV::Int(
                        n.as_i64()
                            .ok_or_else(|| eyre!("the run's config {k} is not an integer"))?,
                    ),
                    _ => bail!("the run's config {k} is {v}, not a Boolean, string or integer"),
                };
                Ok((k.clone(), v))
            })
            .collect::<Result<_>>()?,
        counter_example: counter_example(&modules, next, &req["counterexample"], &models)?,
    });

    let mut results = Vec::new();
    for name in &cfg.postconditions {
        let op = substituted(&g.subst, name)?;
        let at = match location(&modules, op) {
            Some((m, r)) => format!("{r} of module {m}"),
            None => op.to_string(),
        };
        let outcome = match g.defs.get(op) {
            Some(d) if !d.params.is_empty() => {
                Outcome::Error(format!("The postcondition {name} takes parameters"))
            }
            _ => eval_one(&g, name),
        };
        let (kind, message) = match &outcome {
            Outcome::True => ("true", None),
            Outcome::False => ("false", None),
            Outcome::Error(m) => ("error", Some(m.as_str())),
            Outcome::Refused(m) => ("refused", Some(m.as_str())),
        };
        results.push(json!({"name": name, "location": at, "outcome": kind, "message": message}));
        if !matches!(outcome, Outcome::True) {
            break;
        }
    }

    // TLC printed and wrote what its startup definitions did before its search
    let io = g.builtins.take_io().since(startup);
    if !args.no_effects {
        io.apply().map_err(|m| eyre!(m))?;
    }
    std::fs::write(
        &args.out,
        serde_json::to_string(&json!({"results": results, "printed": io.printed}))?,
    )?;
    Ok(())
}

/// POSTCONDITION `name`, evaluated as TLC evaluates it after the run
fn eval_one(g: &stage::Gen, name: &str) -> Outcome {
    let frame = format!("POSTCONDITION {name}");
    let mut cx = Cx::default();
    g.builtins.take_failed();
    g.builtins.enter(FrameKind::Postcondition, &frame);
    let v = g.ev(&mut cx, &None, &Ast::Ident(name.to_string()));
    if let Err(m) = g.builtins.leave(true, &frame) {
        return Outcome::Refused(m);
    }
    // a POSTCONDITION is constant, so every guard folds away and an error check that is
    // simply false, such as `Assert(FALSE, msg)`'s, is one TLC raises evaluating it
    if cx.checks.iter().any(|(c, k)| c == "false" && k.raises()) {
        return Outcome::Error(
            "evaluating it fails (a false Assert or an evaluation error)".into(),
        );
    }
    match v {
        Ok(_) if !cx.checks.is_empty() => Outcome::Refused("it raises runtime checks".into()),
        Ok(V::C(CV::Bool(true))) => Outcome::True,
        Ok(V::C(CV::Bool(false))) => Outcome::False,
        Ok(V::C(c)) => Outcome::Error(format!(
            "TLC expected a boolean value, but did not find one. {c}"
        )),
        // with no state to read, only a variable leaves the value unknown here
        Ok(_) => Outcome::Error(
            "it reads a variable, which has no value once the run has finished".into(),
        ),
        Err(m) => match m.strip_prefix(EVAL_ERROR) {
            Some(m) => Outcome::Error(m.to_string()),
            None if g.builtins.take_failed() => Outcome::Error(m),
            None => Outcome::Refused(m),
        },
    }
}

/// The operator the cfg's substitutions make of `name`
fn substituted<'s>(subst: &'s HashMap<String, String>, name: &'s str) -> Result<&'s str> {
    let mut op = name;
    let mut seen = vec![name];
    while let Some(r) = subst.get(op).filter(|r| *r != op) {
        if seen.contains(&r.as_str()) {
            bail!(
                "POSTCONDITION {name}: the cfg's substitutions {} loop",
                seen.join(" <- ")
            );
        }
        seen.push(r);
        op = r;
    }
    Ok(op)
}

/// The module that defines operator `op` and where its right-hand side is
fn location<'m>(modules: &'m [Module], op: &str) -> Option<(&'m str, warpspec_syntax::Range)> {
    modules
        .iter()
        .find_map(|m| m.body_ranges.get(op).map(|r| (m.name.as_str(), *r)))
}

/// The integer fields of JSON object `v`, as (name, value)
fn ints(v: &Value) -> Result<Vec<(String, CV)>> {
    let Some(o) = v.as_object() else {
        return Ok(Vec::new());
    };
    o.iter()
        .map(|(k, x)| {
            let i = x
                .as_i64()
                .ok_or_else(|| eyre!("the run's count {k} is not an integer: {x}"))?;
            Ok((k.clone(), CV::Int(i)))
        })
        .collect()
}

/// TLC's record for action `name`: the name and where its right-hand side is, or Next's when
/// the spec defines no operator of that name, as for a disjunct of Next
fn action(modules: &[Module], name: &str, next: &str) -> CV {
    match location(modules, name).or_else(|| location(modules, next)) {
        Some((m, r)) => action_at(name, m, Some(r)),
        None => action_at(name, "", None),
    }
}

/// TLC's record for a stuttering step closing a lasso, which no action of the spec takes
fn stuttering() -> CV {
    action_at("UnnamedAction", "--TLA+ BUILTINS--", None)
}

/// `[name, location]` of an action at `r` in `module`, or at line 0 when none
fn action_at(name: &str, module: &str, r: Option<warpspec_syntax::Range>) -> CV {
    let n =
        |f: fn(&warpspec_syntax::Range) -> u32| CV::Int(r.as_ref().map_or(0, |r| i64::from(f(r))));
    CV::rec(vec![
        ("name".into(), CV::Str(name.to_string())),
        (
            "location".into(),
            CV::rec(vec![
                ("beginLine".into(), n(|r| r.begin_line)),
                ("beginColumn".into(), n(|r| r.begin_col)),
                ("endLine".into(), n(|r| r.end_line)),
                ("endColumn".into(), n(|r| r.end_col)),
                ("module".into(), CV::Str(module.to_string())),
            ]),
        ),
    ])
}

/// `CounterExample` from the run's `{"states": [{var: TLA+ text}], "actions": [{"from",
/// "to", "name"}]}`, states numbered from 1, or the empty one for `null`; an action with
/// `"stuttering": true` is a lasso closing on its last state
fn counter_example(
    modules: &[Module],
    next: &str,
    ce: &Value,
    models: &HashSet<String>,
) -> Result<CV> {
    let empty = || {
        CV::rec(vec![
            ("state".into(), CV::set(Vec::new())),
            ("action".into(), CV::set(Vec::new())),
        ])
    };
    if ce.is_null() {
        return Ok(empty());
    }
    let mut states = Vec::new();
    for s in ce["states"]
        .as_array()
        .ok_or(eyre!("the counterexample has no states"))?
    {
        states.push(state(s, models)?);
    }
    let numbered = |i: usize| -> Result<CV> {
        let s = states
            .get(
                i.checked_sub(1)
                    .ok_or(eyre!("states are numbered from 1"))?,
            )
            .ok_or(eyre!("the counterexample has no state {i}"))?;
        Ok(CV::Tup(vec![CV::Int(i as i64), s.clone()]))
    };
    let mut actions = Vec::new();
    for a in ce["actions"].as_array().into_iter().flatten() {
        let ix = |k: &str| -> Result<usize> {
            a[k].as_u64()
                .map(|i| i as usize)
                .ok_or(eyre!("a counterexample step has no {k}"))
        };
        let taken = match a["stuttering"].as_bool() {
            Some(true) => stuttering(),
            _ => action(modules, a["name"].as_str().unwrap_or(next), next),
        };
        actions.push(CV::Tup(vec![
            numbered(ix("from")?)?,
            taken,
            numbered(ix("to")?)?,
        ]));
    }
    let state_set = (1..=states.len())
        .map(numbered)
        .collect::<Result<Vec<_>>>()?;
    Ok(CV::rec(vec![
        ("state".into(), CV::set(state_set)),
        ("action".into(), CV::set(actions)),
    ]))
}

/// One state as the trace printed it, `{field: TLA+ text}`, as the record TLC makes of it:
/// the variables, or the ALIAS's fields when the trace went through one
fn state(s: &Value, models: &HashSet<String>) -> Result<CV> {
    let s = s.as_object().ok_or(eyre!("a state is not an object"))?;
    let mut fields = BTreeMap::new();
    for (k, text) in s {
        let text = text
            .as_str()
            .ok_or(eyre!("{k} is not given as TLA+ text"))?;
        fields.insert(
            k.clone(),
            alias::parse_value(text, models).map_err(|m| eyre!("{k}: {m}"))?,
        );
    }
    Ok(CV::rec(fields.into_iter().collect()))
}
