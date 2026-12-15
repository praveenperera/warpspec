//! `--explain-error`: the error TLC raises at the last state of a counterexample that ended
//! in a failed check, found by staging Next, or the invariant that failed, over that
//! state's values as constants
//!
//! Every backend raises one flag for a value outside the state encoding and for an error TLC
//! raises evaluating an action, and one for an error evaluating an invariant, without its
//! message. Over constants the staged evaluation raises each of TLC's errors with TLC's text
//! instead, so the check (`--tlc-ints`) can report the integer overflow TLC reports, with its
//! exit code, whichever backend ran the model. Next's branches are tried in the order TLC
//! evaluates its disjuncts: the first whose guards before its error hold raises it. TLC
//! checks the CONSTRAINT and ACTION_CONSTRAINTs on each successor and fingerprints it as
//! Next builds it, before the next branch, so those errors come in the same walk. A property
//! `[]P` is checked as TLC checks it, as the invariant `P`

use std::collections::BTreeMap;
use std::path::Path;
use std::rc::Rc;

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Value as JsonValue, json};

use crate::alias::{FirstStop, const_bool, first_stop, model_values, parse_value};
use crate::stage::{Cx, Gen, Kind, Over, Raise, V};
use crate::univ::{EvalErrorKind, Value};
use crate::{Args, CfgValues, Front, builtins_config, const_eval, front, new_gen, rt};
use warpspec_syntax::lower::Ast;
use warpspec_trace::gen_meta::IntError;
use warpspec_value::Fault;

/// What staging found at the state
enum Found {
    /// A module fault with a specific integer diagnostic
    Integer(IntError),
    /// TLC's error there, with its message and TLC exception class
    Error {
        message: String,
        kind: EvalErrorKind,
    },
    /// Nothing fails there
    Nothing,
    /// The staging could not decide, for this reason
    Refused(String),
}

/// Where the counterexample's check failed
enum Site {
    Next,
    Constraint,
    ActionConstraint,
    Invariant(String),
}

/// Reads `{"state": {var: TLA+ text}, "level": n, "site": "next" | "constraint" |
/// "action_constraint" | "invariant", "from"?: {var: TLA+ text}, "invariant"?: name}` from
/// `input`, where `level` is the state's level in the behavior (1 for an initial state, or the
/// source state's level for `action_constraint`), and writes
/// `{"error": message | null, "refused": reason | null}` to `args.out`
pub fn explain_error(session: &crate::ctx::GenSession, args: &Args, input: &Path) -> Result<()> {
    let Front {
        modules,
        option_scopes,
        cfg_written,
        root_overridden,
        builtin_substs,
        mut uses,
        cfg,
        scoped_values,
        cdot,
        order,
        tables,
        java_methods,
        skipped_defs,
        ..
    } = front(session, args)?;
    let builtins = const_eval::EffectBuiltins::for_session(
        builtins_config(args, &cfg, &scoped_values)?,
        order.clone(),
        session,
    );
    let mut g = new_gen(
        &modules,
        &mut uses,
        &cfg,
        CfgValues {
            scoped: &scoped_values,
            tables: &tables,
            java_methods,
            skipped_defs,
        },
        cdot,
        order.clone(),
        builtins.clone(),
        args.limits,
    );
    g.tlc_ints = args.tlc_ints;
    let mut opt_gens: Vec<crate::stage::Gen<'_>> = option_scopes
        .iter()
        .map(|opt| {
            let mut og = crate::new_option_gen(
                opt,
                &modules,
                &cfg,
                CfgValues {
                    scoped: &scoped_values,
                    tables: &tables,
                    java_methods: std::collections::HashMap::new(),
                    skipped_defs: std::collections::HashMap::new(),
                },
                order.clone(),
                builtins.clone(),
                args.limits,
            );
            og.tlc_ints = args.tlc_ints;
            og
        })
        .collect();
    let req: JsonValue = serde_json::from_str(&std::fs::read_to_string(input)?)?;
    // TLC's error comes after its startup: a definition keeps the value it had then, and the
    // registers hold what the ASSUMEs set, replayed from the run's I/O record
    // (`req["assumed_io"]`), which performs nothing again
    crate::postcondition::replay_startup(
        &mut g,
        crate::startup::ReplayActions {
            cfg: &cfg,
            written: &cfg_written,
            root_overridden: &root_overridden,
            builtin_substs: &builtin_substs,
        },
        &modules,
        &option_scopes,
        &mut opt_gens,
        &req,
        const_eval::ReplayPurpose::Diagnose,
    )?;
    let site = match req["site"].as_str() {
        Some("next") => Site::Next,
        Some("constraint") => Site::Constraint,
        Some("action_constraint") => Site::ActionConstraint,
        Some("invariant") => Site::Invariant(
            req["invariant"]
                .as_str()
                .ok_or(eyre!("an invariant site names no invariant"))?
                .to_string(),
        ),
        other => bail!("unknown site {other:?}"),
    };
    let models = model_values(&g);
    // the state lists every set, so each variable is read as the model read it, through how
    // the model's generation found TLC holds its sets
    crate::alias::hold_stored_sets(&g, &req)?;
    // a variable the runner could not print is null, and one whose places the model's reps do
    // not follow cannot be read as the model did: each is left out of the state, so the
    // staging refuses the check only where it reads it
    let mut unknown: Vec<String> = Vec::new();
    let mut parse_state = |field: &str| -> Result<Over> {
        let s = req[field]
            .as_object()
            .ok_or_else(|| eyre!("no {field} in {}", input.display()))?;
        if s.len() != g.vars.len() || !g.vars.iter().all(|v| s.contains_key(v)) {
            bail!(
                "{field} gives the variables {:?}, not the spec's {:?}",
                s.keys().collect::<Vec<_>>(),
                g.vars
            );
        }
        let mut cvs = BTreeMap::new();
        let mut unreadable = BTreeMap::new();
        for v in &g.vars {
            let named = || match field {
                "state" => v.clone(),
                _ => format!("{field}.{v}"),
            };
            if s[v].is_null() {
                unknown.push(named());
                unreadable.insert(
                    v.clone(),
                    format!("{} could not be printed", named()).into(),
                );
                continue;
            }
            let text = s[v]
                .as_str()
                .ok_or_else(|| eyre!("{v} is not given as TLA+ text or null"))?;
            cvs.insert(
                v.clone(),
                parse_value(&g.order, text, &models).map_err(|m| eyre!("{v}: {m}"))?,
            );
        }
        let mut over = g.read_printed_state(&cvs);
        for (v, why) in std::mem::take(&mut over.unreadable) {
            let named = match field {
                "state" => v.clone(),
                _ => format!("{field}.{v}"),
            };
            unreadable.insert(
                v,
                format!("{named} cannot be read as the model holds it: {why}").into(),
            );
            unknown.push(named);
        }
        over.unreadable = unreadable;
        Ok(over)
    };
    let state = parse_state("state")?;
    let level = req["level"]
        .as_i64()
        .ok_or(eyre!("no level in {}", input.display()))?;
    let lookup_constraints = |kind: &str, names: &[String]| -> Result<Vec<&Ast>> {
        names
            .iter()
            .map(|n| {
                g.cfg_def(n)
                    .map(|d| &d.body)
                    .ok_or_else(|| eyre!("no {kind} {n}"))
            })
            .collect()
    };
    let found = match site {
        Site::Next => {
            let next = match (&cfg.spec, &cfg.next) {
                (Some(spec), _) => g.spec_parts(spec).map_err(|m| eyre!("{m:?}"))?.next,
                (None, Some(n)) => Some((&g.cfg_def(n).ok_or(eyre!("no NEXT {n}"))?.body, None)),
                (None, None) => bail!("the cfg names no NEXT"),
            };
            let state_constraints = lookup_constraints("CONSTRAINT", &cfg.constraints)?;
            let action_constraints =
                lookup_constraints("ACTION_CONSTRAINT", &cfg.action_constraints)?;
            match next {
                Some(next) => next_error(
                    &g,
                    next,
                    &state_constraints,
                    &action_constraints,
                    state,
                    level,
                ),
                // TLC stops on the first state it would explore
                None => Found::Error {
                    message: crate::NO_NEXT.into(),
                    kind: EvalErrorKind::Core,
                },
            }
        }
        Site::Constraint => {
            let constraints = lookup_constraints("CONSTRAINT", &cfg.constraints)?;
            constraint_error(&g, &constraints, state, level)
        }
        Site::ActionConstraint => {
            let from = parse_state("from")?;
            let constraints = lookup_constraints("ACTION_CONSTRAINT", &cfg.action_constraints)?;
            action_constraint_error(&g, &constraints, from, state, level)
        }
        // the cfg names the invariant, and a substitution (`Inv <- Alt`) replaces its body
        // as the model's check does
        Site::Invariant(n) => match g.cfg_def(&n) {
            Some(d) => invariant_error(&g, always_body(&d.body), state, level),
            None => Found::Refused(format!("{n} is not a definition of the spec")),
        },
    };
    let integer = match &found {
        Found::Integer(error) => Some(error),
        _ => None,
    };
    let (error, kind, refused) = match &found {
        Found::Integer(error) => (
            Some(error.message()),
            Some(EvalErrorKind::Module.as_str()),
            None,
        ),
        Found::Error { message, kind } => (Some(message.clone()), Some(kind.as_str()), None),
        Found::Nothing => (None, None, None),
        Found::Refused(m) if unknown.is_empty() => (None, None, Some(m.clone())),
        Found::Refused(m) => (
            None,
            None,
            Some(format!(
                "the state's {} could not be printed or read as the model holds it, which the check may read: {m}",
                unknown.join(", ")
            )),
        ),
    };
    std::fs::write(
        &args.out,
        serde_json::to_string(
            &json!({ "error": error, "kind": kind, "refused": refused, "integer": integer }),
        )?,
    )?;
    Ok(())
}

/// A staging error: TLC's error when it is one, else what the staging could not do
fn from_err(m: Fault) -> Found {
    // only arithmetic faults can supply a diagnostic, never matching user text
    if crate::stage::is_int_error(&m)
        && let Some(error) = IntError::parse(m.message())
    {
        return Found::Integer(error);
    }
    match crate::univ::eval_message(&m) {
        Some(msg) => Found::Error {
            message: msg.to_string(),
            kind: m.class().eval_error_kind().expect("TLC fault"),
        },
        None => Found::Refused(m.message().to_owned()),
    }
}

/// The refusal where the model stops on its own limit evaluating `what` at check `c`, before
/// any error TLC raises there or later: TLC's error may lie at `c`, so which comes first is
/// unknown
fn stopped_first(what: &str, c: &crate::stage::Cond) -> Found {
    Found::Refused(format!(
        "the model stops on its own limit evaluating {what} there, where TLC may raise an error first: {c}"
    ))
}

/// What the first check in `checks` that stops the invariant's evaluation gives, if any,
/// preserving evaluation order ([`first_stop`])
fn failed_check(checks: &[(crate::stage::Cond, Kind)]) -> Option<Found> {
    let k = match first_stop(checks)? {
        FirstStop::Placeholder(c) => return Some(stopped_first("the invariant", c)),
        FirstStop::Unsure(c) => {
            return Some(Found::Refused(format!(
                "a check of the invariant is not constant: {c}"
            )));
        }
        FirstStop::Raises(k) => k,
    };
    let (message, kind) = match k {
        Kind::Assert => (
            "The first argument of Assert evaluated to FALSE".to_string(),
            EvalErrorKind::Assert,
        ),
        Kind::Error(Raise::Module) => (
            "a TLC module operator failed".to_string(),
            EvalErrorKind::Module,
        ),
        Kind::Error(Raise::Unknown) => {
            return Some(Found::Refused(
                "cannot tell whether TLC raises a core or standard-module error here".to_string(),
            ));
        }
        _ => (
            "an evaluation error occurred".to_string(),
            EvalErrorKind::Core,
        ),
    };
    Some(Found::Error { message, kind })
}

/// The state predicate of a property `[]P`, which TLC checks on each state as the invariant
/// `P`; any other body is itself
fn always_body(body: &Ast) -> &Ast {
    match body {
        Ast::Temporal("[]", v) if v.len() == 1 => always_body(&v[0]),
        _ => body,
    }
}

/// The first error Next raises from `state`, at `level`, walking its branches in the order
/// TLC evaluates them, each successor's CONSTRAINT, ACTION_CONSTRAINTs and fingerprint checked
/// before the next branch, as TLC's worker does
fn next_error<'a>(
    g: &Gen<'a>,
    (next, next_env): crate::act::Scoped<'a>,
    state_constraints: &[&'a Ast],
    action_constraints: &[&'a Ast],
    state: Over,
    level: i64,
) -> Found {
    let state = Rc::new(state);
    let base = Cx {
        over: Some(state.clone()),
        level: Some(level),
        when: rt::When::Next,
        // every error ends its branch rather than the staging, and quantifiers are
        // enumerated over their constant domains
        witness: true,
        // a search for the error Next raises does none of Next's prints or register writes;
        // Print/PrintT become no-ops after evaluating and normalizing their arguments so a
        // print before an overflow does not hide the overflow
        effects_barred: true,
        mute_prints: true,
        no_family: true,
        ..Default::default()
    };
    let brs = match g.enumerate(next, &next_env, base) {
        Ok(b) => b,
        Err(m) => return from_err(m),
    };
    // TLC hands each successor to its worker as Next builds it, which checks the CONSTRAINT,
    // the ACTION_CONSTRAINTs and fingerprints it before Next builds the next, so a later
    // branch's error never comes before an earlier successor's
    for mut b in brs {
        // a placeholder in a guard picks the branches the staging follows, so it decides
        // before the guards do
        if let Some(FirstStop::Placeholder(c)) = first_stop(&b.checks) {
            return stopped_first("Next", c);
        }
        // the guards the branch evaluated before it ended, all constants over a known state
        let mut held = true;
        for c in b.pre.iter().chain(&b.post) {
            match const_bool(c) {
                Some(true) => {}
                Some(false) => {
                    held = false;
                    break;
                }
                None => return Found::Refused(format!("a guard of Next is not constant: {c}")),
            }
        }
        if !held {
            continue;
        }
        // a failed check recorded before the error that ended the branch (excluding the check
        // pushed for `b.failed` itself) ran first
        let earlier = match b.failed_check {
            Some(i) => &b.checks[..i.min(b.checks.len())],
            None => &b.checks[..],
        };
        if earlier
            .iter()
            .any(|(c, k)| k.raises() && const_bool(c.code()) == Some(false))
        {
            return Found::Refused(
                "Next raises an error whose message the staging does not keep".into(),
            );
        }
        if let Some(f) = b.failed {
            return from_err(f.into_eval_error());
        }
        // A's successor in `A \cdot B` is not explored, so no constraint applies
        if b.ghost {
            continue;
        }
        if let Some(found) = successor_error(
            g,
            &mut b,
            &state,
            state_constraints,
            action_constraints,
            level,
        ) {
            return found;
        }
    }
    Found::Nothing
}

/// The first error the CONSTRAINT, an ACTION_CONSTRAINT or fingerprinting raises on the
/// successor branch `b` built from `state`, in that order, or None where none does or a
/// constraint prunes it first
fn successor_error<'a>(
    g: &Gen<'a>,
    b: &mut Cx,
    state: &Rc<Over>,
    state_constraints: &[&'a Ast],
    action_constraints: &[&'a Ast],
    level: i64,
) -> Option<Found> {
    // the CONSTRAINT reads the successor as a state, so its variables are the successor's
    let mut cx = Cx {
        assigns: b.assigns.clone(),
        primed: true,
        no_family: true,
        level: Some(level),
        when: rt::When::Successor,
        mute_prints: true,
        ..Default::default()
    };
    match holds(g, &mut cx, state_constraints, "a CONSTRAINT") {
        Ok(true) => {}
        Ok(false) => return None,
        Err(found) => return Some(found),
    }
    // an ACTION_CONSTRAINT's unprimed variables are the source state's, even after a
    // composition, and its primed ones the successor's
    b.over = Some(state.clone());
    b.memo_clear();
    b.checks.clear();
    b.failed = None;
    b.failed_check = None;
    match holds(g, b, action_constraints, "an ACTION_CONSTRAINT") {
        Ok(true) => {}
        Ok(false) => return None,
        Err(found) => return Some(found),
    }
    // TLC fingerprints a successor both keep, which evaluates any lazy \cap or \ in it
    if g.holds_lazy_sets(b) {
        match g.materialize_assigned(b) {
            Err(m) => return Some(from_err(m)),
            Ok(Some(why)) => {
                return Some(Found::Error {
                    message: why,
                    kind: EvalErrorKind::Core,
                });
            }
            Ok(None) => {}
        }
    }
    None
}

/// Whether the constraints `cs` all hold in `cx`, evaluated in order as TLC does, stopping at
/// the first that is false; what to report where one raises an error or is not constant
fn holds<'a>(g: &Gen<'a>, cx: &mut Cx, cs: &[&'a Ast], what: &str) -> Result<bool, Found> {
    for &c in cs {
        let v = g.ev(cx, &None, c);
        // a check that stops the evaluation, recorded rather than decided, comes before the
        // value or later error the staging went on to
        match first_stop(&cx.checks) {
            Some(FirstStop::Placeholder(chk)) => return Err(stopped_first(what, chk)),
            Some(FirstStop::Unsure(chk)) => {
                return Err(Found::Refused(format!(
                    "a check of {what} is not constant: {chk}"
                )));
            }
            Some(FirstStop::Raises(_)) => {
                return Err(Found::Refused(format!(
                    "{what} raises an error whose message the staging does not keep"
                )));
            }
            None => {}
        }
        let v = v.map_err(from_err)?;
        if let Some(f) = cx.failed.take() {
            return Err(from_err(f.into_eval_error()));
        }
        // TLC expects a Boolean, and a value that is none is its error
        match g.expect_bool(cx, v).map_err(from_err)? {
            // TLC evaluates the next only where this one holds
            V::C(Value::Bool(true)) => {}
            V::C(Value::Bool(false)) => return Ok(false),
            v => {
                return Err(Found::Refused(format!(
                    "{what} is not a constant boolean here: {v:?}"
                )));
            }
        }
    }
    Ok(true)
}

/// The error the CONSTRAINT raises on the generated successor `state`, at `level`
fn constraint_error<'a>(g: &Gen<'a>, constraints: &[&'a Ast], state: Over, level: i64) -> Found {
    let mut cx = Cx {
        over: Some(Rc::new(state)),
        level: Some(level),
        when: rt::When::Successor,
        mute_prints: true,
        ..Default::default()
    };
    match holds(g, &mut cx, constraints, "a CONSTRAINT") {
        Ok(_) => Found::Nothing,
        Err(found) => found,
    }
}

/// The error an ACTION_CONSTRAINT raises on the step `(from, state)`, at `level` (the level of
/// `from`): its unprimed variables are `from`'s and its primed ones `state`'s
fn action_constraint_error<'a>(
    g: &Gen<'a>,
    constraints: &[&'a Ast],
    from: Over,
    state: Over,
    level: i64,
) -> Found {
    let mut cx = Cx {
        over: Some(Rc::new(from)),
        assigns: state.vals,
        unreadable_next: Rc::new(state.unreadable),
        level: Some(level),
        when: rt::When::Next,
        mute_prints: true,
        ..Default::default()
    };
    match holds(g, &mut cx, constraints, "an ACTION_CONSTRAINT") {
        Ok(_) => Found::Nothing,
        Err(found) => found,
    }
}

/// The error invariant `body` raises on `state`, at `level`
fn invariant_error<'a>(g: &Gen<'a>, body: &'a Ast, state: Over, level: i64) -> Found {
    let mut cx = Cx {
        over: Some(Rc::new(state)),
        level: Some(level),
        when: rt::When::Successor,
        mute_prints: true,
        // `-continue`'s own invariant error class comes from TLC's FastTool pass, which
        // leaves `source` unset so `FcnLambdaValue.toFcnRcd` does not wrap Assert in
        // FingerprintException
        no_func_source: true,
        ..Default::default()
    };
    // TLC expects a Boolean, and a value that is none is its error
    let res = g
        .ev(&mut cx, &None, body)
        .and_then(|v| g.expect_bool(&mut cx, v));
    // a check recorded earlier (such as a false Assert on the left of `/\`) ran before any
    // later error returned by `g.ev`
    if let Some(found) = failed_check(&cx.checks) {
        return found;
    }
    if let Err(m) = res {
        return from_err(m);
    }
    if let Some(f) = cx.failed.take() {
        return from_err(f.into_eval_error());
    }
    Found::Nothing
}
