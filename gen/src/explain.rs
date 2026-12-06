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
//! computes all of a state's successors before it checks the ACTION_CONSTRAINTs on each, so
//! those come after every branch. A property `[]P` is checked as TLC checks it, as the
//! invariant `P`

use std::collections::BTreeMap;
use std::path::Path;
use std::rc::Rc;

use color_eyre::eyre::{Result, bail, eyre};
use serde_json::{Value, json};

use crate::alias::{const_bool, model_values, parse_value};
use crate::cv::{CV, EVAL_ERROR};
use crate::stage::{Cx, Gen, V};
use crate::{Args, CfgValues, Front, builtins_config, const_eval, front, new_gen, rt};
use warpspec_syntax::lower::Ast;

/// What staging found at the state
enum Found {
    /// TLC's error there, with its message
    Error(String),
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
pub fn explain_error(args: &Args, input: &Path) -> Result<()> {
    let Front {
        modules,
        mut uses,
        cfg,
        scoped_values,
        cdot,
        order,
        tables,
        java_methods,
        skipped_defs,
        ..
    } = front(args)?;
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
        std::rc::Rc::new(const_eval::Builtins::new(
            builtins_config(args, &cfg, &scoped_values)?,
            order,
        )),
    );
    g.tlc_ints = args.tlc_ints;
    let req: Value = serde_json::from_str(&std::fs::read_to_string(input)?)?;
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
    let parse_state = |field: &str| -> Result<BTreeMap<String, V>> {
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
        let mut out = BTreeMap::new();
        for v in &g.vars {
            let text = s[v]
                .as_str()
                .ok_or_else(|| eyre!("{v} is not given as TLA+ text"))?;
            let cv = parse_value(text, &models).map_err(|m| eyre!("{v}: {m}"))?;
            out.insert(v.clone(), V::C(cv));
        }
        Ok(out)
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
                // the cfg's `Next <- Other` makes Other's definition the next-state action
                (None, Some(n)) => Some((
                    &g.defs.get(g.resolved(n)).ok_or(eyre!("no NEXT {n}"))?.body,
                    None,
                )),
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
                None => Found::Error(crate::NO_NEXT.into()),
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
        Site::Invariant(n) => match g.cfg_def(&n) {
            Some(d) => invariant_error(&g, always_body(&d.body), state, level),
            None => Found::Refused(format!("{n} is not a definition of the spec")),
        },
    };
    let (error, refused) = match found {
        Found::Error(m) => (Some(m), None),
        Found::Nothing => (None, None),
        Found::Refused(m) => (None, Some(m)),
    };
    std::fs::write(
        &args.out,
        serde_json::to_string(&json!({ "error": error, "refused": refused }))?,
    )?;
    Ok(())
}

/// A staging error: TLC's error when it is one, else what the staging could not do
fn from_err(m: String) -> Found {
    match m.strip_prefix(EVAL_ERROR) {
        Some(m) => Found::Error(m.to_string()),
        None => Found::Refused(m),
    }
}

/// The state predicate of a property `[]P`, which TLC checks on each state as the invariant
/// `P`; any other body is itself
fn always_body(body: &Ast) -> &Ast {
    match body {
        Ast::Temporal("[]", v) if v.len() == 1 => always_body(&v[0]),
        _ => body,
    }
}

/// The first error Next raises from `state`, at `level`, in the order TLC evaluates its
/// branches, and then the first a CONSTRAINT or ACTION_CONSTRAINT raises on a successor
fn next_error<'a>(
    g: &Gen<'a>,
    (next, next_env): crate::act::Scoped<'a>,
    state_constraints: &[&'a Ast],
    action_constraints: &[&'a Ast],
    state: BTreeMap<String, V>,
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
        // a search for the error Next raises does none of Next's prints or register writes
        effects_barred: true,
        no_family: true,
        ..Default::default()
    };
    let brs = match g.enumerate(next, &next_env, base) {
        Ok(b) => b,
        Err(m) => return from_err(m),
    };
    let mut successors = Vec::new();
    for b in brs {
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
        if let Some(m) = b.failed {
            return Found::Error(m);
        }
        if b.checks
            .iter()
            .any(|(c, k)| k.raises() && const_bool(c) == Some(false))
        {
            return Found::Refused(
                "Next raises an error whose message the staging does not keep".into(),
            );
        }
        // A's successor in `A \\cdot B` is not explored, so no constraint applies
        if !b.ghost {
            successors.push(b);
        }
    }
    for mut b in successors {
        // TLC checks state CONSTRAINTs on the successor before ACTION_CONSTRAINTs, and skips
        // ACTION_CONSTRAINTs if a state CONSTRAINT prunes the successor
        if !state_constraints.is_empty() {
            let mut succ = BTreeMap::new();
            for v in &g.vars {
                let val = b
                    .assigns
                    .get(v)
                    .or_else(|| state.get(v))
                    .cloned()
                    .expect("a successor binds every variable");
                succ.insert(v.clone(), val);
            }
            match eval_constraints(
                g,
                "CONSTRAINT",
                state_constraints,
                Rc::new(succ),
                BTreeMap::new(),
                level + 1,
                rt::When::Successor,
            ) {
                ConstraintOutcome::Held => {}
                ConstraintOutcome::Pruned => continue,
                ConstraintOutcome::Found(f) => return f,
            }
        }
        // an ACTION_CONSTRAINT's unprimed variables are the source state's, even after a
        // composition, and its primed ones the successor's
        let mut assigns = BTreeMap::new();
        for v in &g.vars {
            let val = b
                .assigns
                .remove(v)
                .or_else(|| state.get(v).cloned())
                .expect("a successor binds every variable");
            assigns.insert(v.clone(), val);
        }
        match eval_constraints(
            g,
            "ACTION_CONSTRAINT",
            action_constraints,
            state.clone(),
            assigns,
            level,
            rt::When::Next,
        ) {
            ConstraintOutcome::Held | ConstraintOutcome::Pruned => {}
            ConstraintOutcome::Found(f) => return f,
        }
    }
    Found::Nothing
}

/// What evaluating a list of state or action constraints yielded
enum ConstraintOutcome {
    /// Every constraint returned TRUE
    Held,
    /// A constraint returned FALSE before any error
    Pruned,
    /// A constraint raised an error or could not be decided
    Found(Found),
}

/// Evaluates `constraints` in order over `(over, assigns)` at `level` and `when`, stopping at
/// the first FALSE or error as TLC does
fn eval_constraints<'a>(
    g: &Gen<'a>,
    kind: &str,
    constraints: &[&'a Ast],
    over: Rc<BTreeMap<String, V>>,
    assigns: BTreeMap<String, V>,
    level: i64,
    when: rt::When,
) -> ConstraintOutcome {
    for &c in constraints {
        let mut cx = Cx {
            over: Some(over.clone()),
            assigns: assigns.clone(),
            level: Some(level),
            when,
            ..Default::default()
        };
        match g.ev(&mut cx, &None, c) {
            Err(m) => return ConstraintOutcome::Found(from_err(m)),
            Ok(_) if cx.failed.is_some() => {
                return ConstraintOutcome::Found(Found::Error(cx.failed.take().unwrap()));
            }
            Ok(v) => {
                if let Some((chk, _)) = cx
                    .checks
                    .iter()
                    .find(|(chk, k)| k.raises() && const_bool(chk) != Some(true))
                {
                    return ConstraintOutcome::Found(if const_bool(chk).is_none() {
                        Found::Refused(format!("a check of a {kind} is not constant: {chk}"))
                    } else {
                        Found::Refused(format!(
                            "a {kind} raises an error whose message the staging does not keep"
                        ))
                    });
                }
                match v {
                    // TLC evaluates the next only where this one holds
                    V::C(CV::Bool(true)) => {}
                    V::C(CV::Bool(false)) => return ConstraintOutcome::Pruned,
                    v => {
                        return ConstraintOutcome::Found(Found::Refused(format!(
                            "a {kind} is not a constant boolean here: {v:?}"
                        )));
                    }
                }
            }
        }
    }
    ConstraintOutcome::Held
}

/// The error state `CONSTRAINT`s raise on the generated successor `state`, at `level`
fn constraint_error<'a>(
    g: &Gen<'a>,
    constraints: &[&'a Ast],
    state: BTreeMap<String, V>,
    level: i64,
) -> Found {
    match eval_constraints(
        g,
        "CONSTRAINT",
        constraints,
        Rc::new(state),
        BTreeMap::new(),
        level,
        rt::When::Successor,
    ) {
        ConstraintOutcome::Held | ConstraintOutcome::Pruned => Found::Nothing,
        ConstraintOutcome::Found(f) => f,
    }
}

/// The error `ACTION_CONSTRAINT`s raise on `(from, state)` at `level` (the level of `from`)
fn action_constraint_error<'a>(
    g: &Gen<'a>,
    constraints: &[&'a Ast],
    from: BTreeMap<String, V>,
    state: BTreeMap<String, V>,
    level: i64,
) -> Found {
    match eval_constraints(
        g,
        "ACTION_CONSTRAINT",
        constraints,
        Rc::new(from),
        state,
        level,
        rt::When::Next,
    ) {
        ConstraintOutcome::Held | ConstraintOutcome::Pruned => Found::Nothing,
        ConstraintOutcome::Found(f) => f,
    }
}

/// The error invariant `body` raises on `state`, at `level`
fn invariant_error<'a>(
    g: &Gen<'a>,
    body: &'a Ast,
    state: BTreeMap<String, V>,
    level: i64,
) -> Found {
    let mut cx = Cx {
        over: Some(Rc::new(state)),
        level: Some(level),
        when: rt::When::Successor,
        ..Default::default()
    };
    if let Err(m) = g.ev(&mut cx, &None, body) {
        return from_err(m);
    }
    if let Some(m) = cx.failed.take() {
        return Found::Error(m);
    }
    match cx
        .checks
        .iter()
        .find(|(c, k)| k.raises() && const_bool(c) != Some(true))
    {
        Some((c, _)) if const_bool(c).is_none() => {
            Found::Refused(format!("a check of the invariant is not constant: {c}"))
        }
        Some(_) => Found::Refused(
            "the invariant raises an error whose message the staging does not keep".into(),
        ),
        None => Found::Nothing,
    }
}
