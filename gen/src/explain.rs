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
    Invariant(String),
}

/// Reads `{"state": {var: TLA+ text}, "level": n, "site": "next" | "invariant", "invariant":
/// name}` from `input`, where `level` is the state's level in the behavior (1 for an initial
/// state), and writes `{"error": message | null, "refused": reason | null}` to `args.out`
pub fn explain_error(args: &Args, input: &Path) -> Result<()> {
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
    g.tlc_ints = args.tlc_ints;
    let req: Value = serde_json::from_str(&std::fs::read_to_string(input)?)?;
    let site = match req["site"].as_str() {
        Some("next") => Site::Next,
        Some("invariant") => Site::Invariant(
            req["invariant"]
                .as_str()
                .ok_or(eyre!("an invariant site names no invariant"))?
                .to_string(),
        ),
        other => bail!("unknown site {other:?}"),
    };
    let s = req["state"]
        .as_object()
        .ok_or(eyre!("no state in {}", input.display()))?;
    if s.len() != g.vars.len() || !g.vars.iter().all(|v| s.contains_key(v)) {
        bail!(
            "the state gives the variables {:?}, not the spec's {:?}",
            s.keys().collect::<Vec<_>>(),
            g.vars
        );
    }
    let models = model_values(&g);
    let mut state = BTreeMap::new();
    for v in &g.vars {
        let text = s[v]
            .as_str()
            .ok_or(eyre!("{v} is not given as TLA+ text"))?;
        let cv = parse_value(text, &models).map_err(|m| eyre!("{v}: {m}"))?;
        state.insert(v.clone(), V::C(cv));
    }
    let level = req["level"]
        .as_i64()
        .ok_or(eyre!("no level in {}", input.display()))?;
    let found = match site {
        Site::Next => {
            let next = match (&cfg.spec, &cfg.next) {
                (Some(spec), _) => g.spec_parts(spec).map_err(|m| eyre!(m))?.1,
                (None, Some(n)) => &g.defs.get(n.as_str()).ok_or(eyre!("no NEXT {n}"))?.body,
                (None, None) => bail!("the cfg names no NEXT"),
            };
            let named = |names: &[String], what: &str| {
                names
                    .iter()
                    .map(|n| g.cfg_def(n).map(|d| &d.body).ok_or(eyre!("no {what} {n}")))
                    .collect::<Result<Vec<_>>>()
            };
            let state_constraints = named(&cfg.constraints, "CONSTRAINT")?;
            let action_constraints = named(&cfg.action_constraints, "ACTION_CONSTRAINT")?;
            next_error(
                &g,
                next,
                &state_constraints,
                &action_constraints,
                state,
                level,
            )
        }
        Site::Invariant(n) => match g.defs.get(n.as_str()) {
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
/// branches, and then the first the CONSTRAINT, an ACTION_CONSTRAINT or fingerprinting raises
/// on a successor, in that order
fn next_error<'a>(
    g: &Gen<'a>,
    next: &'a Ast,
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
        no_family: true,
        ..Default::default()
    };
    let brs = match g.enumerate(next, &None, base) {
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
        // A's successor in `A \\cdot B` is not explored, so no ACTION_CONSTRAINT applies
        if !b.ghost {
            successors.push(b);
        }
    }
    for mut b in successors {
        // the CONSTRAINT reads the successor as a state, so its variables are the successor's
        let mut cx = Cx {
            assigns: b.assigns.clone(),
            primed: true,
            no_family: true,
            level: Some(level),
            when: rt::When::Successor,
            ..Default::default()
        };
        match holds(g, &mut cx, state_constraints, "a CONSTRAINT") {
            Ok(true) => {}
            Ok(false) => continue,
            Err(found) => return found,
        }
        // an ACTION_CONSTRAINT's unprimed variables are the source state's, even after a
        // composition, and its primed ones the successor's
        b.over = Some(state.clone());
        b.memo.clear();
        b.checks.clear();
        b.failed = None;
        match holds(g, &mut b, action_constraints, "an ACTION_CONSTRAINT") {
            Ok(true) => {}
            Ok(false) => continue,
            Err(found) => return found,
        }
        // TLC fingerprints a successor both keep, which evaluates any lazy \cap or \ in it
        if g.holds_lazy_sets(&b) {
            match g.materialize_assigned(&mut b) {
                Err(m) => return from_err(m),
                Ok(Some(why)) => return Found::Error(why),
                Ok(None) => {}
            }
        }
    }
    Found::Nothing
}

/// Whether the constraints `cs` all hold in `cx`, evaluated in order as TLC does, stopping at
/// the first that is false; what to report where one raises an error or is not constant
fn holds<'a>(g: &Gen<'a>, cx: &mut Cx, cs: &[&'a Ast], what: &str) -> Result<bool, Found> {
    for &c in cs {
        match g.ev(cx, &None, c) {
            Err(m) => return Err(from_err(m)),
            Ok(_) if cx.failed.is_some() => return Err(Found::Error(cx.failed.take().unwrap())),
            // TLC evaluates the next only where this one holds
            Ok(V::C(CV::Bool(true))) => {}
            Ok(V::C(CV::Bool(false))) => return Ok(false),
            Ok(v) => {
                return Err(Found::Refused(format!(
                    "{what} is not a constant boolean here: {v:?}"
                )));
            }
        }
    }
    Ok(true)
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
