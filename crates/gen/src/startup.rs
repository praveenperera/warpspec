//! Startup pass: `.cfg` validation, constant-level evaluation, `ASSUME`s, and `Gen` setup.

use crate::frontend::{OptionScope, Sources, Uses, has_module};
use crate::univ::Staged;
use crate::{Args, INIT_EVAL_ERROR, Rejected, config_error};
use crate::{act, alias, bundled, cfg, const_eval, fp64, level, liveness, meta, stage, univ};
use act::SpecTemporal;
use color_eyre::eyre::{Result, bail, eyre};
use stage::{Bind, Cx, Gen, V};
use std::cell::{LazyCell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;
use univ::Value;
use warpspec_sema::STANDARD_OPS;
use warpspec_sema::evaluation::{DefinitionSlot, Startup as Retention};
use warpspec_sema::liveness::{Setup, setup};
use warpspec_sema::overrides::{JavaOverride as Id, OverrideEffect};
use warpspec_syntax::lower::Intrinsic;
use warpspec_syntax::lower::{Ast, Def, Module};
use warpspec_syntax::resolved::Level;

/// The definition `n` resolves to for a cfg-named check: its written body when a
/// module-scoped override replaced it (`cfg_written`), else `g.cfg_def(n)`
pub(crate) fn cfg_def_written<'a>(
    g: &Gen<'a>,
    cfg_written: &'a HashMap<String, Arc<Def>>,
    n: &str,
) -> Option<&'a Def> {
    cfg_written.get(n).map(Arc::as_ref).or_else(|| g.cfg_def(n))
}

/// Checks the cfg's INVARIANTs as TLC does first of all the cfg's names
/// (`SpecProcessor.processConfigInvariants`), in the cfg's order: each must be defined; one
/// TLC bounds at constant level once the cfg's values and substitutions are in place was
/// evaluated at startup and must be TRUE; SANY must level any other's definition, or the one
/// the cfg substitutes for it, at most a state predicate
pub(crate) fn check_invariants(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Arc<Def>>,
    levels: &HashMap<String, Level>,
    startup: &StartupScope<'_>,
    held: &HashMap<String, cfg::Value>,
) -> Result<()> {
    for n in &cfg.invariants {
        if let Some(v) = held.get(n) {
            return Err(config_error(format!(
                "The invariant of {n} is equal to {v}"
            )));
        }
        let d = match g.cfg_binding(n) {
            act::CfgBinding::JavaMethod(op) => {
                return Err(config_error(format!(
                    "The invariant of {n} is equal to the Java method {op}"
                )));
            }
            act::CfgBinding::Skipped(m) => {
                bail!("INVARIANT {n}: defined in module {m}, which the generator skips");
            }
            act::CfgBinding::Undefined => {
                return Err(undefined_in_cfg("INVARIANT", n));
            }
            act::CfgBinding::Def(d) => cfg_written.get(n).map(Arc::as_ref).unwrap_or(d),
        };
        if !d.params.is_empty() {
            return Err(config_error(format!(
                "the INVARIANT {n} takes arguments, and TLC requires one that takes none"
            )));
        }
        if let Some(value) = startup.binding(g, n).value(g) {
            constant_value("invariant", n, value)?;
            continue;
        }
        let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        if levels.get(r).is_some_and(|l| *l >= Level::Action) {
            return Err(Rejected::InvariantLevel {
                invariant: n.clone(),
            }
            .into());
        }
    }
    Ok(())
}

/// Checks the cfg's INIT and NEXT as TLC does after its INVARIANTs
/// (`SpecProcessor.processConfigInitAndNext`): each must be defined, take no arguments and
/// not be a value, which a cfg value, a `<-` of a constant the cfg gives one, or a definition
/// TLC computes at constant level at startup each makes it
pub(crate) fn check_init_next(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Arc<Def>>,
    startup: &StartupScope<'_>,
) -> Result<()> {
    for (what, kind, n) in [
        ("INIT", "initial predicate", &cfg.init),
        ("NEXT", "next state action", &cfg.next),
    ] {
        let Some(n) = n else { continue };
        match g.cfg_binding(n) {
            act::CfgBinding::JavaMethod(_) => {
                return Err(config_error(format!(
                    "The {kind} {n} cannot be a constant."
                )));
            }
            act::CfgBinding::Skipped(m) => {
                bail!("{what} {n}: defined in module {m}, which the generator skips");
            }
            act::CfgBinding::Def(_) | act::CfgBinding::Undefined => {}
        }
        let val_target = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        let given = |x: &str| cfg.constants.iter().any(|(c, _)| c == x);
        let constant =
            given(val_target) || matches!(startup.binding(g, n).value(g), Some(Startup::Value(_)));
        if constant {
            return Err(config_error(format!(
                "The {kind} {n} cannot be a constant."
            )));
        }
        let Some(d) = cfg_def_written(g, cfg_written, n) else {
            return Err(undefined_in_cfg(what, n));
        };
        if !d.params.is_empty() {
            return Err(config_error(format!(
                "TLC requires {kind} not to take any argument, but one was given: {n}"
            )));
        }
    }
    Ok(())
}

/// Checks the cfg's SPECIFICATION as TLC does after its INVARIANTs and before its PROPERTYs
/// (`SpecProcessor.processConfig`): TLC refuses one it holds a value for, a cfg value or a
/// constant it computes at startup, with that value, and else requires a definition taking
/// no arguments
pub(crate) fn check_specification(
    g: &Gen,
    cfg: &cfg::Base,
    startup: &StartupScope<'_>,
) -> Result<()> {
    let Some(s) = &cfg.spec else { return Ok(()) };
    match g.cfg_binding(s) {
        act::CfgBinding::JavaMethod(op) => {
            return Err(config_error(format!(
                "The value of {s} is equal to the Java method {op}"
            )));
        }
        act::CfgBinding::Skipped(m) => {
            bail!("SPECIFICATION {s}: defined in module {m}, which the generator skips");
        }
        act::CfgBinding::Def(_) | act::CfgBinding::Undefined => {}
    }
    let val_target = g.subst.get(s.as_str()).map_or(s.as_str(), String::as_str);
    if let Some(v) = cfg
        .constants
        .iter()
        .find(|(c, _)| c == val_target)
        .map(|(_, v)| v)
    {
        return Err(config_error(format!("The value of {s} is equal to {v}")));
    }
    if let Some(value) = startup.binding(g, s).value(g) {
        match value {
            Startup::Value(v) => {
                return Err(config_error(format!("The value of {s} is equal to {v}")));
            }
            Startup::Error(m) => {
                return Err(Rejected::Init(format!(
                    "{INIT_EVAL_ERROR}: evaluating the SPECIFICATION {s} raises TLC's error{m}"
                ))
                .into());
            }
            Startup::Unknown => {}
        }
    }
    let Some(d) = g.cfg_def(s) else {
        return Err(undefined_in_cfg("SPECIFICATION", s));
    };
    if !d.params.is_empty() {
        return Err(config_error(format!(
            "TLC requires {s} not to take any argument."
        )));
    }
    Ok(())
}

/// What TLC does with a behavior that has no next-state action: it refuses the cfg when it
/// has invariants to check on states, and otherwise computes the initial states and stops at
/// the first step, which the generator does not reproduce
pub(crate) fn missing_next(cfg: &cfg::Base) -> color_eyre::Report {
    if cfg.invariants.is_empty() {
        eyre!("the cfg gives no next-state action, where TLC stops at the first step")
    } else {
        config_error("The configuration file did not specify the next state predicate.")
    }
}

/// Checks the cfg's CONSTRAINTs and ACTION_CONSTRAINTs as TLC does after its PROPERTYs
/// (`SpecProcessor.processModelConstraints`, `processActionConstraints`): each must be
/// TRUE where TLC holds a value for it, a cfg value or a constant TLC computes at startup,
/// or else a definition taking no arguments. A standard operator is a Java method to TLC,
/// which is no constraint whatever value the cfg gives it
pub(crate) fn check_constraints(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Arc<Def>>,
    startup: &StartupScope<'_>,
) -> Result<()> {
    let value = |n: &str| cfg.constants.iter().find(|(c, _)| c == n).map(|(_, v)| v);
    for (what, names) in [
        ("constraint", &cfg.constraints),
        ("action constraint", &cfg.action_constraints),
    ] {
        for n in names {
            let has = |v: &dyn std::fmt::Display| {
                config_error(format!("The {what} of {n} is equal to {v}"))
            };
            let d = match g.cfg_binding(n) {
                act::CfgBinding::JavaMethod(op) => {
                    return Err(has(&format!("the Java method {op}")));
                }
                act::CfgBinding::Skipped(m) => {
                    bail!("{what} {n}: defined in module {m}, which the generator skips");
                }
                act::CfgBinding::Def(d) => Some(cfg_written.get(n).map(Arc::as_ref).unwrap_or(d)),
                act::CfgBinding::Undefined => None,
            };
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            if let Some(v) = value(r) {
                if *v != cfg::Value::Bool(true) {
                    return Err(has(v));
                }
                continue;
            }
            if d.is_some_and(|d| !d.params.is_empty()) {
                return Err(config_error(format!(
                    "TLC requires {what} not to take any argument, but one was given: {n}"
                )));
            }
            if let Some(Startup::Value(c)) = startup.binding(g, n).value(g)
                && c != Value::Bool(true)
            {
                return Err(has(&c));
            }
        }
    }
    Ok(())
}

/// Refuses the PROPERTYs as TLC does before it checks the ASSUMEs: a `\A` over an empty
/// domain where TLC splits them as it reads the cfg, a tautology or a constant part that fails
/// to evaluate as it builds the liveness tableau. A PROPERTY the liveness pass cannot take
/// is left to it
pub(crate) fn check_tableau(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Arc<Def>>,
    startup_true: &HashSet<&str>,
    spec_temporal: &[SpecTemporal],
    skip_liveness: bool,
) -> Result<()> {
    // TLC evaluates the formulas' constant parts once as it builds the tableau, so what they
    // print stands before it refuses one, as `PrintT("a") \/ <>P` prints and is a tautology
    const FRAME: &str = "the liveness tableau";
    g.builtins.enter(const_eval::FrameKind::Tableau, FRAME);
    let r = tableau(
        g,
        cfg,
        cfg_written,
        startup_true,
        spec_temporal,
        skip_liveness,
    );
    g.builtins.leave(true, FRAME).map_err(|m| eyre!(m))?;
    r
}

/// `check_tableau` inside the frame that keeps what the tableau prints
fn tableau(
    g: &Gen,
    cfg: &cfg::Base,
    cfg_written: &HashMap<String, Arc<Def>>,
    startup_true: &HashSet<&str>,
    spec_temporal: &[SpecTemporal],
    skip_liveness: bool,
) -> Result<()> {
    let temporal = temporal_properties(g, cfg, cfg_written, startup_true);
    // TLC builds the tableau, and so reads the SPECIFICATION's temporal conjuncts, only where
    // some PROPERTY has a conjunct it checks there (`Spec.livenessIsTrue`)
    let builds = temporal
        .iter()
        .any(|(_, d)| liveness::Live::has_temporal_conjunct(g, &d.body, &None));
    if !builds {
        return Ok(());
    }
    // a translation error in any assumption precedes a refusal to lower the assumptions
    let simulating = matches!(g.builtins.run_mode(), const_eval::RunMode::Simulate { .. });
    let unsupported = spec_temporal.iter().find_map(|t| match t {
        SpecTemporal::Unsupported(_, why) => Some(why),
        SpecTemporal::Fair(_) => None,
    });
    let mut live = liveness::Live::classifying();
    let mut whole = true;
    for item in setup(spec_temporal, &temporal) {
        match item {
            Setup::Assumption(t) => {
                if !skip_liveness
                    && let Some(s) = &cfg.spec
                    && let Some(error) = liveness::Live::tlc_error_in(g, t.ast())
                {
                    return Err(Rejected::Temporal {
                        property: s.clone(),
                        error,
                    }
                    .into());
                }
            }
            Setup::Property((n, d)) => {
                if let Some(why) = unsupported {
                    bail!("{why}");
                }
                if skip_liveness {
                    return Ok(());
                }
                let classified = live.property(g, n, &d.body, &None);
                if let Some((property, error)) = live.tlc_error.take() {
                    return Err(Rejected::Temporal { property, error }.into());
                }
                if let Err(why) = classified {
                    if simulating {
                        bail!("{why}");
                    }
                    whole = false;
                }
            }
        }
    }
    // ModelChecker rejects zero liveness checkers. Simulator still checks
    // assumptions and walks traces. Both reject an empty bounded universal
    // earlier, when SpecProcessor splits the configured properties
    if !simulating && whole && live.tautology() {
        return Err(Rejected::Tautology.into());
    }
    if liveness::Live::exceeds_tlc_dnf_limit(g, spec_temporal) {
        let prop = cfg
            .spec
            .clone()
            .or_else(|| cfg.properties.first().cloned())
            .unwrap_or_else(|| "SPECIFICATION".to_string());
        return Err(Rejected::Temporal {
            property: prop,
            error: liveness::TableauError::Eval(warpspec_sema::liveness::DNF_ERROR.into()),
        }
        .into());
    }
    Ok(())
}

/// The cfg's PROPERTYs TLC builds its tableau from: those it did not drop as TRUE at startup,
/// taking no arguments and no `[]P` of a state predicate, which it checks as an invariant
pub(crate) fn temporal_properties<'a>(
    g: &Gen<'a>,
    cfg: &'a cfg::Base,
    cfg_written: &'a HashMap<String, Arc<Def>>,
    startup_true: &HashSet<&str>,
) -> Vec<(&'a String, &'a Def)> {
    cfg.properties
        .iter()
        .filter(|n| !startup_true.contains(n.as_str()))
        .filter_map(|n| Some((n, cfg_def_written(g, cfg_written, n)?)))
        .filter(|(n, d)| {
            d.params.is_empty() && !g.boxed_state_preds(n, &d.body, &mut Vec::new(), 0)
        })
        .collect()
}

/// Checks that the spec defines every remaining operator the cfg names, after INVARIANTs,
/// INIT/NEXT, SPECIFICATION and PROPERTYs have been checked in TLC's order, and before any
/// ASSUME is evaluated
pub(crate) fn check_cfg_names(g: &Gen, cfg: &cfg::Base) -> Result<()> {
    let mut named: Vec<(&str, &String)> = Vec::new();
    for (what, ns) in [
        ("SPECIFICATION", cfg.spec.as_slice()),
        ("INIT", cfg.init.as_slice()),
        ("NEXT", cfg.next.as_slice()),
        ("CONSTRAINT", &cfg.constraints[..]),
        ("ACTION_CONSTRAINT", &cfg.action_constraints[..]),
        ("SYMMETRY", cfg.symmetry.as_slice()),
        ("POSTCONDITION", &cfg.postconditions[..]),
        ("_POSSIBLE", &cfg.possible[..]),
        ("_RL_REWARD", cfg.rl_reward.as_slice()),
    ] {
        named.extend(ns.iter().map(|n| (what, n)));
    }
    for (what, n) in named {
        // TLC reads a constraint the cfg gives a value by that value (`Spec.getConstraints`),
        // which `check_constraints` checks in its turn
        let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        if matches!(what, "CONSTRAINT" | "ACTION_CONSTRAINT")
            && cfg.constants.iter().any(|(c, _)| c == r)
        {
            continue;
        }
        if what == "_RL_REWARD" && cfg.constants.iter().any(|(c, _)| c == r) {
            return Err(config_error(format!(
                "The rlreward {n} cannot be a constant."
            )));
        }
        match g.cfg_binding(n) {
            act::CfgBinding::Def(d) => {
                // TLC's `SpecProcessor.processRLReward` requires an operator definition (not a
                // constant value override) of arity 0 at startup
                if what == "_RL_REWARD" {
                    if matches!(&d.body, Ast::Ident(v) if cfg::is_def_value_name(v)) {
                        return Err(config_error(format!(
                            "The rlreward {n} cannot be a constant."
                        )));
                    }
                    if !d.params.is_empty() {
                        return Err(config_error(format!(
                            "The rlreward {n} specified in the configuration file\nmust have arity 0."
                        )));
                    }
                }
            }
            // CONSTRAINT and ACTION_CONSTRAINT report Java methods in TLC's order
            act::CfgBinding::JavaMethod(_)
                if matches!(what, "CONSTRAINT" | "ACTION_CONSTRAINT") => {}
            act::CfgBinding::JavaMethod(op) => {
                return Err(config_error(format!(
                    "The {what} {n} is equal to the Java method {op}"
                )));
            }
            act::CfgBinding::Skipped(m) => {
                bail!("{what} {n}: defined in module {m}, which the generator skips");
            }
            act::CfgBinding::Undefined => return Err(undefined_in_cfg(what, n)),
        }
    }
    Ok(())
}

/// TLC's error for a name the cfg's section `section` gives that the spec does not define
/// (`EC.TLC_CONFIG_SPECIFIED_NOT_DEFINED`), which names the section as TLC does
pub(crate) fn undefined_in_cfg(section: &str, name: &str) -> color_eyre::Report {
    let what = match section {
        "SPECIFICATION" => "name",
        "INIT" => "initial predicate",
        "NEXT" => "next state action",
        "PROPERTY" => "property",
        "INVARIANT" => "invariant",
        "CONSTRAINT" => "constraint",
        "ACTION_CONSTRAINT" => "action constraint",
        "SYMMETRY" => "symmetry function",
        "POSTCONDITION" => "post condition",
        "_POSSIBLE" => "possible",
        "_RL_REWARD" => "rlreward",
        other => other,
    };
    config_error(format!(
        "The {what} {name} specified in the configuration file\nis not defined in the specification."
    ))
}

/// Checks the structural SANY rules on the cfg's `_POSSIBLE` predicates before startup
/// evaluation runs: no name twice, and none declared LOCAL in the root module
pub(crate) fn check_possible_syntax(cfg: &cfg::Base, root_locals: &HashSet<String>) -> Result<()> {
    for (i, n) in cfg.possible.iter().enumerate() {
        // TLC generates one definition per name, which SANY rejects as a redefinition, in a
        // module that extends the root one and so does not see its LOCAL definitions
        let analysis = |why: &str| -> color_eyre::Report {
            Rejected::Spec(format!(
                "{}: _POSSIBLE {why}",
                warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED
            ))
            .into()
        };
        if cfg.possible[..i].contains(n) {
            return Err(analysis(&format!("names {n} twice")));
        }
        if root_locals.contains(n) {
            return Err(analysis(&format!(
                "names {n}, which the root module defines LOCAL"
            )));
        }
    }
    Ok(())
}

/// Checks the cfg's `_POSSIBLE` predicates after startup constant evaluation, as TLC does in
/// `SpecProcessor.processConfigPossible` (before ASSUMEs): each names an operator without
/// parameters below temporal level that is no constant. A state-level one beside an
/// ACTION_CONSTRAINT is refused, as TLC counts it on the successors the ACTION_CONSTRAINT
/// prunes, which the search that counts them never sees
pub(crate) fn check_possible_values(
    g: &Gen,
    cfg: &cfg::Base,
    levels: &HashMap<String, Level>,
) -> Result<()> {
    for n in &cfg.possible {
        let op = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        let def = g.defs.get(op);
        if def.is_some_and(|d| !d.params.is_empty()) {
            return Err(config_error(format!(
                "TLC requires possible not to take any argument, but one was given: {n}"
            )));
        }
        // TLC replaces each constant definition by its value at startup, then rejects a
        // value; a cfg value is one, while a numeral or string literal stays a definition,
        // as does one whose evaluation fails, and `n <- m` binds n to m's definition, which
        // that replacement never reaches; evaluating by identifier reuses any startup memo so
        // earlier prints are neither dropped nor repeated
        let constant = g.consts.contains_key(op)
            || (op == n.as_str()
                && levels.get(op) == Some(&Level::Constant)
                && def.is_some_and(|d| {
                    if matches!(d.body, Ast::Num(_) | Ast::Str(_)) {
                        return false;
                    }
                    let mut cx = Cx::on("s");
                    matches!(
                        g.ev(&mut cx, &None, &Ast::Ident(op.to_string())),
                        Ok(V::C(c)) if !<Gen>::unnormalizable(&c)
                    ) && cx.checks.is_empty()
                }));
        if constant {
            return Err(config_error(format!(
                "The possible {n} cannot be a constant."
            )));
        }
        let level = levels.get(op).copied().unwrap_or(Level::State);
        if level == Level::Temporal {
            return Err(config_error(format!(
                "The possible of {n} is equal to a temporal formula; only state- and action-level predicates are supported"
            )));
        }
        if level < Level::Action && !cfg.action_constraints.is_empty() {
            bail!(
                "_POSSIBLE {n} is a state predicate beside an ACTION_CONSTRAINT: TLC counts it on the successors the ACTION_CONSTRAINT prunes, which warpspec's search does not see; remove the ACTION_CONSTRAINT or the _POSSIBLE entry"
            );
        }
    }
    Ok(())
}

/// The cfg's invariants and constraints as names, which `checked` hands out for one TLC
/// computes once at startup
pub(crate) fn checked_names(cfg: &cfg::Base) -> HashMap<String, Ast> {
    cfg.invariants
        .iter()
        .chain(&cfg.constraints)
        .chain(&cfg.action_constraints)
        .map(|n| (n.clone(), Ast::Ident(n.clone())))
        .collect()
}

/// What is evaluated to check the cfg's invariant or constraint `n`: its written body when a
/// module-scoped override replaced it, its name when TLC computes it once at startup
/// (`Gen::startup`), so its value is read and what it printed is not printed again for each
/// state, else its body; none for an undefined one
pub(crate) fn checked<'a>(
    g: &Gen<'a>,
    cfg_written: &'a HashMap<String, Arc<Def>>,
    named: &'a HashMap<String, Ast>,
    n: &str,
) -> Option<&'a Ast> {
    if let Some(d) = cfg_written.get(n) {
        return Some(&d.body);
    }
    if g.startup.iter().any(|s| s == n) {
        return named.get(n);
    }
    g.cfg_def(n).map(|d| &d.body)
}

/// TLC's error on the first state it would explore when the SPECIFICATION has no
/// `[][Next]_v` (TLC_STATES_AND_NO_NEXT_ACTION, its exit 75)
pub(crate) const NO_NEXT: &str = "No next state actions defined to generate successor states from.";

/// The SPECIFICATION's state predicates as one Init and its scope. A constant TLC computed at
/// startup is dropped when TRUE and refused otherwise, as TLC's `processConfigSpec` does;
/// predicates from different scopes are conjoined through names bound to each in its own
pub(crate) fn spec_inits<'a>(
    g: &Gen<'a>,
    levels: &HashMap<String, Level>,
    leaves: Vec<act::Scoped<'a>>,
) -> Result<Option<act::Scoped<'a>>> {
    let mut kept = Vec::new();
    for (a, env) in leaves {
        if let Ast::Ident(n) = a
            && stage::lookup(&env, n).is_none()
        {
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            let value = match g.consts.get(n.as_str()) {
                Some(c) => Some(c.clone()),
                None => match g.defs.get(r) {
                    Some(d)
                        if d.params.is_empty()
                            && (levels.get(r) == Some(&Level::Constant)
                                || !above_constant(g, &d.body)) =>
                    {
                        match definition_value(g, n, &d.body) {
                            Startup::Value(v) => Some(v),
                            _ => None,
                        }
                    }
                    _ => None,
                },
            };
            match value {
                Some(Value::Bool(true)) => continue,
                Some(Value::Bool(false)) => {
                    return Err(config_error(format!(
                        "The spec is trivially false because {n} is false."
                    )));
                }
                Some(v) => {
                    return Err(config_error(format!(
                        "The operator {n}, which equals {v}, cannot be used as a spec"
                    )));
                }
                None => {}
            }
        }
        kept.push((a, env));
    }
    Ok(conjoin_inits(&g.round.frames, kept))
}

/// The conjunction TLC builds from a SPECIFICATION's state predicates as its Init, or None
/// when it has none
pub(crate) fn conjoin_inits<'a>(
    frames: &stage::Frames,
    mut kept: Vec<act::Scoped<'a>>,
) -> Option<act::Scoped<'a>> {
    match kept.len() {
        0 => None,
        1 => kept.pop(),
        // the generator runs once per model, so leaking the joined Init is free
        _ if kept.iter().all(|(_, e)| e.is_none()) => Some((
            Box::leak(Box::new(Ast::And(
                kept.into_iter().map(|(a, _)| a.clone()).collect(),
            ))),
            None,
        )),
        _ => {
            let mut env = None;
            let mut names = Vec::new();
            for (k, (a, e)) in kept.into_iter().enumerate() {
                // no TLA+ source can write the name, so it shadows nothing
                let n = format!("(SPECIFICATION conjunct {k})");
                env = frames.bind(&env, &n, Bind::Lazy(a, e, stage::LazyFrom::Action));
                names.push(Ast::Ident(n));
            }
            Some((Box::leak(Box::new(Ast::And(names))), env))
        }
    }
}

/// What evaluating a constant-level definition once, as TLC does at startup, gives
pub(crate) enum Startup {
    /// Its value
    Value(Value),
    /// TLC's error evaluating it, as a suffix for the message that reports it
    Error(String),
    /// A value the generator does not hold as a constant, left to the search
    Unknown,
}

pub(crate) fn startup_value(g: &Gen, body: &Ast) -> Startup {
    startup_value_at(g, body, false)
}

/// [`startup_value`], before TLC fingerprints the first initial state where `pre_fingerprint`:
/// TLC caches no constant definition whose evaluation fails at startup, so a CONSTRAINT's
/// error is raised on the first initial state, where whether a constant function is
/// normalized depends on the initial states. An error that read one as unnormalized is left
/// to the initial states' staging, which knows that
pub(crate) fn startup_value_at(g: &Gen, body: &Ast, pre_fingerprint: bool) -> Startup {
    let mut cx = Cx {
        pre_fingerprint,
        ..Default::default()
    };
    let norms = g.snap_fn_norms();
    let lazy_reads = g.lazy_global_reads.get();
    let r = g.ev(&mut cx, &None, body);
    let raised = matches!(&r, Err(m) if m.is_tlc_error()) || cx.always_raises().is_some();
    if pre_fingerprint && raised && g.lazy_global_reads.get() != lazy_reads {
        g.restore_fn_norms(norms);
        return Startup::Unknown;
    }
    match r {
        Err(m) if m.is_tlc_error() => Startup::Error(format!(": {}", m.message())),
        // a constant's guards fold away, so an error check that is simply false, such as
        // `Assert(FALSE, msg)`'s, is one TLC raises evaluating it
        _ if cx.always_raises().is_some() => Startup::Error(String::new()),
        Ok(v)
            if cx.checks.is_empty()
                && let Some(c) = g.const_cv(&v) =>
        {
            g.promote_unconditional_fn_norms(&cx);
            Startup::Value(c)
        }
        _ => Startup::Unknown,
    }
}

/// How TLC's `defns` table resolves cfg-named operators at startup (`SpecProcessor`)
pub(crate) struct StartupScope<'a> {
    /// Declared constants and module-scoped overrides, which TLC keeps as definitions rather
    /// than pre-computed startup values unless replaced by a cfg value or built-in `<-`
    pub(crate) held: HashSet<&'a str>,
    /// Names substituted via `n <- TRUE | FALSE | BOOLEAN | STRING`, which TLC stores directly
    /// as built-in values in `defns`
    pub(crate) builtin_substs: &'a HashSet<String>,
}

/// Classification of what TLC's `defns` table holds for a cfg-named operator at startup
pub(crate) enum StartupBinding<'a> {
    /// Built-in constant supplied via `<-`, stored directly as a value in `defns`
    Builtin(&'a Ast),
    /// Direct, unsubstituted constant-level definition TLC computes once at startup
    ConstantDef(&'a Def),
    /// Definition supplied via `<-` (`Other <- K`), stored as `K`'s `OpDefNode` and evaluated
    /// on states or behaviors rather than treated as a startup cfg value
    SubstitutedDef,
    /// Any other definition evaluated on states or behaviors (non-constant, numeral/string
    /// literal, declared constant, or module-scoped override)
    StateDef,
}

/// The cfg reads a completed fold without repeating its body after checker creation
fn definition_value(g: &Gen, n: &str, body: &Ast) -> Startup {
    if let Some(value) = g.memo.borrow().get(n) {
        return Startup::Value(value.clone());
    }
    if matches!(
        g.startup_done.borrow().get(n),
        Some(alias::StartupDef::Retry)
    ) {
        return Startup::Unknown;
    }
    startup_value(g, body)
}

impl StartupBinding<'_> {
    /// The startup value of a cfg binding, absent for per-use definitions
    pub(crate) fn value(self, g: &Gen) -> Option<Startup> {
        match self {
            Self::Builtin(body) => Some(startup_value(g, body)),
            Self::ConstantDef(d) => Some(definition_value(g, &d.name, &d.body)),
            Self::SubstitutedDef | Self::StateDef => None,
        }
    }
}

impl StartupScope<'_> {
    /// Classifies `n` as TLC binds it at startup: a built-in `<-` is stored as a value even
    /// when `n` is a declared constant; any other `<-` supplies a spec definition evaluated on
    /// states; an unsubstituted, non-literal constant-level definition not in `held` is computed
    /// once at startup
    pub(crate) fn binding<'g>(&self, g: &'g Gen<'g>, n: &str) -> StartupBinding<'g> {
        if let Some(r) = g.subst.get(n) {
            if self.builtin_substs.contains(n)
                && let Some(d) = g.defs.get(r.as_str())
            {
                return StartupBinding::Builtin(&d.body);
            }
            return StartupBinding::SubstitutedDef;
        }
        if self.held.contains(n) {
            return StartupBinding::StateDef;
        }
        let Some(d) = g.defs.get(n) else {
            return StartupBinding::StateDef;
        };
        // TLC leaves a numeral or string literal a definition, which it evaluates on states
        let literal = matches!(d.body, Ast::Num(_) | Ast::Str(_));
        if !literal && d.params.is_empty() && level::Levels(g).name_bound(n) == Level::Constant {
            StartupBinding::ConstantDef(d)
        } else {
            StartupBinding::StateDef
        }
    }
}

/// Checks each cfg PROPERTY in cfg order (`SpecProcessor.processConfigProps`), before cfg
/// constraints are checked and before building the liveness tableau: undefined, Java method,
/// constant value other than TRUE, parameterized, refused conjunct, and `\A` over an empty
/// domain (exit 77). Returns the PROPERTYs found TRUE at startup, which TLC drops before the
/// tableau
pub(crate) fn check_properties<'c>(
    g: &Gen,
    cfg: &'c cfg::Base,
    cfg_written: &HashMap<String, Arc<Def>>,
    startup: &StartupScope<'_>,
    held: &HashMap<String, cfg::Value>,
    skip_liveness: bool,
) -> Result<HashSet<&'c str>> {
    let mut startup_true = HashSet::new();
    for n in &cfg.properties {
        if let Some(v) = held.get(n) {
            return Err(config_error(format!("The property of {n} is equal to {v}")));
        }
        match g.cfg_binding(n) {
            act::CfgBinding::JavaMethod(op) => {
                return Err(config_error(format!(
                    "The property of {n} is equal to the Java method {op}"
                )));
            }
            act::CfgBinding::Skipped(m) => {
                bail!("PROPERTY {n}: defined in module {m}, which the generator skips");
            }
            act::CfgBinding::Undefined => {
                return Err(undefined_in_cfg("PROPERTY", n));
            }
            act::CfgBinding::Def(_) => {}
        }
        // TLC checks at startup only a direct constant definition or built-in substitution;
        // a declared constant or a definition supplied via `<-` is checked on states
        let folded = startup.binding(g, n).value(g);
        if let Some(value @ Startup::Value(_)) = folded {
            if constant_value("property", n, value)? {
                startup_true.insert(n.as_str());
            }
            continue;
        }
        let Some(d) = cfg_def_written(g, cfg_written, n) else {
            continue;
        };
        if !d.params.is_empty() {
            return Err(config_error(format!(
                "the PROPERTY {n} takes arguments, and TLC refuses that (\"TLC requires {n} not to take any argument\")"
            )));
        }
        // TLC splits the property's conjunctions as it reads it, at any level, and refuses a
        // zero-argument conjunct it holds as a value other than TRUE
        let value = |m: &str| {
            if let Some(v) = held.get(m) {
                return Some(cfg_cv(&g.order, v));
            }
            if g.java_methods.contains_key(m)
                && let Some((_, v)) = cfg.constants.iter().find(|(c, _)| c == m)
            {
                return Some(cfg_cv(&g.order, v));
            }
            // TLC computes each constant-level definition with no `<-` once, at startup, a
            // numeral or string too, and the walk reads that value
            let value = match startup.binding(g, m) {
                StartupBinding::StateDef if !startup.held.contains(m) => g
                    .defs
                    .get(m)
                    .filter(|d| d.params.is_empty() && matches!(d.body, Ast::Num(_) | Ast::Str(_)))
                    .map(|d| startup_value(g, &d.body)),
                b => b.value(g),
            }?;
            match value {
                Startup::Value(c) => Some(c),
                _ => None,
            }
        };
        match liveness::Live::refused_conjunct(g, &d.body, &None, &value) {
            None => {}
            Some(liveness::Refused::False(m)) => {
                return Err(config_error(format!(
                    "The spec is trivially false because {m} is false."
                )));
            }
            Some(liveness::Refused::Equals(m, v)) => {
                return Err(config_error(format!(
                    "The operator {m}, which equals {v},\ncannot be used as a property"
                )));
            }
            Some(liveness::Refused::Domain(error)) => {
                return Err(Rejected::Temporal {
                    property: n.to_string(),
                    error,
                }
                .into());
            }
            Some(liveness::Refused::EmptyForall) => {
                if !skip_liveness {
                    return Err(Rejected::Tautology.into());
                }
                continue;
            }
        }
        // a failed fold leaves the definition in place for processConfigProps
        if let Some(error @ Startup::Error(_)) = folded {
            constant_value("property", n, error)?;
        }
        if !skip_liveness
            && !g.boxed_state_preds(n, &d.body, &mut Vec::new(), 0)
            && liveness::Live::empty_forall(g, &d.body, &None)
        {
            return Err(Rejected::Tautology.into());
        }
    }
    Ok(startup_true)
}

/// Refuses the constant-level INVARIANT or PROPERTY `n` whose value TLC computed at startup
/// and found not TRUE ("The invariant of Inv is equal to FALSE"), or failed to compute; true
/// where it is TRUE
fn constant_value(what: &str, n: &str, value: Startup) -> Result<bool> {
    match value {
        Startup::Value(Value::Bool(true)) => Ok(true),
        // TLC holds any constant value in place of the definition and refuses one that is not
        // TRUE, a value that is no Boolean too
        Startup::Value(c) => Err(config_error(format!("The {what} of {n} is equal to {c}"))),
        // TLC raises the error evaluating it at startup, before any successor
        Startup::Error(m) => Err(Rejected::Init(format!(
            "{INIT_EVAL_ERROR}: evaluating the {what} {n} raises TLC's error{m}"
        ))
        .into()),
        _ => Ok(false),
    }
}

/// Only model generation must hand search writes to the ordered interpreter before
/// startup commits output. A replay has no search to hand off
pub(crate) fn check_search_writers(g: &Gen, cfg: &cfg::Base) -> Result<()> {
    let mut writers = g.startup.iter().cloned().map(|n| (n, false)).collect();
    for root in cfg.search_roots() {
        if reaches_act(root, g, &mut writers, |n| {
            startup_action(n).is_some_and(Id::runtime_writer)
        }) {
            bail!("{root} writes a file during search and requires ordered interpreter evaluation");
        }
    }
    Ok(())
}

/// Computes the constant definitions TLC computes as it processes the spec, before it reads
/// the cfg's INVARIANTs and long before the ASSUMEs, so what they print, draw and write comes
/// first; one it cannot compute is computed at its use instead. TLC's order is the spec's
/// extended modules, then each external `-postCondition` option module (appended to the root
/// module's EXTENDS list), then the root module's own definitions; within each module, the
/// definitions the cfg substitutes for its constants come before its own (`startup_plan`).
/// It also computes each definition that makes strings (`makes_strings`), so they take TLC's
/// intern order before `Gen::close_startup` fixes the model's order of names
pub(crate) fn run_startup<'a>(
    g: &Gen<'a>,
    modules: &'a [Module],
    option_scopes: &'a [OptionScope],
    opt_gens: &mut [Gen<'a>],
) -> Result<PerUseRefusals> {
    let split = modules.len().saturating_sub(1);
    let (ext_modules, root_modules) = modules.split_at(split);
    let mut per_use = PerUseRefusals(Vec::new());
    let ext = startup_plan(g, modules, ext_modules, &mut per_use).map_err(|m| eyre!(m))?;
    let root = startup_plan(g, modules, root_modules, &mut per_use).map_err(|m| eyre!(m))?;
    *g.startup_pending.borrow_mut() = g
        .defs
        .iter()
        .filter(|(_, d)| d.params.is_empty())
        .map(|(n, _)| n.clone())
        .collect();
    let evaluate = |step: StartupStep<'_>| {
        let (n, slot) = match step {
            StartupStep::Substitute { by } => (by, DefinitionSlot::Replacement),
            StartupStep::Define { name, slot, .. } => (name, slot),
        };
        // a slot stores only its target. Dependencies later in the walk stay pending
        g.startup_pending.borrow_mut().remove(n);
        if matches!(step, StartupStep::Define { compute: false, .. }) {
            return Ok(());
        }
        if g.defs.get(n).is_some_and(|d| g.io_env_body(&d.body)) {
            return g.builtins.load_environment().map_err(|m| eyre!(m));
        }
        g.builtins.set_startup(true);
        g.builtins
            .set_substituting(matches!(step, StartupStep::Substitute { .. }));
        let shaped = alias::eval_one_startup(g, n, slot).is_some()
            || g.startup_done.borrow().contains_key(n);
        let evaluated = if shaped {
            matches!(
                g.startup_done.borrow().get(n),
                Some(alias::StartupDef::Cached(_))
            )
        } else {
            let mut cx = Cx::default();
            if g.ev(&mut cx, &None, &Ast::Ident(n.to_string())).is_ok() {
                g.promote_unconditional_fn_norms(&cx);
                cx.checks.is_empty()
            } else {
                false
            }
        };
        g.builtins.set_substituting(false);
        g.builtins.set_startup(false);
        check_startup_inputs(g, n, evaluated)
    };
    ext.into_iter().try_for_each(evaluate)?;
    if !option_scopes.is_empty() {
        run_option_startup(g, option_scopes, opt_gens)?;
    }
    root.into_iter().try_for_each(evaluate)?;
    g.startup_pending.borrow_mut().clear();
    g.builtins.check_draw_order().map_err(|m| eyre!(m))?;
    Ok(per_use)
}

/// A pure definition that fails can wait for its first use. If evaluation
/// might have missed a file write, even an unused definition can change
/// the outcome of a later assumption. Never retry a partially executed body
fn check_startup_inputs(g: &Gen, name: &str, evaluated: bool) -> Result<()> {
    g.builtins.check_startup_records().map_err(|m| eyre!(m))?;
    if !evaluated && reaches_act(name, g, &mut HashMap::new(), may_write) {
        bail!("cannot establish the file writes of startup definition {name}");
    }
    Ok(())
}

/// The refusals of substitutions above constant level that print or touch a file for a
/// constant the spec reads, which TLC computes anew at each use. They stand only once
/// `check_substitutes` finds TLC accepts the substitution, since one TLC cannot compute at
/// startup, such as `PrintT(x)`, is TLC's own error first
#[must_use]
pub(crate) struct PerUseRefusals(Vec<String>);

impl PerUseRefusals {
    /// Refuses the model by the first of them, if any
    pub(crate) fn check(self) -> Result<()> {
        match self.0.into_iter().next() {
            Some(m) => Err(eyre!(m)),
            None => Ok(()),
        }
    }
}

/// One step of TLC's startup (`SpecProcessor.processConstantDefns`)
#[derive(Clone, Copy, Debug)]
enum StartupStep<'a> {
    /// The definition `by`, which the cfg substitutes for a constant: TLC computes it, and
    /// keeps its value, before the definitions of the module declaring the constant, whether
    /// or not the spec reads the constant
    Substitute { by: &'a str },
    /// The definition TLC computes in the place of one of a module's own: that one, or the
    /// definition the cfg replaces it by (`F <- G`). `compute` says whether the generator
    /// computes it now, as it prints, draws, touches a file or makes a string
    Define {
        name: &'a str,
        compute: bool,
        slot: DefinitionSlot,
    },
}

/// TLC's startup over `of`, the modules of `modules` it reaches in turn: for each, the
/// definitions the cfg substitutes for the constants it declares, then its definitions
/// without parameters, through any cfg override of each, a value (`F = v`) leaving nothing
/// to compute. TLC computes a module's substitutions in the order of SANY's table of names,
/// which neither the spec nor the cfg sets, so two of a module's whose effects or strings
/// show their order are refused; it computes one for a constant an extended module declares
/// again for each module extending it, so one with effects there is refused too. A
/// substitution that reads, writes or prints is refused where the spec reads its constant,
/// and so is a constant replacement of a definition (`F <- G`) where the spec reads `F`:
/// TLC computes the constant or `F` anew at each use while keeping the replacement's first
/// value, which the generator, keeping one value for both, does not follow. Computing one
/// that only reads files the spec never changes again shows nothing (`Id::shows_when_repeated`),
/// so neither refusal applies to it. A substitution
/// is computed in its place whatever its level, as TLC tries each; the per-use refusal of
/// one above constant level goes to `per_use`, which stands after `check_substitutes`
fn startup_plan<'g>(
    g: &'g Gen<'_>,
    modules: &'g [Module],
    of: &'g [Module],
    per_use: &mut PerUseRefusals,
) -> Result<Vec<StartupStep<'g>>, String> {
    let (mut seen, mut strings) = (HashMap::new(), HashMap::new());
    let mut each_use = PerUse::new(g);
    let mut io = HashMap::new();
    let mut steps = Vec::new();
    let root = modules.last().map(|m| m.name.as_str());
    let mut used: Option<BTreeSet<&str>> = None;
    let writes = LazyCell::new(|| changes_files(g, modules));
    let repeated = |a: &str| startup_action(a).is_some_and(|id| id.shows_when_repeated(*writes));
    // draws have their own per-use handling in substituted_ident
    let repeated_io = |a: &str| {
        startup_action(a).is_some_and(|id| {
            id.observable_io()
                && id.operator().effect != OverrideEffect::Random
                && id.shows_when_repeated(*writes)
        })
    };
    for m in of {
        if m.independent_draws && g.builtins.seeded() {
            return Err("seeded RandomElement in a parameter-free INSTANCE needs TLC’s module-table startup order".into());
        }
        let mut subs = Vec::new();
        for c in &m.constants {
            let first = modules.iter().find(|x| x.constants.contains(c));
            let Some(by) = g.subst.get(c.as_str()) else {
                continue;
            };
            // a replacement the cfg gives a value is that value, whatever its body
            if !first.is_some_and(|x| x.name == m.name)
                || g.consts.contains_key(by.as_str())
                || !g.defs.get(by.as_str()).is_some_and(|d| d.params.is_empty())
            {
                continue;
            }
            // TLC computes a substitution here whatever its level, so one above constant
            // level that still evaluates, as `IF TRUE THEN "a" \o "a" ELSE x` does, prints
            // and interns in this place; one that fails is refused by `check_substitutes`
            let effects = reach_effects(by, g, &mut seen);
            let shows = effects || makes_strings(by, g, &mut strings);
            if effects
                && Some(m.name.as_str()) != root
                && reaches_act(by, g, &mut HashMap::new(), repeated)
            {
                return Err(format!(
                    "the cfg substitutes {by}, which prints, draws, writes a file or reads one the spec may change, for the constant {c} of the extended module {}, which TLC computes again for each module extending it",
                    m.name
                ));
            }
            if reaches_act(by, g, &mut io, repeated_io) {
                let used = used.get_or_insert_with(|| names_read(g, modules));
                if used.contains(c.as_str()) {
                    let m = format!(
                        "the cfg substitutes {by}, which prints, writes a file or reads one the spec may change, for the constant {c}, which TLC computes anew at each use while it keeps {by}'s first value"
                    );
                    if g.defs
                        .get(by.as_str())
                        .is_some_and(|d| above_constant(g, &d.body))
                    {
                        per_use.0.push(m);
                    } else {
                        return Err(m);
                    }
                }
            }
            subs.push((c.as_str(), by.as_str(), shows));
        }
        if let [(a, x, _), (b, y, _), ..] = subs
            .iter()
            .filter(|s| s.2)
            .copied()
            .collect::<Vec<_>>()
            .as_slice()
        {
            return Err(format!(
                "the cfg substitutes {x} for the constant {a} and {y} for {b}, which print, draw, touch a file or make strings, and which TLC computes in the order of SANY's table of names rather than the spec's or the cfg's"
            ));
        }
        steps.extend(
            subs.iter()
                .map(|&(_, by, _)| StartupStep::Substitute { by }),
        );
        for d in m.startup_defs() {
            // a definition a later module overrides is not the one TLC computes under its name,
            // and a theorem's or assumption's statement is no operator definition, which alone
            // TLC computes
            if !d.params.is_empty()
                || !g.defs.get(&d.name).is_some_and(|x| std::ptr::eq(*x, &**d))
                || is_statement(m, d)
            {
                continue;
            }
            let name = match g.subst.get(&d.name) {
                _ if g.consts.contains_key(&d.name) => continue,
                Some(by) if g.defs.get(by.as_str()).is_some_and(|x| x.params.is_empty()) => {
                    by.as_str()
                }
                Some(_) => continue,
                None => d.name.as_str(),
            };
            let effects = reach_effects(name, g, &mut seen);
            let retention = each_use.retention(name);
            if effects && retention.keeps_domain() {
                return Err(format!(
                    "the recursive function {name} requires ordered interpreter evaluation of its domain"
                ));
            }
            let state = retention == Retention::PerUse;
            // TLC keeps the replacement's value on the replacement alone, so each use of
            // the replaced name computes its body anew, printing or reading the file again,
            // while the generator reads the value it kept
            if name != d.name && !state && reaches_act(name, g, &mut io, repeated_io) {
                let used = used.get_or_insert_with(|| names_read(g, modules));
                if used.contains(d.name.as_str()) {
                    return Err(format!(
                        "the cfg replaces {} by {name}, which prints, writes a file or reads one the spec may change, and TLC computes {name} anew at each use of {} while it keeps {name}'s first value",
                        d.name, d.name
                    ));
                }
            }
            // the same holds for a body a module-scoped `<-` binds to another definition
            if let Some(by) = g.scoped_replaced.get(&d.name)
                && name == d.name
                && !state
                && reaches_act(by, g, &mut io, repeated_io)
            {
                let used = used.get_or_insert_with(|| names_read(g, modules));
                if used.contains(d.name.as_str()) {
                    return Err(format!(
                        "the cfg replaces {} by {by} in a module, which prints, writes a file or reads one the spec may change, and TLC computes {by} anew at each use of {} while it keeps {by}'s first value",
                        d.name, d.name
                    ));
                }
            }
            // installing the override does not invoke it. A user definition that
            // reads IOEnv, including a bare alias, does initialize the Java class
            let installing_env = g.java_defs.contains(name) && g.io_env_body(&d.body);
            let compute =
                !state && !installing_env && (effects || makes_strings(name, g, &mut strings));
            steps.push(StartupStep::Define {
                name,
                compute,
                slot: DefinitionSlot::of(d.name.as_str(), name),
            });
        }
    }
    Ok(steps)
}

/// Whether `d` of module `m` is a named theorem's statement, `T!:`, the name `T` that reads
/// it, a named assumption, or a subexpression selection (`T!1`, `A!1`, `Op!1`, ...) lowered
/// from one, none of which is an operator definition TLC computes at startup
fn is_statement(m: &Module, d: &Def) -> bool {
    use warpspec_syntax::lower::THEOREM_STATEMENT;
    let is_thm = |name: &str| {
        m.defs
            .iter()
            .any(|t| t.name == format!("{name}{THEOREM_STATEMENT}"))
    };
    let is_assume = |name: &str| m.assumes.iter().any(|a| a.name.as_deref() == Some(name));
    if d.name.ends_with(THEOREM_STATEMENT)
        || is_assume(&d.name)
        || m.defs
            .iter()
            .any(|t| t.name == format!("{}{THEOREM_STATEMENT}", d.name) && t.body == d.body)
    {
        return true;
    }
    let mut rest = d.name.as_str();
    while let Some((prefix, _)) = rest.rsplit_once('!') {
        if is_thm(prefix) || is_assume(prefix) || m.defs.iter().any(|x| x.name == prefix) {
            return true;
        }
        rest = prefix;
    }
    false
}

/// The names the definitions and ASSUMEs of `modules` read, and those the cfg names for TLC
/// to evaluate
fn names_read<'m>(g: &'m Gen<'_>, modules: &'m [Module]) -> BTreeSet<&'m str> {
    let mut names: BTreeSet<&str> = g.cfg_named.iter().map(String::as_str).collect();
    for m in modules {
        for d in &m.defs {
            idents(&d.body, &mut names);
        }
        for a in m.assumes.iter().filter(|a| !a.is_axiom) {
            idents(&a.expr, &mut names);
        }
    }
    names
}

/// Whether TLC may write a file or start a process as it checks the spec: whether a
/// definition without parameters of `modules`, which TLC computes at startup, an ASSUME, or a
/// name the cfg gives TLC to evaluate reaches a writer or process, under any qualifier
fn changes_files(g: &Gen, modules: &[Module]) -> bool {
    let mut roots: BTreeSet<&str> = g.cfg_named.iter().map(String::as_str).collect();
    for m in modules {
        roots.extend(
            m.defs
                .iter()
                .filter(|d| d.params.is_empty())
                .map(|d| d.name.as_str()),
        );
        for a in m.assumes.iter().filter(|a| !a.is_axiom) {
            if local_effect(&a.expr, &mut roots, may_write) {
                return true;
            }
        }
    }
    let mut seen = HashMap::new();
    roots
        .iter()
        .any(|n| reaches_act(n, g, &mut seen, may_write))
}

/// Whether a body reaches a Java override locally. Collect its remaining calls for
/// module lookup. A LET instance brings in every operator of the imported module,
/// but only the definitions the expression references can have an effect
fn local_effect<'a>(
    a: &'a Ast,
    names: &mut BTreeSet<&'a str>,
    act: impl Fn(&str) -> bool + Copy,
) -> bool {
    match a {
        Ast::Let(defs, body) => {
            let mut used = BTreeSet::new();
            if local_effect(body, &mut used, act) {
                return true;
            }
            let mut locals: HashMap<_, _> =
                defs.iter().map(|d| (d.name.as_str(), Some(d))).collect();
            while let Some(name) = used.pop_first() {
                if let Some(slot) = locals.get_mut(name) {
                    let Some(d) = slot.take() else { continue };
                    if local_effect(&d.body, &mut used, act) {
                        return true;
                    }
                } else {
                    names.insert(name);
                }
            }
            return false;
        }
        Ast::Intrinsic(
            Intrinsic::JavaOverride
            | Intrinsic::ModifiedJava
            | Intrinsic::QualifiedNative
            | Intrinsic::LetCfgOverride,
            args,
        ) => {
            if let Some(Ast::Str(origin)) = args.first()
                && act(origin)
            {
                return true;
            }
        }
        Ast::Ident(name) | Ast::Apply(name, _) => {
            names.insert(name);
        }
        _ => {}
    }
    warpspec_syntax::lower::children(a)
        .into_iter()
        .any(|child| local_effect(child, names, act))
}

/// Follow substitutions and definitions to TLC's own operators. A user
/// definition with the same name as a Java operator keeps its own meaning
fn reaches_act(
    n: &str,
    g: &stage::GenCore,
    seen: &mut HashMap<String, bool>,
    act: impl Fn(&str) -> bool + Copy,
) -> bool {
    if let Some(&r) = seen.get(n) {
        return r;
    }
    // TLC holds the value the cfg gives a name, and computes the replacement it names
    if g.consts.contains_key(n) && !g.vars.iter().any(|v| v == n) {
        return false;
    }
    if let Some(r) = g.subst.get(n).filter(|r| *r != n) {
        seen.insert(n.to_string(), false);
        let to = reaches_act(r, g, seen, act);
        seen.insert(n.to_string(), to);
        return to;
    }
    let Some(d) = g.defs.get(n) else {
        return n.strip_prefix(stage::STANDARD).is_some_and(act)
            || (STANDARD_OPS.contains(&n) && act(n));
    };
    seen.insert(n.to_string(), false);
    let mut names = BTreeSet::new();
    let r = local_effect(&d.body, &mut names, act)
        || names.iter().any(|m| reaches_act(m, g, seen, act));
    seen.insert(n.to_string(), r);
    r
}

/// Whether a substitution must run its body instead of reading the original folded value
pub(crate) fn accesses_register(n: &str, g: &stage::GenCore) -> bool {
    reaches_act(n, g, &mut HashMap::new(), |a| {
        standard_override(a).is_some_and(|id| {
            id.operator().effect == OverrideEffect::Registers || id.may_write_registers()
        })
    })
}

/// Whether search or trace evaluation can change the registers the ASSUMEs left
pub(crate) fn search_writes_registers(g: &Gen, cfg: &cfg::Base) -> bool {
    let mut seen = HashMap::new();
    cfg.search_roots().chain(cfg.alias.as_deref()).any(|n| {
        reaches_act(n, g, &mut seen, |op| {
            standard_override(op).is_some_and(Id::may_write_registers)
        })
    })
}

/// An initial-state probe cannot reproduce trace writes or their string order
pub(crate) fn can_probe_alias(name: &str, g: &Gen) -> bool {
    let mut retained = g.startup.iter().cloned().map(|n| (n, false)).collect();
    !reaches_act(name, g, &mut retained, may_write)
}

/// A string produced by the search may already have a rank before the first ALIAS runs
pub(crate) fn trace_order_known(cfg: &cfg::Base, g: &Gen) -> bool {
    !cfg.search_roots()
        .any(|n| makes_strings(n, g, &mut HashMap::new()))
        && !cfg
            .alias
            .as_deref()
            .is_some_and(|n| string_source(n, g, &mut HashMap::new(), true))
}

/// Whether the definition named `n` may make a string as it is computed: through every name
/// its body uses, a `\o`, `ToString` or a Java override
fn makes_strings(n: &str, g: &Gen, seen: &mut HashMap<String, bool>) -> bool {
    string_source(n, g, seen, false)
}

/// Tracks either all sources of new strings or only those of unknown interning order
fn string_source(n: &str, g: &Gen, seen: &mut HashMap<String, bool>, unknown_only: bool) -> bool {
    if let Some(&r) = seen.get(n) {
        return r;
    }
    // TLC holds the value the cfg gives a name, and computes the replacement it names
    if g.consts.contains_key(n) {
        return false;
    }
    if let Some(r) = g.subst.get(n).filter(|r| *r != n) {
        seen.insert(n.to_string(), false);
        let made = string_source(r, g, seen, unknown_only);
        seen.insert(n.to_string(), made);
        return made;
    }
    let Some(d) = g.defs.get(n) else {
        return !unknown_only && n == "ToString";
    };
    // a recursive definition makes what it makes without itself
    seen.insert(n.to_string(), false);
    fn here(a: &Ast, unknown_only: bool) -> bool {
        let made = match a {
            Ast::Bin("\\o", ..) => !unknown_only,
            Ast::Ident(x) | Ast::Apply(x, _) if x == "ToString" => !unknown_only,
            Ast::Intrinsic(Intrinsic::JavaOverride, args) => {
                matches!(args.first(), Some(Ast::Str(op)) if const_eval::JavaStrings::of(op)
                    .is_some_and(|kind| !unknown_only || kind == const_eval::JavaStrings::UnknownOrder)
                    || (!unknown_only && warpspec_sema::overrides::JavaOverride::qualified(op)
                        .is_some_and(|id| id.environment_init().is_some())))
            }
            _ => false,
        };
        made || warpspec_syntax::lower::children(a)
            .into_iter()
            .any(|e| here(e, unknown_only))
    }
    let mut names = BTreeSet::new();
    idents(&d.body, &mut names);
    let r = here(&d.body, unknown_only)
        || names
            .iter()
            .any(|m| string_source(m, g, seen, unknown_only));
    seen.insert(n.to_string(), r);
    r
}

/// The original action scope for replaying startup draws before the ASSUMEs
pub(crate) struct ReplayActions<'a> {
    pub(crate) cfg: &'a cfg::Base,
    pub(crate) written: &'a HashMap<String, Arc<Def>>,
    pub(crate) root_overridden: &'a HashSet<String>,
    pub(crate) builtin_substs: &'a HashSet<String>,
}

/// Checks the ASSUMEs of the root module and of those it extends, as TLC does before it
/// computes a state (it skips those of instantiated modules). One that stages to FALSE is
/// refused with TLC's words; so is one whose evaluation fails as TLC's does. Any other ASSUME
/// the generator cannot evaluate, such as one calling an operator TLC implements in Java that
/// the generator does not reproduce, refuses the model as unsupported, since a search that ran
/// without it could pass where TLC fails
pub(crate) fn check_assumes<'a>(
    g: &Gen<'a>,
    actions: ReplayActions<'a>,
    modules: &'a [Module],
    option_scopes: &'a [OptionScope],
    opt_gens: &mut [Gen<'a>],
) -> Result<()> {
    run_startup(g, modules, option_scopes, opt_gens)?.check()?;
    // Tool consumes the same startup stream as the ASSUMEs. Never draw again
    // or publish the reconstructed actions' prints during replay
    let cfg = actions.cfg;
    let next = if g.vars.is_empty() && cfg.spec.is_some() {
        None
    } else if let Some(spec) = &cfg.spec {
        g.spec_parts(spec)
            .map_err(|_| eyre!("cannot replay actions of {spec}"))?
            .next
    } else {
        cfg.next
            .as_deref()
            .and_then(|n| cfg_def_written(g, actions.written, n))
            .map(|d| (&d.body, None))
    };
    if let Some((ast, env)) = next {
        let scope = StartupScope {
            held: modules
                .iter()
                .flat_map(|m| &m.constants)
                .chain(actions.root_overridden)
                .map(String::as_str)
                .collect(),
            builtin_substs: actions.builtin_substs,
        };
        crate::act::split::plan(g, ast, &env, cfg.next.as_deref(), &scope, modules)?;
    }
    check_assumes_only(g, modules)
}

/// Evaluates each ASSUME of `modules` once startup constant definitions have run
pub(crate) fn check_assumes_only(g: &Gen<'_>, modules: &[Module]) -> Result<()> {
    for m in modules {
        for a in m.assumes.iter().filter(|a| !a.is_axiom) {
            let at = format!("{} of module {}", a.range, m.name);
            let mut cx = Cx::default();
            // TLC evaluates an ASSUME once, before any state, so what it prints, draws or sets
            // through TLC's Java operators stands
            let name = format!("ASSUME at {at}");
            g.builtins.take_failed();
            g.builtins.enter(const_eval::FrameKind::Assume, &name);
            let v = g.ev(&mut cx, &None, &a.expr);
            g.builtins.leave(true, &name).map_err(|m| eyre!(m))?;
            // an ASSUME is constant, so every guard folds away and an error check that is
            // simply false, such as `Assert(FALSE, msg)`'s, is one TLC raises evaluating it,
            // whatever the staging met after it
            if cx.always_raises().is_some() {
                return Err(Rejected::Assumption(format!(
                    "ASSUME at {at}: evaluating it fails (a false Assert or an evaluation error)"
                ))
                .into());
            }
            let why = match v {
                // a check raised while staging is an error TLC would report if it were reached
                Ok(_) if !cx.checks.is_empty() => "it raises runtime checks".into(),
                Ok(V::C(Value::Bool(true))) => {
                    g.promote_unconditional_fn_norms(&cx);
                    continue;
                }
                // TLC's words
                Ok(V::C(Value::Bool(false))) => {
                    return Err(Rejected::Assumption(format!("Assumption {at} is false")).into());
                }
                // a constant TLC evaluates and finds no Boolean
                Ok(V::C(c)) => {
                    return Err(Rejected::Assumption(format!(
                        "ASSUME at {at}: its value {c} is not a Boolean"
                    ))
                    .into());
                }
                Ok(v) => format!("it is not a constant boolean: {v:?}").into(),
                Err(m) => m,
            };
            // one whose Java fails fails in TLC too, and so does one whose evaluation fails as
            // TLC's does; one calling Java the generator does not reproduce is TLC's to decide,
            // so it is refused below rather than reported as TLC's failure
            if why.is_tlc_error() || g.builtins.take_failed() {
                return Err(Rejected::Assumption(format!("ASSUME at {at}: {why}")).into());
            }
            // not TLC's error, so no `Rejected::Assumption`, which warpspec reports as TLC's
            // exit 10; leaving it unchecked would let a FALSE one pass, and no corpus model
            // relies on one the generator cannot evaluate
            bail!(
                "unsupported: the generator cannot evaluate the ASSUME at {at} ({why}), and TLC \
                 checks every ASSUME before any state, so the check stops rather than pass \
                 without it; rewrite it as a constant expression the generator evaluates, or \
                 check it with TLC"
            );
        }
    }
    Ok(())
}

/// Startup evaluation can observe I/O and random draws
fn startup_action(name: &str) -> Option<Id> {
    standard_override(name).filter(|id| id.startup_eager())
}

fn may_write(name: &str) -> bool {
    standard_override(name).is_some_and(Id::changes_files)
}

fn standard_override(name: &str) -> Option<Id> {
    Id::qualified(name).or_else(|| {
        Id::ALL
            .iter()
            .copied()
            .find(|id| id.operator().name == name)
    })
}

/// The body of definition `r` when TLC computes it once at startup as a constant: it has no
/// parameters and its level is constant. TLC decides that by a bound on the level that counts
/// every argument (`reach`), so `Inv == Range(<<x>>) # {0}` is evaluated on states though
/// SANY finds it constant when Range ignores its argument
pub(crate) fn startup_constant<'a>(
    g: &Gen<'a>,
    levels: &HashMap<String, Level>,
    r: &str,
) -> Option<&'a Ast> {
    let d = g.defs.get(r)?;
    (levels.get(r) == Some(&Level::Constant) && d.params.is_empty() && !PerUse::new(g).is(r))
        .then_some(&d.body)
}

/// Whether the definition named `n` reaches an operator with a startup effect, through every name its body
/// and its calls' arguments use, whether or not the callee reads them
pub(crate) fn reach_effects(n: &str, g: &Gen, seen: &mut HashMap<String, bool>) -> bool {
    // the default is read before the checker exists. A model value registered
    // here must already be known when a later definition decodes CBOR
    reaches_act(n, g, seen, |m| {
        startup_action(m).is_some()
            || matches!(m, "TLCExt!TLCGetOrDefault" | "TLCExt!TLCModelValue")
    })
}

/// Definitions TLC can try before the checker exists, including register writes
pub(crate) struct PerUse<'g, 'a> {
    g: &'g Gen<'a>,
    levels: level::DefLevels<'g, 'a>,
    volatile: HashMap<String, bool>,
}

impl<'g, 'a> PerUse<'g, 'a> {
    pub(crate) fn new(g: &'g Gen<'a>) -> Self {
        PerUse {
            g,
            levels: level::Levels(g).walk(level::LevelSemantics::TlcBound),
            volatile: HashMap::new(),
        }
    }

    /// The object the generator can retain for a constant definition
    fn retention(&mut self, n: &str) -> Retention {
        let level = self.levels.name(n);
        if level != Level::Constant
            || matches!(
                self.g.startup_done.borrow().get(n),
                Some(alias::StartupDef::Retry)
            )
        {
            return Retention::PerUse;
        }
        let eligible = !reaches_act(n, self.g, &mut self.volatile, |m| {
            standard_override(m).is_some_and(Id::per_use)
        });
        let recursive = self
            .g
            .defs
            .get(n)
            .is_some_and(|d| matches!(d.body, Ast::FuncCons(..)))
            && self.g.is_recursive_name(
                &None,
                &format!("{n}{}", warpspec_syntax::lower::FUNCTION_APP),
            );
        Retention::of(level, eligible, recursive)
    }

    /// Whether the generator must evaluate the name at each use
    pub(crate) fn is(&mut self, n: &str) -> bool {
        self.retention(n) == Retention::PerUse
    }
}

/// The names `a` uses, as identifiers or operators it applies
fn idents<'b>(a: &'b Ast, out: &mut BTreeSet<&'b str>) {
    if let Ast::Ident(x) | Ast::Apply(x, _) = a {
        out.insert(x);
    }
    for c in warpspec_syntax::lower::children(a) {
        idents(c, out);
    }
}

/// The definitions TLC computes before the ASSUMEs that print, draw, or read or write a file
/// through its Java, in module order. TLC evaluates every definition without parameters at
/// constant level once at startup and keeps its value; only those reaching such an operator
/// are evaluated here, as the others have the same value whenever they are computed, and a
/// read among them must come before a later definition's write to the same file. One that
/// reaches a variable or `TLCGet` is above constant level. TLC retries a failed numeric
/// `TLCSet` at each use and retains a successful named setting. It evaluates state definitions at
/// each use
pub(crate) fn startup_defs<'a>(modules: &'a [Module], g: &Gen) -> Vec<&'a str> {
    let mut seen = HashMap::new();
    let mut each_use = PerUse::new(g);
    modules
        .iter()
        .flat_map(|m| &m.defs)
        .filter(|d| {
            d.params.is_empty() && d.instance != warpspec_syntax::lower::InstanceRole::BuiltinCopy
        })
        .filter(|d| !g.io_env_body(&d.body))
        // a definition a later module overrides is not the one TLC computes under its name
        .filter(|d| g.defs.get(&d.name).is_some_and(|x| std::ptr::eq(*x, &***d)))
        .filter(|d| reach_effects(&d.name, g, &mut seen) && !each_use.is(&d.name))
        .map(|d| d.name.as_str())
        .collect()
}

/// `--workers`: TLC's worker count, a Java int of at least 1
pub(crate) fn parse_workers(s: &str) -> std::result::Result<const_eval::Workers, String> {
    s.parse::<u64>()
        .ok()
        .and_then(const_eval::Workers::new)
        .ok_or_else(|| format!("expected a worker count from 1 to 2147483647, not {s:?}"))
}

/// What the run an `--io-record` lists saw: each file it wrote as it was before, and what each process it ran gave
pub(crate) fn read_io_record(p: &Path) -> Result<const_eval::Record> {
    let text = std::fs::read_to_string(p).map_err(|e| eyre!("{}: {e}", p.display()))?;
    const_eval::Record::from_json(&text).map_err(|e| eyre!("{}: {e}", p.display()))
}

/// Prints and writes what evaluating the constants printed and wrote, as TLC does before its
/// search, and records what the writes replaced for `--io-record`. With `--no-effects` it
/// writes nothing but the record of what the run read, which an evaluation after the check
/// replays
pub(crate) fn perform_effects(args: &Args, io: &const_eval::Io) -> Result<()> {
    let before = if args.no_effects {
        io.reads()
    } else {
        io.apply().map_err(|m| eyre!(m))?
    };
    if let Some(p) = &args.io_record {
        let text = before.to_json().map_err(|m| eyre!(m))?;
        std::fs::write(p, text).map_err(|e| eyre!("{}: {e}", p.display()))?;
    }
    Ok(())
}

/// Names what evaluating the constants read, printed or wrote, with `--no-effects` too,
/// which skips the prints and writes: a caller that ran this generation to see the model
/// learns it cannot stand for one that performs them. A run that stops before naming them
/// leaves them unknown in the `--meta-out` record
pub(crate) fn report_effects(meta: &meta::MetaSink, io: Option<&const_eval::Io>) {
    meta.effects(io.map_or(&[], |io| io.effects.as_slice()));
}

/// Checks a cfg with no behavior, which TLC runs only to check the ASSUMEs: it names nothing
/// else to check, every constant has a value, and every instance loaded, since TLC stops on any
/// of these before the ASSUMEs
pub(crate) fn check_no_behavior(
    modules: &[Module],
    cfg: &cfg::Base,
    skipped: &[String],
) -> Result<()> {
    let listed = [
        ("INVARIANT", cfg.invariants.len()),
        ("PROPERTY", cfg.properties.len()),
        ("CONSTRAINT", cfg.constraints.len()),
        ("ACTION_CONSTRAINT", cfg.action_constraints.len()),
        ("SYMMETRY", usize::from(cfg.symmetry.is_some())),
    ];
    if let Some((what, _)) = listed.iter().find(|(_, n)| *n > 0) {
        return Err(config_error(format!(
            "the cfg names {what} but neither SPECIFICATION nor INIT and NEXT"
        )));
    }
    if let Some(m) = skipped.first() {
        bail!("INSTANCE {m} did not load or expand");
    }
    check_constants(modules, cfg)
}

/// Checks that the cfg gives every constant of the root module and the modules it extends a
/// value, a replacement or a table, as TLC requires before it checks anything; `subst`
/// checks the substitutions themselves
pub(crate) fn check_constants(modules: &[Module], cfg: &cfg::Base) -> Result<()> {
    let given: BTreeSet<&str> = cfg
        .constants
        .iter()
        .map(|(n, _)| n.as_str())
        .chain(cfg.substitutions.iter().map(|(n, _)| n.as_str()))
        .collect();
    if let Some(c) = modules
        .iter()
        .flat_map(|m| &m.constants)
        .find(|c| !given.contains(c.as_str()))
    {
        return Err(config_error(format!(
            "constant {c} has no value in the cfg"
        )));
    }
    Ok(())
}

/// Refuses a cfg constant holding a set TLC cannot sort, such as `{1_x, 2_x}`: TLC normalizes
/// every cfg value before it evaluates anything, so it stops there, used or not, while the
/// search would go on from values TLC never reaches
pub(crate) fn refuse_unsortable_cfg_sets(g: &Gen, cfg: &cfg::Base) -> Result<()> {
    fn stops(c: &Value, ord: &stage::TlcOrder) -> bool {
        match c {
            Value::Set(xs) => xs.iter().any(|x| stops(x, ord)) || stage::sort_may_stop(xs, ord),
            Value::Seq(xs, _) => xs.iter().any(|x| stops(x, ord)),
            _ => false,
        }
    }
    for (n, v) in &cfg.constants {
        if stops(&cfg_cv(&g.order, v), &g.order) {
            bail!(
                "the cfg's value of {n}, {v}, holds a set TLC cannot sort, which stops TLC at startup"
            );
        }
    }
    Ok(())
}

pub(crate) fn cfg_cv(order: &stage::TlcOrder, v: &cfg::Value) -> Value {
    match v {
        cfg::Value::Int(i) => Value::Int(i64::from(*i)),
        cfg::Value::Str(s) => order.string(s.clone()),
        cfg::Value::Bool(b) => Value::Bool(*b),
        cfg::Value::Model(s) => order.model(s.clone()),
        cfg::Value::Set(xs) => order
            .tracker
            .stage_set(xs.iter().map(|v| cfg_cv(order, v)).collect()),
        cfg::Value::Tuple(xs) => {
            Value::tuple_entries(xs.iter().map(|v| cfg_cv(order, v)).collect())
        }
    }
}

/// What the Java operators read from the command line: the seed, the I/O directory, the
/// files a first run found and the caller's environment
pub(crate) fn builtins_config(
    args: &Args,
    cfg: &cfg::Base,
    scoped: &[cfg::ScopedValue],
) -> Result<const_eval::Config> {
    Ok(const_eval::Config {
        seed: match (args.seed, args.picked_seed) {
            (Some(s), _) => const_eval::Seed::Given(s),
            (None, Some(s)) => const_eval::Seed::Picked(s),
            (None, None) => const_eval::Seed::Random,
        },
        fingerprint: args.fp.map(|i| fp64::POLYS[usize::from(i)]),
        workers: args.workers,
        deadlock: cfg.check_deadlock && !args.no_deadlock,
        io_dir: args.io_dir.clone().unwrap_or_else(|| PathBuf::from(".")),
        replay: args.io_replay.as_deref().map(read_io_record).transpose()?,
        env: args
            .ioenv
            .iter()
            .map(|kv| match kv.split_once('=') {
                Some((k, v)) => (k.to_string(), Some(v.to_string())),
                None => (kv.clone(), None),
            })
            .collect(),
        models: cfg_models(cfg, scoped),
        max_set_size: args.max_set_size.max(1),
        effects: if args.no_effects {
            const_eval::Effects::Withhold
        } else {
            const_eval::Effects::Perform
        },
        mode: match args.simulate_depth {
            Some(depth) => const_eval::RunMode::Simulate {
                num: args.simulate_num,
                depth,
            },
            None if args.dfid => const_eval::RunMode::Dfid,
            None => const_eval::RunMode::Bfs,
        },
        jvm: jvm_properties(args)?,
        tlc_ints: args.tlc_ints,
    })
}

/// CLI selector for [`const_eval::JvmProfile`]
#[derive(Clone, Copy, Debug, Default, clap::ValueEnum)]
pub(crate) enum JvmProfileArg {
    #[default]
    Native,
    Java,
}

impl From<JvmProfileArg> for const_eval::JvmProfile {
    fn from(arg: JvmProfileArg) -> Self {
        match arg {
            JvmProfileArg::Native => Self::Native,
            JvmProfileArg::Java => Self::Java,
        }
    }
}

/// The Java system properties `args` gives (`--jvm-profile` and `--jvm-property`)
pub(crate) fn jvm_properties(args: &Args) -> Result<const_eval::JvmProperties> {
    const_eval::JvmProperties::parse(
        args.jvm_profile.into(),
        args.jvm_property.iter().map(String::as_str),
    )
    .map_err(|m| eyre!(m))
}

/// The model values a cfg's constants, scoped values (`X = [M]v`) and operator tables name
fn cfg_models(cfg: &cfg::Base, scoped: &[cfg::ScopedValue]) -> BTreeSet<String> {
    fn walk(v: &cfg::Value, out: &mut BTreeSet<String>) {
        match v {
            cfg::Value::Model(m) => {
                out.insert(m.clone());
            }
            cfg::Value::Set(xs) | cfg::Value::Tuple(xs) => xs.iter().for_each(|x| walk(x, out)),
            cfg::Value::Int(_) | cfg::Value::Str(_) | cfg::Value::Bool(_) => {}
        }
    }
    let mut out = BTreeSet::new();
    for (_, v) in &cfg.constants {
        walk(v, &mut out);
    }
    for s in scoped {
        walk(&s.value, &mut out);
    }
    for t in &cfg.tables {
        for (args, v) in &t.rows {
            args.iter().chain([v]).for_each(|x| walk(x, &mut out));
        }
    }
    out
}

/// The values a cfg gives beyond its plain constants
pub(crate) struct CfgValues<'c> {
    /// `X = [M]v`, a value for module M's definition X
    pub(crate) scoped: &'c [cfg::ScopedValue],
    /// The constant function each table `F(a, b) = v` became, by its constant's name
    pub(crate) tables: &'c [(String, Value)],
    /// Names that hold a standard Java method in TLC's top-level cfg `defns` table
    pub(crate) java_methods: HashMap<String, String>,
    /// Definitions in the root scope written in an unlowered non-Java module
    pub(crate) skipped_defs: HashMap<String, String>,
}

/// The definitions of `modules` TLC computes in Java, by the module and name each was written
/// as, wherever an EXTENDS or INSTANCE brought it
fn java_defs(modules: &[Module], uses: &Uses) -> HashSet<String> {
    modules
        .iter()
        .flat_map(|m| {
            m.defs.iter().filter_map(move |d| {
                let (om, on) = m
                    .origins
                    .get(&d.name)
                    .map_or((m.name.as_str(), d.name.as_str()), |(om, on)| {
                        (om.as_str(), on.as_str())
                    });
                (uses.java_modules.contains(om)
                    && warpspec_sema::overrides::installed(om, on, d.params.len()))
                .then(|| d.name.clone())
            })
        })
        .collect()
}

/// The final names of the definitions of `modules` an INSTANCE with substitutions copied
fn substituted_copies(modules: &[Module], uses: &Uses) -> HashSet<String> {
    modules
        .iter()
        .flat_map(|md| {
            md.defs
                .iter()
                .map(move |d| (md.name.clone(), d.name.clone()))
        })
        .filter(|k| uses.substituted_copies.contains(k))
        .map(|(_, d)| d)
        .collect()
}

/// The stager over `modules`, with the cfg's constants and substitutions, which stops
/// at the staging limits
#[allow(clippy::too_many_arguments)]
pub(crate) fn new_gen<'a>(
    modules: &'a [Module],
    uses: &mut Uses,
    cfg: &cfg::Base,
    values: CfgValues<'_>,
    cdot: bool,
    order: stage::TlcOrder,
    builtins: const_eval::EffectBuiltins,
    limits: stage::StageLimits,
) -> Gen<'a> {
    let CfgValues {
        scoped: scoped_values,
        tables,
        java_methods,
        skipped_defs,
    } = values;
    // the arena interns constants in TLC's order of names, which `order` is about to own
    let seeds = std::cell::RefCell::new(stage::dynv::Seeds::new(&order));
    let mut defs = HashMap::new();
    let mut vars = Vec::new();
    for m in modules {
        for d in &m.defs {
            defs.insert(d.name.clone(), &**d);
        }
        vars.extend(m.variables.iter().cloned());
    }
    let substituted: HashSet<&str> = cfg
        .substitutions
        .iter()
        .map(|(x, _)| x.as_str())
        .chain(cfg.constants.iter().map(|(x, _)| x.as_str()))
        .collect();
    let is_java_def_name = |op: &str| {
        modules
            .iter()
            .rev()
            .find_map(|m| {
                m.defs.iter().find(|d| d.name == op).map(|d| {
                    let (om, on) = m
                        .origins
                        .get(op)
                        .map_or((m.name.as_str(), op), |(om, on)| (om.as_str(), on.as_str()));
                    (warpspec_sema::shadow::STANDARD.contains(&om)
                        || uses.java_modules.contains(om))
                        && warpspec_sema::overrides::installed(om, on, d.params.len())
                })
            })
            .unwrap_or(false)
    };
    let scoped_ops: HashSet<&str> = cfg
        .scoped_substitutions
        .iter()
        .map(|(_, x, _)| x.as_str())
        .chain(
            scoped_values
                .iter()
                .filter(|s| !is_java_def_name(&s.name))
                .map(|s| s.name.as_str()),
        )
        .collect();
    let natives = bundled::natives(modules, uses, &substituted, &scoped_ops);
    let evaluated = bundled::builtins(modules, &uses.builtin_text, &substituted, &scoped_ops);
    // each final definition's fresh variables; a name two modules share is refused above
    let fresh_sets: HashMap<String, Rc<HashSet<String>>> = modules
        .iter()
        .flat_map(|md| {
            md.defs
                .iter()
                .map(move |d| (md.name.clone(), d.name.clone()))
        })
        .filter_map(|k| {
            let set = uses.fresh.get(&k)?;
            Some((k.1, Rc::new(set.iter().cloned().collect())))
        })
        .collect();
    let inst_scope = stage::instance_scopes(&defs, &fresh_sets);
    let substituted_copies = substituted_copies(modules, uses);
    Gen::new(
        stage::GenCore {
            round: Default::default(),
            defs,
            action_unroll: stage::FAMILY_ELEMS,
            unrolled_members: std::cell::Cell::new(false),
            subset_walk: std::cell::Cell::new(false),
            branch_cap: std::cell::Cell::new(usize::MAX),
            branch_stmt_cap: std::cell::Cell::new(stage::MAX_BRANCH_STMTS),
            branch_work: std::cell::Cell::new(0),
            branch_memory: warpspec_tlc_value::Gate::new(warpspec_tlc_value::MemoryLimit::process()),
            over_cap: std::cell::Cell::new(false),
            unroll_sites: Default::default(),
            in_family_trial: std::cell::Cell::new(false),
            natives,
            evaluated,
            vars,
            consts: cfg
                .constants
                .iter()
                .map(|(n, v)| (n.clone(), cfg_cv(&order, v)))
                .chain(scoped_values.iter().map(|s| {
                    (
                        cfg::value_name(&s.module, &s.name),
                        cfg_cv(&order, &s.value),
                    )
                }))
                .chain(tables.iter().cloned())
                .collect(),
            subst: cfg.substitutions.iter().cloned().collect(),
            scoped_replaced: std::mem::take(&mut uses.scoped_replaced),
            cfg_named: cfg.named().map(String::from).collect(),
            java_methods,
            skipped_defs,
            java_defs: java_defs(modules, uses),
            cfg_hidden: HashSet::new(),
            abstract_vars: std::mem::take(&mut uses.abstract_vars),
            substituted_copies,
            inst_scope,
            memo: Default::default(),
            uses: Default::default(),
            layout: None,
            tmp: Default::default(),
            reads: Default::default(),
            depth: Default::default(),
            h_rec: Default::default(),
            rec_cache: Default::default(),
            let_recursive: Default::default(),
            rec: Default::default(),
            folds: Default::default(),
            ibounds: Default::default(),
            card_bounds: Default::default(),
            sp_parts: Default::default(),
            intervals: Default::default(),
            seen: Default::default(),
            untracked: stage::Repr::Tuple,
            read_seen: Default::default(),
            enum_repr: Default::default(),
            range_spaces: Default::default(),
            state_reads: Default::default(),
            guarded_code: Default::default(),
            resolving: Default::default(),
            subst_cycle: Default::default(),
            forked_sets: Default::default(),
            quiet_sets: Default::default(),
            enabled_staged: Default::default(),
            var_doms: Default::default(),
            var_set_reps: Default::default(),
            var_nested_reps: Default::default(),
            memo_lazy: Default::default(),
            memo_origins: Default::default(),
            memo_filters: Default::default(),
            global_fn_norms: Default::default(),
            global_fn_lazy_used: Default::default(),
            const_fn_startup: Default::default(),
            lazy_global_reads: Default::default(),
            view_norms: None,
            quiet_mem: Default::default(),
            cont: Default::default(),
            enabled_sub: Default::default(),
            cdot,
            bits: Default::default(),
            rt: Default::default(),
            order,
            stops: Default::default(),
            unbound: Default::default(),
            seeds,
            sparse: Default::default(),
            startup: Vec::new(),
            startup_done: Default::default(),
            known: Default::default(),
            startup_pending: RefCell::default(),
            tlc_ints: false,
            has_view: cfg.view.is_some(),
            view_flat_vars: Default::default(),
            view_flat_deps: Default::default(),
            view_flat_flow: Default::default(),
            assigned_shortcut: true,
            expr_loc: None,
            shared_sets: act::shared::SharedSetUses::scan(modules, cfg),
            limits,
        },
        builtins,
    )
}

/// The stager for one external `-postCondition` module's isolated scope: only modules shared
/// with the spec's own module graph inherit the cfg's unscoped constants and substitutions;
/// constants declared only by external modules remain unbound, matching TLC
#[allow(clippy::too_many_arguments)]
pub(crate) fn new_option_gen<'a>(
    opt: &'a OptionScope,
    spec_modules: &'a [Module],
    cfg: &cfg::Base,
    values: CfgValues<'_>,
    order: stage::TlcOrder,
    builtins: const_eval::EffectBuiltins,
    limits: stage::StageLimits,
) -> Gen<'a> {
    // the root scope's Java-method and skipped-module names are the root's own, which a
    // module loaded beside it does not see
    let CfgValues {
        scoped: scoped_values,
        tables,
        ..
    } = values;
    let seeds = std::cell::RefCell::new(stage::dynv::Seeds::new(&order));
    let mut defs: HashMap<String, &'a Def> = HashMap::new();
    let mut vars = Vec::new();
    let mut shared_consts: HashSet<&str> = HashSet::new();
    let mut shared_names: HashSet<&str> = HashSet::new();
    for m in &opt.modules {
        let is_shared = opt.shared_modules.contains(&m.name);
        for d in &m.defs {
            defs.insert(d.name.clone(), &**d);
            if is_shared {
                shared_names.insert(d.name.as_str());
            }
        }
        if is_shared {
            for c in &m.constants {
                shared_consts.insert(c.as_str());
                shared_names.insert(c.as_str());
            }
        }
        vars.extend(m.variables.iter().cloned());
    }
    let subst: HashMap<String, String> = cfg
        .substitutions
        .iter()
        .filter(|(x, _)| shared_names.contains(x.as_str()))
        .cloned()
        .collect();
    // pull synthetic [cfg] defs installed on spec modules for shared substitutions/tables
    for y in subst.values() {
        if y.starts_with("[cfg]")
            && !defs.contains_key(y)
            && let Some(d) = spec_modules
                .iter()
                .flat_map(|m| &m.defs)
                .rfind(|d| d.name == *y)
        {
            defs.insert(d.name.clone(), &**d);
        }
    }
    let consts: HashMap<String, Value> = cfg
        .constants
        .iter()
        .filter(|(n, _)| shared_consts.contains(n.as_str()))
        .map(|(n, v)| (n.clone(), cfg_cv(&order, v)))
        .chain(
            scoped_values
                .iter()
                .filter(|s| has_module(&opt.modules, &s.module))
                .map(|s| {
                    (
                        cfg::value_name(&s.module, &s.name),
                        cfg_cv(&order, &s.value),
                    )
                }),
        )
        .chain(
            tables
                .iter()
                .filter(|(n, _)| {
                    n.strip_prefix("[cfg]")
                        .is_some_and(|orig| shared_names.contains(orig))
                })
                .cloned(),
        )
        .collect();
    // constants declared only by non-shared option modules are never bound by the spec's cfg
    let unbound: HashSet<String> = opt
        .modules
        .iter()
        .filter(|m| !opt.shared_modules.contains(&m.name))
        .flat_map(|m| m.constants.iter())
        .filter(|c| {
            !consts.contains_key(c.as_str())
                && !defs.contains_key(c.as_str())
                && !subst.contains_key(c.as_str())
        })
        .cloned()
        .collect();
    let substituted: HashSet<&str> = subst
        .keys()
        .map(String::as_str)
        .chain(consts.keys().map(String::as_str))
        .collect();
    let is_java_def_name = |op: &str| {
        opt.modules
            .iter()
            .rev()
            .find_map(|m| {
                m.defs.iter().find(|d| d.name == op).map(|d| {
                    let (om, on) = m
                        .origins
                        .get(op)
                        .map_or((m.name.as_str(), op), |(om, on)| (om.as_str(), on.as_str()));
                    (warpspec_sema::shadow::STANDARD.contains(&om)
                        || opt.uses.java_modules.contains(om))
                        && warpspec_sema::overrides::installed(om, on, d.params.len())
                })
            })
            .unwrap_or(false)
    };
    let scoped_ops: HashSet<&str> = cfg
        .scoped_substitutions
        .iter()
        .filter(|(m, _, _)| has_module(&opt.modules, m))
        .map(|(_, x, _)| x.as_str())
        .chain(
            scoped_values
                .iter()
                .filter(|s| has_module(&opt.modules, &s.module) && !is_java_def_name(&s.name))
                .map(|s| s.name.as_str()),
        )
        .collect();
    let natives = bundled::natives(&opt.modules, &opt.uses, &substituted, &scoped_ops);
    let evaluated = bundled::builtins(
        &opt.modules,
        &opt.uses.builtin_text,
        &substituted,
        &scoped_ops,
    );
    let fresh_sets: HashMap<String, Rc<HashSet<String>>> = opt
        .modules
        .iter()
        .flat_map(|md| {
            md.defs
                .iter()
                .map(move |d| (md.name.clone(), d.name.clone()))
        })
        .filter_map(|k| {
            let set = opt.uses.fresh.get(&k)?;
            Some((k.1, Rc::new(set.iter().cloned().collect())))
        })
        .collect();
    let inst_scope = stage::instance_scopes(&defs, &fresh_sets);
    let substituted_copies = substituted_copies(&opt.modules, &opt.uses);
    Gen::new(
        stage::GenCore {
            round: Default::default(),
            defs,
            action_unroll: stage::FAMILY_ELEMS,
            unrolled_members: std::cell::Cell::new(false),
            subset_walk: std::cell::Cell::new(false),
            branch_cap: std::cell::Cell::new(usize::MAX),
            branch_stmt_cap: std::cell::Cell::new(stage::MAX_BRANCH_STMTS),
            branch_work: std::cell::Cell::new(0),
            branch_memory: warpspec_tlc_value::Gate::new(warpspec_tlc_value::MemoryLimit::process()),
            over_cap: std::cell::Cell::new(false),
            unroll_sites: Default::default(),
            in_family_trial: std::cell::Cell::new(false),
            natives,
            evaluated,
            vars,
            consts,
            subst,
            scoped_replaced: opt.uses.scoped_replaced.clone(),
            cfg_named: cfg.named().map(String::from).collect(),
            abstract_vars: opt.uses.abstract_vars.clone(),
            substituted_copies,
            inst_scope,
            memo: Default::default(),
            uses: Default::default(),
            layout: None,
            tmp: Default::default(),
            reads: Default::default(),
            depth: Default::default(),
            h_rec: Default::default(),
            rec_cache: Default::default(),
            let_recursive: Default::default(),
            rec: Default::default(),
            folds: Default::default(),
            ibounds: Default::default(),
            card_bounds: Default::default(),
            sp_parts: Default::default(),
            intervals: Default::default(),
            range_spaces: Default::default(),
            state_reads: Default::default(),
            guarded_code: Default::default(),
            resolving: Default::default(),
            subst_cycle: Default::default(),
            forked_sets: Default::default(),
            quiet_sets: Default::default(),
            cont: Default::default(),
            cdot: opt.cdot,
            bits: Default::default(),
            rt: Default::default(),
            order,
            stops: Default::default(),
            unbound,
            seeds,
            sparse: Default::default(),
            startup: Vec::new(),
            startup_done: Default::default(),
            known: Default::default(),
            startup_pending: RefCell::default(),
            tlc_ints: false,
            // the root scope's Java-method and skipped-module names are the root's own
            java_methods: Default::default(),
            skipped_defs: Default::default(),
            java_defs: Default::default(),
            cfg_hidden: HashSet::new(),
            seen: Default::default(),
            untracked: stage::Repr::Tuple,
            read_seen: Default::default(),
            enum_repr: Default::default(),
            enabled_staged: Default::default(),
            var_doms: Default::default(),
            var_set_reps: Default::default(),
            var_nested_reps: Default::default(),
            memo_lazy: Default::default(),
            memo_origins: Default::default(),
            memo_filters: Default::default(),
            global_fn_norms: Default::default(),
            global_fn_lazy_used: Default::default(),
            const_fn_startup: Default::default(),
            lazy_global_reads: Default::default(),
            view_norms: None,
            quiet_mem: Default::default(),
            enabled_sub: Default::default(),
            has_view: cfg.view.is_some(),
            view_flat_vars: Default::default(),
            view_flat_deps: Default::default(),
            view_flat_flow: Default::default(),
            assigned_shortcut: true,
            expr_loc: None,
            shared_sets: act::shared::SharedSetUses::scan(&opt.modules, cfg),
            limits,
        },
        builtins,
    )
}

/// Evaluates constant definitions of each external `-postCondition` module's non-shared
/// modules at startup (after the spec's own startup and ASSUMEs), reusing memoized values
/// from `spec_g` for shared dependencies and checking no ASSUMEs
pub(crate) fn run_option_startup<'a>(
    spec_g: &Gen<'a>,
    opt_scopes: &'a [OptionScope],
    opt_gens: &mut [Gen<'a>],
) -> Result<()> {
    let spec_memo = spec_g.memo.borrow();
    for (scope, g) in opt_scopes.iter().zip(opt_gens.iter_mut()) {
        {
            let mut memo = g.memo.borrow_mut();
            for m in &scope.modules {
                if scope.shared_modules.contains(&m.name) {
                    for d in &m.defs {
                        if let Some(v) = spec_memo.get(&d.name) {
                            memo.insert(d.name.clone(), v.clone());
                        }
                    }
                }
            }
        }
        let non_shared: HashSet<&str> = scope
            .modules
            .iter()
            .filter(|m| !scope.shared_modules.contains(&m.name))
            .flat_map(|m| m.defs.iter().map(|d| d.name.as_str()))
            .collect();
        g.startup = startup_defs(&scope.modules, g)
            .into_iter()
            .filter(|n| non_shared.contains(n))
            .map(String::from)
            .collect();
        g.builtins.set_startup(true);
        for n in &g.startup {
            let mut cx = Cx::default();
            let value = g.ev(&mut cx, &None, &Ast::Ident(n.clone()));
            check_startup_inputs(g, n, value.is_ok() && cx.checks.is_empty())?;
        }
        g.builtins.set_startup(false);
    }
    Ok(())
}

/// The order TLC interns names in: the cfg's string and model values, which TLC reads before
/// the spec, then the modules' identifiers and strings
pub(crate) fn tlc_order(args: &Args, sources: &Sources) -> stage::TlcOrder {
    fn values(v: &cfg::Value, out: &mut Vec<String>) {
        match v {
            cfg::Value::Str(s) | cfg::Value::Model(s) => out.push(s.clone()),
            cfg::Value::Set(xs) | cfg::Value::Tuple(xs) => xs.iter().for_each(|x| values(x, out)),
            cfg::Value::Int(_) | cfg::Value::Bool(_) => {}
        }
    }
    let mut names = Vec::new();
    if let Ok(c) = warpspec_syntax::cfg::parse_file(&args.cfg) {
        for k in &c.constants {
            match k {
                warpspec_syntax::cfg::Constant::Value { value, .. } => values(value, &mut names),
                warpspec_syntax::cfg::Constant::Point { args, value, .. } => {
                    args.iter().for_each(|a| values(a, &mut names));
                    values(value, &mut names);
                }
                _ => {}
            }
        }
    }
    stage::TlcOrder::new(names.into_iter().chain(sources.names.iter().cloned()))
}

/// Refuses the cfg substitutions TLC refuses by their replacement's value: for a declared
/// CONSTANT, a replacement whose evaluation reads a variable, unless the cfg gives the
/// replacement a value, and a replacement that refers back to the name it replaces, on which
/// TLC overflows its stack. It runs once the startup definitions and the ASSUMEs have
/// evaluated, so what it computes, and the generator memoizes, sees what their file writes
/// and register sets left
pub(crate) fn check_substitutes(
    g: &Gen,
    subs: &[(String, String)],
    constants: &HashSet<&str>,
) -> Result<()> {
    for (x, y) in subs {
        let Some(d) = g.defs.get(y.as_str()).filter(|d| d.params.is_empty()) else {
            continue;
        };
        // a replacement the cfg gives a value is that value, whatever its body
        if g.consts.contains_key(y.as_str()) {
            continue;
        }
        let before = g.state_reads.get();
        // TLC computes it while it reads the spec, before its checker exists
        g.builtins.set_substituting(true);
        let mut cx = Cx::default();
        let result = g.ev(&mut cx, &None, &d.body);
        g.builtins.set_substituting(false);
        // a constant's guards fold away, so an error check that is simply false, such as
        // `Assert(FALSE, msg)`'s in the branch an `IF TRUE` takes, is one TLC raises
        let result = match result {
            Ok(_) if cx.always_raises().is_some() => {
                Err(univ::eval_error(format!("evaluating {y} raises an error")))
            }
            r => r,
        };
        if result.is_ok() {
            g.promote_unconditional_fn_norms(&cx);
        }
        if g.subst_cycle.get() {
            bail!(
                "the cfg substitutes {y} for {x}, and {y} refers back to {x} through the cfg's substitutions, on which TLC overflows its stack"
            );
        }
        // TLC fails only where its evaluation fails and the replacement is above constant
        // level: it reached a variable, so `IF TRUE THEN 2 ELSE x` and `ENABLED TRUE` stand,
        // or it calls a Java operator TLC levels above constant, such as `TLCGet("diameter")`,
        // which is undefined before the checker exists; an error of a constant is not this one
        let read_state = g.state_reads.get() > before;
        let Err(m) = result else {
            continue;
        };
        if !constants.contains(x.as_str()) || !(read_state || above_constant(g, &d.body)) {
            continue;
        }
        // an evaluation the generator cannot make with no variable read, such as
        // `TLCGet("revision")`, which TLC answers, is no error of TLC's
        if !read_state && !m.is_tlc_error() {
            bail!(
                "the cfg substitutes {y} for the constant {x}, which TLC computes before its checker exists: {m}"
            );
        }
        return Err(config_error(format!(
            "the cfg substitutes {y}, which is not a constant, for the constant {x}, which TLC refuses (\"The configuration file substitutes constant {x} with non-constant {y}\")"
        )));
    }
    Ok(())
}

/// Whether TLC bounds the level of `a` above constant (`getLevelBound`), through the
/// definitions it names and every argument of its calls. TLC evaluates a definition bounded at
/// constant level once at startup and leaves the others be
pub(crate) fn above_constant<'a>(g: &Gen<'a>, a: &'a Ast) -> bool {
    level::Levels(g).bound(a, &None) > Level::Constant
}

/// Whether `a` reads any state variable outside `fixed`, or any checker-state / runtime
/// operator (`TLCGet`, `TLCSet`, `Print`, `PrintT`, `RandomElement`, `JavaTime`, etc.) whose
/// value under `VIEW` + `SYMMETRY` can depend on TLC's orbit representative or level
pub(crate) fn view_uses_unfixed_or_runtime(g: &Gen, a: &Ast, fixed: &BTreeSet<String>) -> bool {
    fn walk(
        g: &Gen,
        a: &Ast,
        fixed: &BTreeSet<String>,
        seen: &mut HashSet<usize>,
        local: &mut Vec<String>,
    ) -> bool {
        if above_constant_shallow(a) {
            return true;
        }
        if let Ast::Let(defs, body) = a {
            let n = local.len();
            local.extend(defs.iter().map(|d| d.name.clone()));
            let hit = defs.iter().any(|d| walk(g, &d.body, fixed, seen, local))
                || walk(g, body, fixed, seen, local);
            local.truncate(n);
            return hit;
        }
        let shadowed = |local: &[String], n: &str| local.iter().any(|l| l == n);
        if let Ast::Ident(n) | Ast::Apply(n, _) = a
            && !shadowed(local, n)
        {
            if level::Levels(g).java(n).is_some() {
                return true;
            }
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            if Id::ALL
                .iter()
                .any(|id| id.operator().name == r && !id.pure())
                && !g.defs.contains_key(r)
                && !g.consts.contains_key(r)
                && !g.vars.iter().any(|v| v == r)
            {
                return true;
            }
        }
        if warpspec_syntax::lower::children(a)
            .into_iter()
            .any(|c| walk(g, c, fixed, seen, local))
        {
            return true;
        }
        let (Ast::Ident(n) | Ast::Apply(n, _)) = a else {
            return false;
        };
        if shadowed(local, n) {
            return false;
        }
        let n = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
        if g.consts.contains_key(n) {
            return false;
        }
        if g.vars.iter().any(|v| v == n) {
            return !fixed.contains(n);
        }
        match g.defs.get(n) {
            Some(d) if seen.insert(&d.body as *const Ast as usize) => {
                walk(g, &d.body, fixed, seen, &mut Vec::new())
            }
            _ => false,
        }
    }
    walk(g, a, fixed, &mut HashSet::new(), &mut Vec::new())
}

/// Whether `a`'s own form, apart from what it names, is above constant level: a prime,
/// `UNCHANGED`, `[A]_v`, `\cdot`, `ENABLED` or a temporal operator
pub(crate) fn above_constant_shallow(a: &Ast) -> bool {
    match a {
        Ast::Prime(_) | Ast::Unchanged(_) | Ast::BoxAction(..) | Ast::Temporal(..) => true,
        Ast::Bin(op, ..) => *op == act::CDOT,
        _ => false,
    }
}
