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
//!   computed again as the check's generation computed them, reading files as the
//!   request's `assumed_io` I/O record says they were, and what they printed and wrote is
//!   not done again
//!
//! A POSTCONDITION that is FALSE, that is not a Boolean, or whose evaluation fails, is TLC's
//! "Postcondition P ... is false" or "Evaluating postcondition P ... failed" (exit 10). One
//! the stager cannot fold, which TLC would evaluate, is refused with the reason
//!
//! TLC's `-postCondition Mod!Op` (`--postcondition`) names more: operator Op of module Mod,
//! which TLC adds to the root module's EXTENDS, evaluated by the same rules before the cfg's
//! `_POSSIBLE` predicates (gen/src/possible.rs) and POSTCONDITIONs

use std::collections::{BTreeMap, HashMap, HashSet};
use std::path::Path;
use std::sync::Arc;
use warpspec_tlc_value::draw::{DrawRecord, StartupDraw};

use color_eyre::eyre::{Result, WrapErr, bail, eyre};
use serde::Deserialize;
use serde_json::{Value as JsonValue, json};
use warpspec_syntax::lower::{Ast, Def, Module};
use warpspec_syntax::resolved::Level;

use crate::const_eval::{self, Finished, FrameKind};
use crate::stage::{self, Cx, V};
use crate::univ::Staged;
use crate::univ::Value;
use crate::{
    CfgValues, Front, OptionScope, alias, builtins_config, front, new_gen, new_option_gen,
    possible, postcondition_scope,
};

/// A bad draw record invalidates the check even where a projection could otherwise fall back
#[derive(Debug)]
pub(crate) struct DrawReplayError;

impl std::fmt::Display for DrawReplayError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("cannot replay startup draws")
    }
}

/// How one POSTCONDITION came out
enum Outcome {
    True,
    False,
    /// TLC's evaluation fails with this message
    Error(String),
    /// The generator cannot evaluate it, for this reason, where TLC would
    Refused(String),
}

impl Outcome {
    /// Its `outcome` and `message` in the CLI's results
    fn json(&self) -> (&'static str, Option<&str>) {
        match self {
            Self::True => ("true", None),
            Self::False => ("false", None),
            Self::Error(m) => ("error", Some(m.as_str())),
            Self::Refused(m) => ("refused", Some(m.as_str())),
        }
    }
}

/// Whether TLC replaced cfg `POSTCONDITION name` by a constant JsonValue at startup, which
/// `SpecProcessor.getPostConditionSpec()` rejects before evaluating any postcondition or
/// `-dumpTrace` file (numeral and string literals stay definitions in TLC, as do operators
/// reaching `TLCGet`, `TLCSet`, `CounterExample`, or failing checks)
fn is_constant_postcondition(g: &stage::Gen, levels: &HashMap<String, Level>, name: &str) -> bool {
    let op = g.subst.get(name).map_or(name, String::as_str);
    if g.consts.contains_key(op) {
        return true;
    }
    if op != name || levels.get(op) != Some(&Level::Constant) {
        return false;
    }
    let Some(d) = g.defs.get(op) else {
        return false;
    };
    if !d.params.is_empty() || matches!(d.body, Ast::Num(_) | Ast::Str(_)) {
        return false;
    }
    if crate::PerUse::new(g).is(op) {
        return false;
    }
    let mut cx = Cx::default();
    matches!(
        g.ev(&mut cx, &None, &Ast::Ident(op.to_string())),
        Ok(V::C(c)) if !<stage::Gen>::unnormalizable(&c)
    ) && cx.checks.is_empty()
}

/// Puts `g` where TLC was once its startup finished, for what is evaluated over a finished
/// run, as the request `req` from that run says
///
/// TLC computed its constant definitions and checked the ASSUMEs once, at startup: a
/// definition keeps the value it had then, and `TLCGet("all:named")` reads the registers the
/// ASSUMEs set. What they printed, wrote and ran was printed, written and run as the model
/// was generated, so the replay reads the files and processes as that generation saw them
/// (`req["assumed_io"]`) and performs nothing; what is evaluated after it reads the files as
/// they are now. The definitions TLC computed at startup are those the generation computed,
/// whose values the replay keeps, so evaluating one later neither prints nor reads again
pub(crate) fn replay_startup<'a>(
    g: &mut stage::Gen<'a>,
    actions: crate::startup::ReplayActions<'a>,
    modules: &'a [Module],
    option_scopes: &'a [OptionScope],
    opt_gens: &mut [stage::Gen<'a>],
    req: &JsonValue,
    purpose: const_eval::ReplayPurpose,
) -> Result<()> {
    g.startup = crate::startup_defs(modules, g)
        .into_iter()
        .map(String::from)
        .collect();
    let seen = match &req["assumed_io"] {
        JsonValue::Null => None,
        v => Some(const_eval::Record::from_json(&v.to_string()).map_err(|m| eyre!(m))?),
    };
    // a replayed record and its equal function must use the same name ranks
    // before any draw, register or trace value is sorted
    if let Some(names) = req.get("replay_names") {
        for name in Vec::<&str>::deserialize(names)? {
            g.order
                .intern(name, crate::univ::MadeAt::Startup)
                .map_err(|m| eyre!(m))?;
        }
    }
    if let Some(draws) = req.get("startup_draws") {
        let models = alias::model_values(g);
        let draws = DrawRecord::deserialize(draws).wrap_err(DrawReplayError)?;
        let values = draws
            .resolve()
            .map_err(|m| eyre!(m))
            .wrap_err(DrawReplayError)?
            .into_iter()
            .map(|StartupDraw { call, result }| {
                alias::parse_value_with_bound(
                    &g.order,
                    &result,
                    &models,
                    g.builtins.value_vec_bound(),
                )
                .map(|result| StartupDraw { call, result })
                .map_err(|m| eyre!(m))
            })
            .collect::<Result<Vec<_>>>()
            .wrap_err(DrawReplayError)?;
        g.builtins.replay_draws(values);
    }
    let performed = g.builtins.replaying(seen);
    let printed = g.builtins.take_io();
    let assumed = crate::check_assumes(g, actions, modules, option_scopes, opt_gens);
    g.builtins.replace_io(printed);
    g.builtins.replayed(performed, purpose);
    g.builtins
        .finish_draws()
        .map_err(|m| eyre!(m))
        .wrap_err(DrawReplayError)?;
    // a read or process the record lacks is one TLC did once, before its search, which no
    // evaluation now reproduces
    if let Some(m) = g.builtins.take_missed() {
        bail!("{m}");
    }
    assumed?;
    g.close_startup().map_err(|m| eyre!(m))?;
    for og in opt_gens.iter() {
        og.close_startup().map_err(|m| eyre!(m))?;
    }
    Ok(())
}

/// `--eval-postcondition`: each POSTCONDITION of the cfg over the finished run in `input`,
/// written to `args.out`
pub fn evaluate(
    session: &crate::ctx::GenSession,
    args: &crate::Args,
    input: &Path,
    mut post: Option<(
        &mut Option<warpspec_abi::effect_gate::PostconditionRun>,
        &mut crate::FinalizerWrites,
    )>,
) -> Result<()> {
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
        levels,
        postconditions_written,
        java_methods,
        skipped_defs,
        ..
    } = front(session, args)?;
    let req: JsonValue = serde_json::from_str(&std::fs::read_to_string(input)?)?;
    // every evaluation reads the run's settings, the ASSUMEs and _POSSIBLE predicates
    // replayed here included, as TLC evaluated them under the run's
    let config = builtins_config(args, &cfg, &scoped_values)?;
    let builtins = const_eval::EffectBuiltins::for_session(config, order.clone(), session);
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
    let mut opt_gens: Vec<stage::Gen<'_>> = option_scopes
        .iter()
        .map(|opt| {
            let mut og = new_option_gen(
                opt,
                &modules,
                &cfg,
                CfgValues {
                    scoped: &scoped_values,
                    tables: &tables,
                    java_methods: HashMap::new(),
                    skipped_defs: HashMap::new(),
                },
                order.clone(),
                builtins.clone(),
                args.limits,
            );
            og.tlc_ints = args.tlc_ints;
            og
        })
        .collect();
    // TLC interns `_POSSIBLE`'s register as it builds its `_Possible` module, after the spec
    if !cfg.possible.is_empty() {
        let at = crate::univ::MadeAt::Startup;
        g.order
            .intern(const_eval::POSSIBLE_REGISTER, at)
            .map_err(|m| eyre!(m))?;
        for og in &mut opt_gens {
            og.order
                .intern(const_eval::POSSIBLE_REGISTER, at)
                .map_err(|m| eyre!(m))?;
        }
    }
    replay_startup(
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
        const_eval::ReplayPurpose::Evaluate,
    )?;
    let mut io = g.builtins.take_io();
    let post_scope = post.as_mut().map(|(slot, writes)| {
        writes.overlay(&mut io);
        g.builtins.enter_post(slot)
    });
    let prior = io.writes.len();
    g.builtins.replace_io(io);
    // the witness log's states list every set, so each variable is read as the model read it
    crate::alias::hold_stored_sets(&g, &req)?;
    // TLC's `SpecProcessor.getPostConditionSpec()` rejects any cfg POSTCONDITION whose entry
    // in the symbol table was replaced by a constant JsonValue at startup, before running any
    // `-postCondition`, `-dumpTrace`, `_POSSIBLE` check, or cfg `POSTCONDITION`; check this
    // before `set_finished` so `CounterExample` is not yet in scope
    let constant_post = cfg
        .postconditions
        .iter()
        .find(|n| is_constant_postcondition(&g, &levels, n))
        .cloned();
    let models = alias::model_values(&g);
    let next = cfg.next.as_deref().unwrap_or("Next");
    let at = |modules: &[Module], op: &str| {
        location(modules, op).map(|(m, r)| format!("{r} of module {m}"))
    };
    let workers = u64::from(g.builtins.workers().get());
    let preds = possible::preds(&g, &modules, &cfg.possible, &levels, at).map_err(|m| eyre!(m))?;
    let phase = Phase::parse(&req["witness_only"])?;
    let scope = match phase {
        Phase::WitnessOnly(scope) => scope,
        Phase::Full => WitnessScope::Search,
    };
    let counts = replay_witnesses(&g, &cfg, &preds, &req, &models, workers, scope);
    // a withheld search effect is a refusal, never a partial witness report
    if session.meta.has_withheld()
        && let Some(possible::Replay::Stops(stop)) = &counts
        && stop.cause == possible::Cause::Effects
    {
        bail!("_POSSIBLE {}: {}", stop.name, stop.message());
    }
    if matches!(phase, Phase::WitnessOnly(_)) {
        let results = match counts {
            Some(possible::Replay::Clean(_)) | None => Vec::new(),
            Some(possible::Replay::Stops(s)) => vec![possible_stop(&preds, &s)],
            Some(possible::Replay::Unknown(why)) => vec![possible_unknown(&preds, &why)],
        };
        std::fs::write(
            &args.out,
            serde_json::to_string(&json!({"results": results, "printed": [], "dumps": []}))?,
        )?;
        return Ok(());
    }
    if let Some(dump) = req.get("state_dump") {
        let (path, stage): (String, std::path::PathBuf) = serde_json::from_value(dump.clone())?;
        g.builtins.stage_dump(&path, stage).map_err(|m| eyre!(m))?;
    }
    // without a search write, the replayed ASSUMEs give the exact final registers
    let regs = parse_regs(
        &g.order,
        &req["regs"],
        &models,
        g.builtins.value_vec_bound(),
    )?
    .or_else(|| {
        (!crate::startup::search_writes_registers(&g, &cfg)).then(|| {
            g.builtins
                .int_registers()
                .into_iter()
                .map(|(k, v)| (k, Ok(v)))
                .collect()
        })
    });
    g.builtins.set_finished(Finished {
        counters: ints(&req["counters"])?.into_iter().collect(),
        stats: stats_record(&req["stats"], &req["stats_unknown"])?,
        missing: req["missing"].as_str().map(str::to_string),
        counter_example: counter_example(&g.order, &modules, next, &req["counterexample"], &models)?,
        named_unknown: search_sets_named(&g, &cfg, None).then(|| {
            "the spec may write a named register as it explores, whose value warpspec does not keep".to_string()
        }),
        possible: counts.as_ref().map(|r| match r {
            possible::Replay::Clean(c) => Ok(possible::Witnessed::of(&g.order, &preds, c)),
            possible::Replay::Stops(s) => Err(s.message()),
            possible::Replay::Unknown(why) => Err(why.clone()),
        }),
        regs,
    });

    let mut results = Vec::new();
    // the record of counts `_CheckName` prints before an unwitnessed predicate's error
    let mut printed_counts = None;
    // TLC checks the _POSSIBLE predicates before the cfg's POSTCONDITIONs, and stops at the
    // first that fails
    let mut stopped = false;
    let mut refused = false;
    // a predicate that fails where TLC evaluates it, or prints there, stops TLC there, so
    // TLC checks nothing after it; where that is not known, neither is whether TLC evaluated
    // the command line's postconditions or wrote its dumps, so none is
    match &counts {
        Some(possible::Replay::Stops(s)) => {
            results.push(possible_stop(&preds, s));
            stopped = true;
        }
        Some(possible::Replay::Unknown(why)) => {
            results.push(possible_unknown(&preds, why));
            stopped = true;
        }
        Some(possible::Replay::Clean(_)) | None => {}
    }
    if !stopped && let Some(name) = constant_post {
        let op = substituted(&g.subst, &name)?;
        let at = location(&modules, op)
            .map_or_else(|| name.clone(), |(m, r)| format!("{r} of module {m}"));
        results.push(json!({
            "kind": "postcondition",
            "name": name,
            "location": at,
            "outcome": "constant",
            "message": format!("The post condition {name} cannot be a constant."),
        }));
        stopped = true;
    }
    // TLC's command line's postconditions come first, its -dumpTrace files written among
    // them where the command line names them
    let dumps = Dump::parse(&req["dumps"])?;
    let mut dumped = Vec::new();
    for (i, (p, written)) in args
        .postconditions
        .iter()
        .zip(&postconditions_written)
        .enumerate()
        .filter(|_| !stopped)
    {
        if let Some(failed) = dump_upto(&g, &dumps, i, &mut dumped) {
            results.push(failed);
            stopped = true;
            break;
        }
        let found = postcondition_scope(&modules, &option_scopes, &p.module)
            .and_then(|ms| crate::postcondition_def(ms, &p.module, &p.op));
        // TLC names the module that writes OP, which MOD may inherit it from
        let at = found
            .and_then(|(m, _)| Some((m, m.body_ranges.get(&p.op)?)))
            .map_or_else(
                || p.op.clone(),
                |(m, r)| format!("{r} of module {}", m.name),
            );
        let eval_g = match option_scopes.iter().position(|o| o.module == p.module) {
            Some(idx) => &opt_gens[idx],
            None => &g,
        };
        // TLC evaluates the body module MOD gives OP, past the cfg's substitutions for OP
        let outcome = match written {
            None => Outcome::Refused(format!(
                "Could not find operator: {} in module: {}",
                p.op, p.module
            )),
            Some(d) => match eval_one(eval_g, &p.op, &unbound_params(d)) {
                // TLC fails where it reads one, a place warpspec does not name
                Outcome::Error(m) | Outcome::Refused(m) if m.contains(UNBOUND) => {
                    Outcome::Refused(format!(
                        "the postcondition {} reads its parameter, which TLC evaluates unbound and fails where it reads it",
                        p.op
                    ))
                }
                o => o,
            },
        };
        refused |= matches!(outcome, Outcome::Refused(_));
        let (kind, message) = outcome.json();
        results.push(json!({"kind": "postcondition", "name": p.op, "location": at, "outcome": kind, "message": message}));
        if !matches!(outcome, Outcome::True) {
            stopped = true;
            break;
        }
    }
    if !stopped && let Some(failed) = dump_upto(&g, &dumps, args.postconditions.len(), &mut dumped)
    {
        results.push(failed);
        stopped = true;
    }
    for (i, p) in preds.iter().enumerate().filter(|_| !stopped) {
        let outcome = match counts.as_ref().expect("counted when there are predicates") {
            possible::Replay::Unknown(_) | possible::Replay::Stops(_) => {
                unreachable!("stopped above")
            }
            possible::Replay::Clean(c) if c.total(i).is_none_or(|n| n == 0) => {
                printed_counts = Some(possible::printed(&g.order, &preds, c));
                "false"
            }
            possible::Replay::Clean(_) => "true",
        };
        results.push(json!({"kind": "possible", "name": p.name, "location": p.location, "outcome": outcome, "message": null}));
        if outcome != "true" {
            stopped = true;
            break;
        }
    }
    for name in cfg.postconditions.iter().filter(|_| !stopped) {
        let op = substituted(&g.subst, name)?;
        let at = match location(&modules, op) {
            Some((m, r)) => format!("{r} of module {m}"),
            None => op.to_string(),
        };
        let outcome = match g.defs.get(op) {
            Some(d) if !d.params.is_empty() => {
                Outcome::Error(format!("The postcondition {name} takes parameters"))
            }
            _ => eval_one(&g, name, &Ast::Ident(name.to_string())),
        };
        refused |= matches!(outcome, Outcome::Refused(_));
        let (kind, message) = outcome.json();
        results.push(json!({"kind": "postcondition", "name": name, "location": at, "outcome": kind, "message": message}));
        if !matches!(outcome, Outcome::True) {
            break;
        }
    }

    let mut io = g.builtins.take_io();
    drop(post_scope);
    if let Some(line) = printed_counts {
        io.record_line(line);
    }
    if refused || session.meta.has_withheld() {
        io.printed.clear();
        dumped.clear();
    } else if !args.no_effects {
        match post {
            Some((post, writes)) => io
                .stage_post(
                    post.as_mut().expect("returned postcondition"),
                    writes,
                    prior,
                )
                .inspect_err(|_| session.meta.withheld())?,
            None => {
                io.apply().map_err(|m| eyre!(m))?;
            }
        }
    }
    std::fs::write(
        &args.out,
        serde_json::to_string(
            &json!({"results": results, "printed": io.printed, "dumps": dumped}),
        )?,
    )?;
    Ok(())
}

/// The result of the `_POSSIBLE` predicates when whether TLC's evaluation of them succeeded
/// up to where the run stopped is not known (`why`), given as the first's: `unknown`, which
/// the CLI never lets stand for a TLC verdict TLC may not give
fn possible_unknown(preds: &[possible::Pred], why: &str) -> JsonValue {
    let (name, at) = preds
        .first()
        .map_or_else(Default::default, |p| (p.name.clone(), p.location.clone()));
    json!({"kind": "possible", "name": name, "location": at, "outcome": "unknown", "message": why})
}

/// The result of a `_POSSIBLE` predicate that stops TLC where it evaluates it: `init_error`
/// for TLC's error computing the initial states, which the CLI reports as TLC does, and
/// `error` for one warpspec does not reproduce
fn possible_stop(preds: &[possible::Pred], s: &possible::Stop) -> JsonValue {
    let outcome = match s.cause {
        possible::Cause::InitFails(_) => "init_error",
        possible::Cause::Fails(_) | possible::Cause::Effects => "error",
    };
    let at = preds
        .iter()
        .find(|p| p.name == s.name)
        .map_or_else(|| s.name.clone(), |p| p.location.clone());
    json!({"kind": "possible", "name": s.name, "location": at, "outcome": outcome, "message": s.message()})
}

/// A `-dumpTrace` format, which TLC writes with a POSTCONDITION of its own
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DumpFormat {
    Json,
    Tla,
}

impl DumpFormat {
    fn parse(v: &JsonValue) -> Result<Self> {
        match v.as_str() {
            Some("json") => Ok(Self::Json),
            Some("tla") => Ok(Self::Tla),
            _ => bail!("a dump has no format json or tla: {v}"),
        }
    }

    /// TLC's POSTCONDITION that writes it, and where its module defines it
    fn postcondition(self) -> (&'static str, &'static str) {
        match self {
            Self::Json => (
                "_JsonTrace",
                "line 11, col 5 to line 15, col 63 of module _JsonTrace",
            ),
            Self::Tla => (
                "_TLAPlusCounterExample",
                "line 19, col 5 to line 28, col 75 of module _TLAPlusCounterExample",
            ),
        }
    }

    /// Whether TLC makes the directories its path names: `Json.serialize` does, and
    /// `IOUtils.Serialize` does not
    fn mkdirs(self) -> bool {
        self == Self::Json
    }

    /// What TLC's POSTCONDITION comes to when Java cannot open the file it names `shown`:
    /// `JsonSerialize`'s Java error, and FALSE for `Serialize`'s exit value 1
    fn unwritten(self, shown: &str, why: const_eval::Unwritable) -> Outcome {
        match self {
            Self::Json => Outcome::Error(format!(
                "Attempted to apply the operator overridden by the Java method\npublic static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.serialize(tlc2.value.impl.StringValue,tlc2.value.impl.Value) throws java.io.IOException,\nbut it produced the following error:\n{shown} ({})",
                why.reason()
            )),
            Self::Tla => Outcome::False,
        }
    }
}

/// A `-dumpTrace` file the CLI rendered, which TLC writes as a POSTCONDITION of its own
struct Dump {
    format: DumpFormat,
    /// How many of the command line's `-postCondition`s come before it
    after: usize,
    /// Where it is written
    path: String,
    /// The path as the command line gave it, which TLC prints
    shown: String,
    /// What is written, or why the CLI could not render it
    text: Result<String, String>,
}

impl Dump {
    /// The request's `dumps`: `[{format, after, path, shown, text}]`, with `error` in place of a
    /// `text` the CLI could not render
    fn parse(v: &JsonValue) -> Result<Vec<Self>> {
        let field = |d: &JsonValue, k: &str| {
            d[k].as_str()
                .map(str::to_string)
                .ok_or_else(|| eyre!("a dump has no {k}: {d}"))
        };
        v.as_array()
            .into_iter()
            .flatten()
            .map(|d| {
                Ok(Self {
                    format: DumpFormat::parse(&d["format"])?,
                    after: d["after"]
                        .as_u64()
                        .ok_or_else(|| eyre!("a dump has no after: {d}"))?
                        as usize,
                    path: field(d, "path")?,
                    shown: field(d, "shown")?,
                    text: match d["text"].as_str() {
                        Some(t) => Ok(t.to_string()),
                        None => Err(field(d, "error")?),
                    },
                })
            })
            .collect()
    }
}

/// Writes the dumps due once `upto` of the command line's postconditions are evaluated, in
/// order, each as TLC's POSTCONDITION that writes it; the result of the first whose file
/// Java cannot open, which TLC stops at
fn dump_upto(
    g: &stage::Gen,
    dumps: &[Dump],
    upto: usize,
    dumped: &mut Vec<JsonValue>,
) -> Option<JsonValue> {
    for (i, d) in dumps
        .iter()
        .enumerate()
        .skip(dumped.len())
        .take_while(|(_, d)| d.after <= upto)
    {
        let error = match &d.text {
            Ok(text) => match g
                .builtins
                .dump_trace(&d.path, &d.shown, text, d.format.mkdirs())
            {
                Ok(Ok(())) => None,
                Ok(Err(why)) => {
                    let (name, at) = d.format.postcondition();
                    let outcome = d.format.unwritten(&d.shown, why);
                    let (kind, message) = outcome.json();
                    return Some(
                        json!({"kind": "postcondition", "name": name, "location": at, "outcome": kind, "message": message}),
                    );
                }
                Err(m) => Some(
                    crate::univ::eval_message(&m).map_or_else(|| m.to_string(), str::to_string),
                ),
            },
            Err(m) => Some(m.clone()),
        };
        dumped.push(json!({"index": i, "error": error}));
    }
    None
}

/// What a name begins with that stands for a parameter TLC leaves unbound, which no TLA+
/// name can begin with, so that reading it fails with it in the message
const UNBOUND: &str = "\u{1}unbound parameter ";

/// The body of `-postCondition`'s operator `d` as TLC evaluates it: with its parameters
/// unbound, so that reading one fails where TLC's evaluation fails, and an unread one is no
/// matter
fn unbound_params(d: &Def) -> Ast {
    if d.params.is_empty() {
        return d.body.clone();
    }
    let unbound = d.params.iter().zip(&d.op_arity).map(|(a, n)| {
        Arc::new(Def {
            name: a.clone(),
            params: (0..*n)
                .map(|i| format!("{UNBOUND}{a} argument {i}"))
                .collect(),
            op_arity: vec![0; *n],
            body: Ast::Ident(format!("{UNBOUND}{a}")),
            in_recursive: false,
            origin: None,
            instance: Default::default(),
        })
    });
    Ast::Let(unbound.collect(), Box::new(d.body.clone()))
}

/// POSTCONDITION `name`, whose value is `body`, evaluated as TLC evaluates it after the run
fn eval_one(g: &stage::Gen, name: &str, body: &Ast) -> Outcome {
    let frame = format!("POSTCONDITION {name}");
    let mut cx = Cx::default();
    g.builtins.take_failed();
    g.builtins.enter(FrameKind::Postcondition, &frame);
    let v = g.ev(&mut cx, &None, body);
    if let Err(m) = g.builtins.leave(true, &frame) {
        return Outcome::Refused(m.message().to_owned());
    }
    // a POSTCONDITION is constant, so every guard folds away and an error check that is
    // simply false, such as `Assert(FALSE, msg)`'s, is one TLC raises evaluating it
    if cx.always_raises().is_some() {
        return Outcome::Error(
            "evaluating it fails (a false Assert or an evaluation error)".into(),
        );
    }
    match v {
        Ok(_) if !cx.checks.is_empty() => Outcome::Refused("it raises runtime checks".into()),
        Ok(V::C(Value::Bool(true))) => Outcome::True,
        Ok(V::C(Value::Bool(false))) => Outcome::False,
        Ok(V::C(c)) => Outcome::Error(format!(
            "TLC expected a boolean value, but did not find one. {c}"
        )),
        // with no state to read, only a variable leaves the value unknown here
        Ok(_) => Outcome::Error(
            "it reads a variable, which has no value once the run has finished".into(),
        ),
        Err(m) => match crate::univ::eval_message(&m) {
            Some(m) => Outcome::Error(m.to_string()),
            None if g.builtins.take_failed() => Outcome::Error(m.message().to_owned()),
            None => Outcome::Refused(m.message().to_owned()),
        },
    }
}

/// Whether the search may write a named register, through a definition what the cfg names
/// reaches that calls `TLCSet` with a key that is no number; only the ASSUMEs' writes are
/// known once the run has finished. With `key`, only a write that may be to that register
/// counts
fn search_sets_named(g: &stage::Gen, cfg: &crate::cfg::Base, key: Option<&str>) -> bool {
    let mut stack: Vec<String> = [&cfg.spec, &cfg.init, &cfg.next, &cfg.view, &cfg.alias]
        .into_iter()
        .flatten()
        .chain(&cfg.invariants)
        .chain(&cfg.properties)
        .chain(&cfg.constraints)
        .chain(&cfg.action_constraints)
        .chain(&cfg.possible)
        .cloned()
        .collect();
    // through the definitions they reach, a helper's or an INSTANCE's included
    let mut seen = HashSet::new();
    while let Some(n) = stack.pop() {
        let n = g.subst.get(&n).cloned().unwrap_or(n);
        if !seen.insert(n.clone()) {
            continue;
        }
        let Some(d) = g.defs.get(n.as_str()) else {
            continue;
        };
        if sets_named(&d.body, key) {
            return true;
        }
        uses(&d.body, &mut stack);
    }
    false
}

/// The names `a` refers to, which may be definitions
fn uses(a: &Ast, out: &mut Vec<String>) {
    if let Ast::Ident(n) | Ast::Apply(n, _) = a {
        out.push(n.clone());
    }
    for c in warpspec_syntax::lower::children(a) {
        uses(c, out);
    }
}

/// Whether `a` calls `TLCSet`, or an instance's `I!TLCSet`, with a key that is no number,
/// and with `key`, one that may be `key`
fn sets_named(a: &Ast, key: Option<&str>) -> bool {
    let tlc_set = |op: &str| op == "TLCSet" || op.ends_with("!TLCSet");
    let named = |k: Option<&Ast>| match (k, key) {
        (Some(Ast::Num(_)), _) => false,
        (Some(Ast::Str(k)), Some(key)) => k == key,
        _ => true,
    };
    matches!(a, Ast::Apply(op, args) if tlc_set(op) && named(args.first()))
        || warpspec_syntax::lower::children(a)
            .into_iter()
            .any(|c| sets_named(c, key))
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

/// What phase(s) `--eval-postcondition` runs for a request
#[derive(Clone, Copy)]
enum Phase {
    /// Replay search-time `_POSSIBLE` predicates only, up to where the check stopped; run no
    /// post-search finalizers (`-postCondition`, `-dumpTrace`, `_CheckName`, cfg `POSTCONDITION`)
    WitnessOnly(WitnessScope),
    /// Replay search-time `_POSSIBLE` predicates (when configured) and, if clean, run all
    /// post-search finalizers
    Full,
}

impl Phase {
    fn parse(v: &JsonValue) -> Result<Self> {
        match v {
            JsonValue::Null => Ok(Self::Full),
            JsonValue::String(s) if s == "search" => Ok(Self::WitnessOnly(WitnessScope::Search)),
            JsonValue::String(s) if s == "initial_states" => {
                Ok(Self::WitnessOnly(WitnessScope::InitialStates))
            }
            v => bail!("the request's witness_only is {v}, not \"search\" or \"initial_states\""),
        }
    }
}

/// Which search-time `_POSSIBLE` evaluations TLC made before the check stopped
#[derive(Clone, Copy)]
enum WitnessScope {
    /// Computing or checking the initial states, in an order warpspec does not know
    InitialStates,
    /// Every initial state and every successor recorded in the witness log up to the stop
    Search,
}

/// Replays the cfg's `_POSSIBLE` predicates as TLC evaluated them during the search, up to
/// `scope` (a witness-only check) or through the witness log for a full finalizer pass
fn replay_witnesses(
    g: &stage::Gen,
    cfg: &crate::cfg::Base,
    preds: &[possible::Pred],
    req: &JsonValue,
    models: &HashSet<String>,
    workers: u64,
    scope: WitnessScope,
) -> Option<possible::Replay> {
    if preds.is_empty() {
        return None;
    }
    // `_Track` counts on from what the register holds, and TLC's `_Counts` sums a worker's
    // value only while it is a function, not a record, a kind warpspec's values do not keep;
    // so the counts are `_POSSIBLE`'s alone only when nothing else writes its register
    let foreign = if g
        .builtins
        .named_register(const_eval::POSSIBLE_REGISTER)
        .is_some()
    {
        Some("an ASSUME sets")
    } else if search_sets_named(g, cfg, Some(const_eval::POSSIBLE_REGISTER)) {
        Some("the spec may write")
    } else {
        None
    }
    .map(|what| {
        format!(
            "{what} _POSSIBLE's register \"{}\", which TLC's counts start from and sum only while it holds a function rather than a record, which warpspec's values do not tell apart",
            const_eval::POSSIBLE_REGISTER
        )
    });
    let counted = match (
        scope,
        &req["possible_registers"],
        &req["possible_log"],
        &req["possible_missing"],
        foreign,
    ) {
        (WitnessScope::InitialStates, .., Some(why)) => Err(possible::Uncounted::AtInitStop(why)),
        (WitnessScope::InitialStates, .., None) => possible::at_init_stop(
            g,
            cfg,
            preds,
            workers,
            "the run stopped with an error computing or checking an initial state",
            true,
        ),
        (WitnessScope::Search, .., Some(why)) => Err(possible::Uncounted::Inexact(why)),
        (WitnessScope::Search, regs, _, _, None) if !regs.is_null() => {
            possible_from_registers(preds, workers, regs)
        }
        (WitnessScope::Search, _, _, JsonValue::String(why), None) => {
            Err(possible::Uncounted::Inexact(why.clone()))
        }
        (WitnessScope::Search, _, JsonValue::String(log), _, None) => {
            possible::count(g, cfg, preds, Path::new(log), models, workers)
        }
        (WitnessScope::Search, _, _, _, None) => Err("the run kept no witness log".into()),
    };
    Some(possible::Replay::of(g, cfg, preds, counted))
}

/// Parses `req["possible_registers"]` reported by tier 0 into [`possible::Counts`]
fn possible_from_registers(
    preds: &[possible::Pred],
    workers: u64,
    v: &JsonValue,
) -> Result<possible::Counts, possible::Uncounted> {
    if v.as_str() == Some("foreign") {
        return Err(possible::Uncounted::Inexact(format!(
            "the spec wrote _POSSIBLE's register \"{}\", whose value is not a count record",
            const_eval::POSSIBLE_REGISTER
        )));
    }
    let parse_map = |field: &str| -> Result<Option<BTreeMap<String, u64>>, possible::Uncounted> {
        let entry = &v[field];
        if entry.is_null() {
            return Ok(None);
        }
        let obj = entry.as_object().ok_or_else(|| {
            possible::Uncounted::Inexact(format!(
                "tier 0's _POSSIBLE {field} register is not an object"
            ))
        })?;
        let mut map = BTreeMap::new();
        for (k, val) in obj {
            let n = val.as_u64().ok_or_else(|| {
                possible::Uncounted::Inexact(format!(
                    "tier 0's _POSSIBLE {field} count for {k} is not a nonnegative integer"
                ))
            })?;
            map.insert(k.clone(), n);
        }
        Ok(Some(map))
    };
    let explorer = parse_map("explorer")?;
    let idle = parse_map("idle")?;
    possible::Counts::from_registers(preds, workers, explorer.as_ref(), idle.as_ref())
}

/// The integer fields of JSON object `v`, as (name, value)
/// `TLCGet("stats")` from the run's request: the fields it counted (`stats`), and those of
/// TLC's record it cannot give, each with why (`stats_unknown`); None when it counted none
fn stats_record(known: &JsonValue, unknown: &JsonValue) -> Result<Option<const_eval::StatsRecord>> {
    if known.is_null() {
        return Ok(None);
    }
    let mut fields: Vec<(String, crate::univ::R<Value>)> = stat_ints(known)?
        .into_iter()
        .map(|(k, v)| (k, Ok(v)))
        .collect();
    if let Some(o) = unknown.as_object() {
        for (k, why) in o {
            let why = why
                .as_str()
                .ok_or_else(|| eyre!("why the run's {k} is not known is not a string: {why}"))?;
            fields.push((k.clone(), Err(why.to_string().into())));
        }
    }
    Ok(Some(const_eval::StatsRecord::new(fields)))
}

/// `TLCGet("stats")` integer fields narrowed with TLC's `IntValue.narrowToIntValue`
fn stat_ints(v: &JsonValue) -> Result<Vec<(String, Value)>> {
    let Some(o) = v.as_object() else {
        return Ok(Vec::new());
    };
    o.iter()
        .map(|(k, x)| {
            let narrowed = x
                .as_i64()
                .map(warpspec_abi::finalization::narrow_stat_i64)
                .or_else(|| x.as_u64().map(warpspec_abi::finalization::narrow_stat_u64))
                .ok_or_else(|| eyre!("the run's count {k} is not an integer: {x}"))?;
            Ok((k.clone(), Value::Int(narrowed)))
        })
        .collect()
}

fn ints(v: &JsonValue) -> Result<Vec<(String, Value)>> {
    let Some(o) = v.as_object() else {
        return Ok(Vec::new());
    };
    o.iter()
        .map(|(k, x)| {
            let i = x
                .as_i64()
                .ok_or_else(|| eyre!("the run's count {k} is not an integer: {x}"))?;
            Ok((k.clone(), Value::Int(i)))
        })
        .collect()
}

/// Final numeric TLC registers from the request (`{"42": "20"}`), parsed as TLA+ values;
/// None when the run kept no registers
fn parse_regs(
    order: &stage::TlcOrder,
    v: &JsonValue,
    models: &HashSet<String>,
    value_vec_bound: u64,
) -> Result<Option<BTreeMap<i64, crate::univ::R<Value>>>> {
    if v.is_null() {
        return Ok(None);
    }
    let o = v
        .as_object()
        .ok_or_else(|| eyre!("the run's registers are not an object: {v}"))?;
    let mut regs = BTreeMap::new();
    for (k, val) in o {
        let id = k
            .parse::<i64>()
            .map_err(|e| eyre!("register key {k} is not an integer: {e}"))?;
        let text = val
            .as_str()
            .ok_or_else(|| eyre!("register {k} is not given as TLA+ text: {val}"))?;
        regs.insert(
            id,
            alias::parse_value_with_bound(order, text, models, value_vec_bound),
        );
    }
    Ok(Some(regs))
}

/// TLC's record for action `name`: the name and where its right-hand side is, or Next's when
/// the spec defines no operator of that name, as for a disjunct of Next
fn action(order: &stage::TlcOrder, modules: &[Module], name: &str, next: &str) -> Value {
    match location(modules, name).or_else(|| location(modules, next)) {
        Some((m, r)) => action_at(order, name, m, Some(r)),
        None => action_at(order, name, "", None),
    }
}

/// TLC's record for a stuttering step closing a lasso, which no action of the spec takes
fn stuttering(order: &stage::TlcOrder) -> Value {
    action_at(order, "UnnamedAction", "--TLA+ BUILTINS--", None)
}

/// `[name, location]` of an action at `r` in `module`, or at line 0 when none
fn action_at(
    order: &stage::TlcOrder,
    name: &str,
    module: &str,
    r: Option<warpspec_syntax::Range>,
) -> Value {
    let n = |f: fn(&warpspec_syntax::Range) -> u32| {
        Value::Int(r.as_ref().map_or(0, |r| i64::from(f(r))))
    };
    order.record(vec![
        ("name".into(), order.string(name.to_string())),
        (
            "location".into(),
            order.record(vec![
                ("beginLine".into(), n(|r| r.begin_line)),
                ("beginColumn".into(), n(|r| r.begin_col)),
                ("endLine".into(), n(|r| r.end_line)),
                ("endColumn".into(), n(|r| r.end_col)),
                ("module".into(), order.string(module.to_string())),
            ]),
        ),
    ])
}

/// `CounterExample` from the run's `{"states": [{var: TLA+ text}], "actions": [{"from",
/// "to", "name"}]}`, states numbered from 1, or the empty one for `null`; an action with
/// `"stuttering": true` is a lasso closing on its last state
fn counter_example(
    order: &stage::TlcOrder,
    modules: &[Module],
    next: &str,
    ce: &JsonValue,
    models: &HashSet<String>,
) -> Result<Value> {
    let empty = || {
        order.record(vec![
            ("state".into(), Value::stage_listed(Vec::new())),
            ("action".into(), Value::stage_listed(Vec::new())),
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
        states.push(state(order, s, models)?);
    }
    let numbered = |i: usize| -> Result<Value> {
        let s = states
            .get(
                i.checked_sub(1)
                    .ok_or(eyre!("states are numbered from 1"))?,
            )
            .ok_or(eyre!("the counterexample has no state {i}"))?;
        Ok(Value::tuple_entries(vec![Value::Int(i as i64), s.clone()]))
    };
    let mut actions = Vec::new();
    for a in ce["actions"].as_array().into_iter().flatten() {
        let ix = |k: &str| -> Result<usize> {
            a[k].as_u64()
                .map(|i| i as usize)
                .ok_or(eyre!("a counterexample step has no {k}"))
        };
        let taken = match a["stuttering"].as_bool() {
            Some(true) => stuttering(order),
            _ => action(order, modules, a["name"].as_str().unwrap_or(next), next),
        };
        actions.push(Value::tuple_entries(vec![
            numbered(ix("from")?)?,
            taken,
            numbered(ix("to")?)?,
        ]));
    }
    let state_set = (1..=states.len())
        .map(numbered)
        .collect::<Result<Vec<_>>>()?;
    let mut fields = vec![
        ("state".into(), Value::stage_listed(state_set)),
        ("action".into(), Value::stage_listed(actions)),
    ];
    // TLC's `CounterExample` names `console` only when the search had already stopped, so
    // printed no counterexample for this one
    if ce["console"] == JsonValue::Bool(false) {
        fields.insert(1, ("console".into(), Value::Bool(false)));
    }
    Ok(order.record(fields))
}

/// One state as the trace printed it, `{field: TLA+ text}`, as the record TLC makes of it:
/// the variables, or the ALIAS's fields when the trace went through one
fn state(order: &stage::TlcOrder, s: &JsonValue, models: &HashSet<String>) -> Result<Value> {
    let s = s.as_object().ok_or(eyre!("a state is not an object"))?;
    let mut fields = BTreeMap::new();
    for (k, text) in s {
        let text = text
            .as_str()
            .ok_or(eyre!("{k} is not given as TLA+ text"))?;
        fields.insert(
            k.clone(),
            alias::parse_value(order, text, models).map_err(|m| eyre!("{k}: {m}"))?,
        );
    }
    order
        .try_record(fields.into_iter().collect())
        .map_err(|m| eyre!(m))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stats_record_narrows_overflowing_counts_to_minus_one() {
        let known = serde_json::json!({
            "generated": 2_147_483_648u64,
            "distinct": 2_147_483_647u64,
            "retries": -1i64,
        });
        let rec = stats_record(&known, &JsonValue::Null)
            .expect("parses stats")
            .expect("non-null stats");
        let order = stage::TlcOrder::default();
        let whole = rec.whole_for_test(&order).expect("builds record");
        assert_eq!(
            whole,
            order.record(vec![
                ("distinct".into(), Value::Int(2_147_483_647)),
                ("generated".into(), Value::Int(-1)),
                ("retries".into(), Value::Int(-1)),
            ])
        );
    }
}
