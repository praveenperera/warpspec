//! `_POSSIBLE`: state and action predicates the search must witness at least once
//!
//! TLC wraps each `_POSSIBLE P` in `_Possible!_Track(P, "P")`, which counts in a named
//! register how often P held, and adds it to the CONSTRAINTs when P is a state predicate and to
//! the ACTION_CONSTRAINTs when it is an action (`SpecProcessor.processConfigPossible`). It is
//! TRUE, so it prunes nothing, and it is evaluated where those are: a state predicate on every
//! initial state and every successor Next generates, each copy, that the cfg's own CONSTRAINTs
//! keep; an action on every step to such a successor that the cfg's own ACTION_CONSTRAINTs
//! keep too. Once the check is done TLC checks `_Possible!_CheckName("P")` for each, in cfg
//! order, after the command line's postconditions and before the cfg's, and the first P with
//! no witness prints the counts and is TLC's error `The _POSSIBLE predicate P ... was never
//! witnessed.` (exit 10 when the check found nothing else)
//!
//! The runner's labeled search writes what TLC evaluates them on, up to where one-worker TLC
//! stops, as a witness log of JSON lines: `{"s": {var: TLA+ text}}` for each state as the search
//! meets it, numbered from 0, `{"i": n}` for each initial state it starts from, `{"e": [from,
//! to, copies]}` for each run of copies of a kept successor, and `{"inexact": why}` when where
//! TLC stopped is not known. This module evaluates each predicate over that log, as TLC would.
//! The model keeps each initial state once, and under a VIEW one per view, while TLC evaluates
//! the CONSTRAINTs, and so the state predicates, on every copy Init gives before it
//! fingerprints it, so the initial states are counted from Init's own branches. TLC computes
//! them on its main thread, whose register writes land on every worker, so with N workers
//! `_Counts`, the sum over the workers, counts each initial state N times; the successors are
//! split among the workers, which leaves their sum one worker's
//!
//! TLC evaluates the predicates as it explores, so one that fails to evaluate stops TLC there
//! with that error, before the state's invariants. On an initial state that is TLC's error
//! computing the initial states (exit 75), before anything the search finds after them, which
//! warpspec reports as TLC does; on a state the search met, and for one that prints as TLC
//! explores, warpspec does not reproduce it, and says so

use std::collections::{BTreeMap, HashMap, HashSet};
use std::io::BufRead;
use std::path::Path;
use std::rc::Rc;

use serde_json::Value;
use warpspec_syntax::lower::{Ast, Module};
use warpspec_syntax::resolved::Level;

use crate::alias::{FirstStop, const_bool, first_stop, parse_value};
use crate::cfg::Base;
use crate::cv::CV;
use crate::rt;
use crate::stage::{Cx, Gen, Kind, Unreadable, V};

/// One `_POSSIBLE` predicate, as the cfg names it
pub struct Pred<'a> {
    pub name: String,
    /// Where its definition's right-hand side is, as TLC names it
    pub location: String,
    /// The body evaluated, through the cfg's substitutions
    body: &'a Ast,
    /// An action, which TLC counts on steps, rather than a state predicate
    action: bool,
}

/// The cfg's `_POSSIBLE` predicates, in order; the generation checked each names an operator
/// without parameters below temporal level
pub fn preds<'a>(
    g: &Gen<'a>,
    modules: &[Module],
    names: &[String],
    levels: &HashMap<String, Level>,
    location: impl Fn(&[Module], &str) -> Option<String>,
) -> Result<Vec<Pred<'a>>, String> {
    names
        .iter()
        .map(|name| {
            let op = g
                .subst
                .get(name.as_str())
                .map_or(name.as_str(), String::as_str);
            let def = g
                .defs
                .get(op)
                .ok_or_else(|| format!("_POSSIBLE {name}: no operator {op} is defined"))?;
            Ok(Pred {
                name: name.clone(),
                location: location(modules, op).unwrap_or_else(|| op.to_string()),
                body: &def.body,
                action: levels.get(op).copied().unwrap_or(Level::State) >= Level::Action,
            })
        })
        .collect()
}

/// How often each predicate held, in cfg order: None for one TLC never evaluated, which
/// `_Possible!_Counts` leaves out
pub type Counts = Vec<Option<u64>>;

/// What replaying the run, up to where it stopped, proves about every evaluation of the
/// predicates TLC made there
#[derive(Clone, Debug)]
pub enum Replay {
    /// Every one succeeded, and each predicate held this often
    Clean(Counts),
    /// One stops TLC where it evaluates it
    Stops(Stop),
    /// Whether every one succeeded is not known, for this reason, so neither is whether TLC
    /// stopped on one before anything the run went on to find
    Unknown(String),
}

impl Replay {
    /// What counting the predicates (`counted`) proves. When it cannot tell, Init's copies,
    /// all of which TLC computes before its search, still tell whether one fails there, which
    /// stops TLC before anything else; not when TLC stopped on an initial state, past which
    /// it computed none
    pub fn of(g: &Gen, cfg: &Base, preds: &[Pred], counted: Result<Counts, Uncounted>) -> Self {
        match counted {
            // `_Track` counts in TLC's 32-bit integers, which overflow past this
            Ok(c) if c.iter().flatten().any(|&n| n > i32::MAX as u64) => Replay::Unknown(
                "a _POSSIBLE predicate held more often than TLC's 32-bit integers count, where TLC's _Track fails with an overflow".into(),
            ),
            Ok(c) => Replay::Clean(c),
            Err(Uncounted::Stops(s)) => Replay::Stops(s),
            Err(Uncounted::AtInitStop(why)) => Replay::Unknown(why),
            Err(Uncounted::Inexact(why)) => match init_held(g, cfg, preds) {
                Err(Uncounted::Stops(s)) => Replay::Stops(s),
                Ok(_) | Err(Uncounted::Inexact(_) | Uncounted::AtInitStop(_)) => {
                    Replay::Unknown(why)
                }
            },
        }
    }
}

/// Why the predicates were not counted as TLC counts them
#[derive(Clone, Debug)]
pub enum Uncounted {
    /// What TLC evaluated them on, or their value, is not known
    Inexact(String),
    /// What TLC evaluated them on is not known, and TLC stopped on an initial state at a
    /// place in Init's order warpspec does not know, so it may not have computed the copies
    /// after it
    AtInitStop(String),
    /// A predicate stops TLC where TLC evaluates it
    Stops(Stop),
}

/// A predicate that stops TLC where TLC evaluates it
#[derive(Clone, Debug)]
pub struct Stop {
    pub name: String,
    pub cause: Cause,
}

/// Why a predicate stops TLC
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cause {
    /// It prints or sets TLC's registers, as TLC does while it explores, which warpspec does
    /// not reproduce
    Effects,
    /// It fails to evaluate, with this error, on a state the search met, where TLC stops its
    /// search, which warpspec does not reproduce
    Fails(String),
    /// It fails to evaluate, with this error, on an initial state, where TLC stops computing
    /// them (exit 75) before anything its search would find, which warpspec reports as TLC
    /// does
    InitFails(String),
}

impl Stop {
    pub fn message(&self) -> String {
        match &self.cause {
            Cause::Effects => "it prints or sets TLC's registers as the search evaluates it, as TLC does while it explores".into(),
            Cause::InitFails(error) => error.clone(),
            Cause::Fails(error) => format!(
                "evaluating it on a state the search met fails ({error}), where TLC stops its search with that error, before the state's invariants"
            ),
        }
    }
}

impl Uncounted {
    /// The same failure, met on an initial state
    fn at_init(self) -> Self {
        match self {
            Uncounted::Stops(Stop {
                name,
                cause: Cause::Fails(error),
            }) => Uncounted::Stops(Stop {
                name,
                cause: Cause::InitFails(error),
            }),
            other => other,
        }
    }
}

impl From<String> for Uncounted {
    fn from(m: String) -> Self {
        Uncounted::Inexact(m)
    }
}

impl From<&str> for Uncounted {
    fn from(m: &str) -> Self {
        Uncounted::Inexact(m.to_string())
    }
}

/// Counts each of `preds` over Init's states and the witness log at `log`, in the order TLC
/// evaluates them, summed over TLC's `workers` as `_Counts` sums them; an error says why
/// TLC's counts are not known, or that TLC would stop its search evaluating a predicate
pub fn count(
    g: &Gen,
    cfg: &Base,
    preds: &[Pred],
    log: &Path,
    models: &HashSet<String>,
    workers: u64,
) -> Result<Counts, Uncounted> {
    let file = std::fs::File::open(log)
        .map_err(|e| format!("the run wrote no witness log ({}: {e})", log.display()))?;
    let mut states: Vec<State> = Vec::new();
    let mut counts: Counts = vec![None; preds.len()];
    let bump = |counts: &mut Counts, i: usize, held: bool, copies: u64| {
        let c = counts[i].get_or_insert(0);
        if held {
            *c = c.saturating_add(copies);
        }
    };
    // Init's copies, counted once the log shows the search got past its initial states
    let mut inits_counted = false;
    let mut count_inits = |counts: &mut Counts| -> Result<(), Uncounted> {
        if std::mem::replace(&mut inits_counted, true) {
            return Ok(());
        }
        for h in init_held(g, cfg, preds)? {
            for (p, h) in h.iter().enumerate() {
                if let Some(h) = h {
                    bump(counts, p, *h, workers);
                }
            }
        }
        Ok(())
    };
    for line in std::io::BufReader::new(file).lines() {
        let line = line.map_err(|e| format!("read the witness log: {e}"))?;
        let v: Value =
            serde_json::from_str(&line).map_err(|e| format!("the witness log: {e}: {line}"))?;
        if let Some(why) = v.get("inexact").and_then(Value::as_str) {
            return Err(why.into());
        }
        if let Some(why) = v.get("init_violated").and_then(Value::as_str) {
            return at_init_stop(g, cfg, preds, workers, why, true);
        }
        if let Some(why) = v.get("init_unplaced").and_then(Value::as_str) {
            return at_init_stop(g, cfg, preds, workers, why, false);
        }
        if let Some(s) = v.get("s") {
            states.push(State::parse(g, s, models)?);
        } else if v.get("i").is_some_and(Value::is_u64) {
            // the search starts from it; Init's copies are counted from Init itself
        } else if let Some([a, b, m]) = v
            .get("e")
            .and_then(Value::as_array)
            .and_then(|e| <&[Value; 3]>::try_from(e.as_slice()).ok())
        {
            let ix = |x: &Value| {
                x.as_u64()
                    .map(|i| i as usize)
                    .ok_or("a witness log edge is not [from, to, copies]")
            };
            let (a, b, m) = (ix(a)?, ix(b)?, ix(m)? as u64);
            count_inits(&mut counts)?;
            let held = state_holds(g, preds, &mut states, b)?;
            for (p, pred) in preds.iter().enumerate() {
                match (pred.action, held[p]) {
                    (false, Some(h)) => bump(&mut counts, p, h, m),
                    (false, None) => {}
                    (true, _) => {
                        let (from, to) = (state(&states, a)?, state(&states, b)?);
                        let unreadable = Unreadable {
                            now: from.unread.clone(),
                            next: to.unread.clone(),
                        };
                        let h = holds(g, pred, &from.vals, &to.assigns, unreadable)?;
                        bump(&mut counts, p, h, m);
                    }
                }
            }
        } else {
            return Err(format!("the witness log has a line it does not know: {line}").into());
        }
    }
    count_inits(&mut counts)?;
    Ok(counts)
}

/// Whether each predicate holds on each copy of Init's states TLC evaluates it on, all of
/// which TLC computes before its search. One that fails to evaluate on every initial state
/// (with no CONSTRAINT-pruned initial states) is TLC's placed error on the first initial state
/// (1 generated, 0 distinct, 0 queued); otherwise which initial states TLC computed before it
/// is not known
fn init_held(g: &Gen, cfg: &Base, preds: &[Pred]) -> Result<Vec<Vec<Option<bool>>>, Uncounted> {
    let copies = init_copies(g, cfg)?;
    let mut held = Vec::new();
    let mut failed: Option<Stop> = None;
    for vals in copies.kept {
        let mut s = State {
            assigns: (*vals).clone(),
            vals,
            unread: BTreeMap::new(),
            held: None,
        };
        match held_in(g, preds, &mut s).map_err(Uncounted::at_init) {
            Ok(h) => held.push(h),
            Err(Uncounted::Stops(
                e @ Stop {
                    cause: Cause::InitFails(_),
                    ..
                },
            )) => match &failed {
                None => failed = Some(e),
                Some(f) if f.cause == e.cause => {}
                Some(_) => {
                    return Err(Uncounted::Inexact(
                        "the _POSSIBLE predicates fail to evaluate on initial states with different errors, and which of them TLC computes first is not known".into(),
                    ));
                }
            },
            Err(e) => return Err(e),
        }
    }
    match failed {
        Some(e) if held.is_empty() && !copies.pruned => Err(Uncounted::Stops(e)),
        Some(_) => Err(Uncounted::Inexact(
            "a _POSSIBLE predicate fails to evaluate on an initial state, and which initial states TLC computed before it is not known".into(),
        )),
        None => Ok(held),
    }
}

/// What TLC evaluated the predicates on when it stopped on an initial state (`why`): one
/// that fails an invariant or a PROPERTY, or whose check or computing raised an error, as
/// TLC evaluates the predicates on each before it checks it. When `placed` is false (more
/// than one initial state failed, or a pruned one did), only a predicate error raised on
/// every initial copy stands, since which failing state TLC stopped on is not known. When
/// that is not known, neither is whether TLC computed the copies after it
pub fn at_init_stop(
    g: &Gen,
    cfg: &Base,
    preds: &[Pred],
    workers: u64,
    why: &str,
    placed: bool,
) -> Result<Counts, Uncounted> {
    at_init_violation(g, cfg, preds, workers, why, placed).map_err(|e| match e {
        Uncounted::Inexact(why) => Uncounted::AtInitStop(why),
        e => e,
    })
}

/// What TLC evaluated the predicates on when it stopped on an initial state (`why`), which
/// it checks after them:
/// each copy of Init's states the CONSTRAINTs keep, in an order warpspec does not know, up
/// to the first that fails a predicate, where TLC stops with that error, or the check.
/// Only what holds whatever the order is given
fn at_init_violation(
    g: &Gen,
    cfg: &Base,
    preds: &[Pred],
    workers: u64,
    why: &str,
    placed: bool,
) -> Result<Counts, Uncounted> {
    let unknown = || {
        Uncounted::Inexact(format!(
            "{why}, and which initial states TLC computed before it is not known"
        ))
    };
    let copies = init_copies(g, cfg)?;
    // a state the CONSTRAINTs prune has its invariants checked but no predicate evaluated
    if copies.pruned || copies.kept.is_empty() {
        return Err(unknown());
    }
    let mut failed: Option<Stop> = None;
    let mut held = Vec::new();
    for vals in &copies.kept {
        let mut s = State {
            assigns: (**vals).clone(),
            vals: vals.clone(),
            unread: BTreeMap::new(),
            held: None,
        };
        match held_in(g, preds, &mut s).map_err(Uncounted::at_init) {
            Ok(h) => held.push(h),
            Err(Uncounted::Stops(
                e @ Stop {
                    cause: Cause::InitFails(_),
                    ..
                },
            )) => match &failed {
                None => failed = Some(e),
                Some(f) if f.cause == e.cause => {}
                Some(_) => {
                    return Err(Uncounted::Inexact(
                        "the _POSSIBLE predicates fail to evaluate on initial states with different errors, and which of them TLC computes first is not known".into(),
                    ));
                }
            },
            Err(e) => return Err(e),
        }
    }
    let mut counts: Counts = vec![None; preds.len()];
    match failed {
        // whichever copy TLC computes first stops its search with the error
        Some(e) if held.is_empty() => return Err(Uncounted::Stops(e)),
        Some(_) => return Err(unknown()),
        None => {}
    }
    if !placed {
        return Err(Uncounted::Inexact(why.to_string()));
    }
    let one_state = copies.kept.iter().all(|v| same_state(v, &copies.kept[0]));
    let never = held.iter().flatten().all(|h| *h != Some(true));
    if !one_state && !never {
        return Err(unknown());
    }
    // the first copy fails the invariant when every copy is one state, and when none
    // witnesses any predicate how many TLC computed changes no count
    for (p, h) in held[0].iter().enumerate() {
        if let Some(h) = h {
            let c = counts[p].get_or_insert(0);
            if *h {
                *c = c.saturating_add(workers);
            }
        }
    }
    Ok(counts)
}

/// Whether two states give their variables the same values
fn same_state(a: &BTreeMap<String, V>, b: &BTreeMap<String, V>) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|((x, u), (y, w))| x == y && matches!((u, w), (V::C(u), V::C(w)) if u == w))
}

/// Init's states as TLC evaluates the state predicates on them
struct InitCopies {
    /// Each copy TLC evaluates the predicates on, in order: every state of each of Init's
    /// branches the cfg's own CONSTRAINTs keep, repeats included
    kept: Vec<Rc<BTreeMap<String, V>>>,
    /// Whether the CONSTRAINTs pruned any
    pruned: bool,
}

fn init_copies(g: &Gen, cfg: &Base) -> Result<InitCopies, Uncounted> {
    let (init, env) = match (&cfg.spec, &cfg.init) {
        (Some(s), _) => crate::conjoin_inits(
            g.spec_parts(s)
                .map_err(|m| format!("Init's states: {m:?}"))?
                .init,
        )
        .ok_or("the SPECIFICATION names no Init")?,
        (None, Some(i)) => (
            &g.defs
                .get(g.resolved(i))
                .ok_or_else(|| format!("INIT {i} is not defined"))?
                .body,
            None,
        ),
        (None, None) => return Err("the cfg names no Init".into()),
    };
    let brs = g
        .enumerate(
            init,
            &env,
            Cx {
                init: true,
                init_copies: true,
                when: rt::When::Init,
                ..Default::default()
            },
        )
        .map_err(|m| format!("Init's states: {m}"))?;
    let mut out = InitCopies {
        kept: Vec::new(),
        pruned: false,
    };
    for b in brs {
        if !b.checks.is_empty() || !b.pre.is_empty() || !b.post.is_empty() {
            return Err(
                "which of Init's states TLC computed is not known, as Init evaluates an expression that may raise an error".into(),
            );
        }
        if b.dead {
            continue;
        }
        // a branch over a set's members stands for one copy per member, in order
        for assigns in b.init_states() {
            let mut vals = BTreeMap::new();
            for v in &g.vars {
                match assigns.get(v) {
                    Some(V::C(c)) => vals.insert(v.clone(), V::C(c.clone())),
                    _ => return Err(format!("Init leaves {v} unassigned or not constant").into()),
                };
            }
            let vals = Rc::new(vals);
            // TLC evaluates the CONSTRAINTs in order up to the first that is false, and the
            // _POSSIBLE predicates, which follow them, only on a state they all keep
            let mut kept = true;
            for c in &cfg.constraints {
                let mut cx = Cx {
                    over: Some(vals.clone()),
                    ..Default::default()
                };
                match g.ev(&mut cx, &None, &Ast::Ident(c.clone())) {
                    Ok(V::C(CV::Bool(x))) if cx.checks.is_empty() && cx.failed.is_none() => {
                        if !x {
                            kept = false;
                            break;
                        }
                    }
                    _ => {
                        return Err(format!(
                        "CONSTRAINT {c} cannot be evaluated on an initial state as TLC evaluates it"
                    )
                    .into());
                    }
                }
            }
            if kept {
                out.kept.push(vals);
            } else {
                out.pruned = true;
            }
        }
    }
    Ok(out)
}

/// `_Possible!_Counts`: each predicate TLC evaluated and its count. `CV::rec` keeps a
/// record's fields sorted, so `printed` gives the text TLC prints for it
pub fn record(preds: &[Pred], counts: &Counts) -> CV {
    match fields(preds, counts) {
        f if f.is_empty() => CV::Tup(Vec::new()),
        f => CV::rec(f),
    }
}

/// The counts as `_CheckName`'s `PrintT` prints them: TLC normalizes the record, which orders
/// its fields as it interned the names, so `rank` gives each name's place
pub fn printed(preds: &[Pred], counts: &Counts, rank: impl Fn(&str) -> Option<usize>) -> String {
    let mut f = fields(preds, counts);
    if f.is_empty() {
        return "<<>>".into();
    }
    // a name TLC interned while it read the spec has a rank, and one it did not follows
    f.sort_by_key(|(n, _)| rank(n).unwrap_or(usize::MAX));
    crate::const_eval::to_tlc_string(&CV::Rec(f))
}

fn fields(preds: &[Pred], counts: &Counts) -> Vec<(String, CV)> {
    preds
        .iter()
        .zip(counts)
        .filter_map(|(p, c)| {
            c.map(|c| {
                (
                    p.name.clone(),
                    CV::Int(i64::try_from(c).unwrap_or(i64::MAX)),
                )
            })
        })
        .collect()
}

/// A state of the witness log, and whether each state predicate holds in it, once evaluated
struct State {
    /// Its variables, as the unprimed variables read them
    vals: Rc<BTreeMap<String, V>>,
    /// Its variables, as an action's primed variables read them
    assigns: BTreeMap<String, V>,
    /// Its variables that cannot be read as the model holds them, with why
    unread: BTreeMap<String, String>,
    held: Option<Vec<Option<bool>>>,
}

impl State {
    fn parse(g: &Gen, s: &Value, models: &HashSet<String>) -> Result<Self, String> {
        let s = s
            .as_object()
            .ok_or("a witness log state is not an object")?;
        let mut cvs = BTreeMap::new();
        for v in &g.vars {
            let text = s
                .get(v)
                .and_then(Value::as_str)
                .ok_or_else(|| format!("a witness log state gives no TLA+ text for {v}"))?;
            let cv = parse_value(text, models).map_err(|m| format!("{v}: {m}"))?;
            cvs.insert(v.clone(), cv);
        }
        // read as the model read it, its sets held as TLC holds them; a predicate refuses
        // where it reads a variable whose places the model's reps do not follow
        let (vals, unread) = g.read_printed_state(&cvs);
        let unread = unread
            .into_iter()
            .map(|(v, m)| (v.clone(), format!("a witness log state's {v}: {m}")))
            .collect();
        Ok(Self {
            assigns: vals.clone(),
            vals: Rc::new(vals),
            unread,
            held: None,
        })
    }
}

fn state(states: &[State], i: usize) -> Result<&State, String> {
    states
        .get(i)
        .ok_or_else(|| format!("the witness log names state {i} before it gives it"))
}

/// Whether each state predicate holds in state `i`, evaluated once; None for an action
fn state_holds(
    g: &Gen,
    preds: &[Pred],
    states: &mut [State],
    i: usize,
) -> Result<Vec<Option<bool>>, Uncounted> {
    let s = states
        .get_mut(i)
        .ok_or_else(|| format!("the witness log names state {i} before it gives it"))?;
    held_in(g, preds, s)
}

/// Whether each state predicate holds in `s`, evaluated once; None for an action
fn held_in(g: &Gen, preds: &[Pred], s: &mut State) -> Result<Vec<Option<bool>>, Uncounted> {
    if let Some(h) = &s.held {
        return Ok(h.clone());
    }
    let mut held = Vec::with_capacity(preds.len());
    for p in preds {
        held.push(match p.action {
            true => None,
            false => {
                let unreadable = Unreadable {
                    now: s.unread.clone(),
                    next: BTreeMap::new(),
                };
                Some(holds(g, p, &s.vals, &BTreeMap::new(), unreadable)?)
            }
        });
    }
    s.held = Some(held.clone());
    Ok(held)
}

/// Why a predicate fails where an Assert in it is FALSE
const ASSERT_FAILS: &str = "the first argument of Assert evaluated to FALSE";

/// Why a predicate fails where a check of an error TLC raises fails
const CHECK_FAILS: &str = "an evaluation error, such as a function applied outside its domain";

/// Whether `pred` holds on the step from `cur` to `next`, which TLC evaluates as the
/// condition of `_Track`'s IF
fn holds(
    g: &Gen,
    pred: &Pred,
    cur: &Rc<BTreeMap<String, V>>,
    next: &BTreeMap<String, V>,
    unreadable: Unreadable,
) -> Result<bool, Uncounted> {
    let fails = |why: &str| {
        Uncounted::Stops(Stop {
            name: pred.name.clone(),
            cause: Cause::Fails(why.to_string()),
        })
    };
    let unknown = |why: &str| Uncounted::Inexact(format!("it cannot be evaluated: {why}"));
    let mut cx = Cx {
        over: Some(cur.clone()),
        assigns: next.clone(),
        unreadable: Rc::new(unreadable),
        ..Default::default()
    };
    let skipped = g.builtins.skipped_prints();
    let v = g.ev(&mut cx, &None, pred.body);
    let beyond = "its value depends on more than a state's variables and its successor's";
    // a check that stops the evaluation comes before the value or later error the staging
    // went on to
    match first_stop(&cx.checks) {
        Some(FirstStop::Raises(Kind::Assert)) => return Err(fails(ASSERT_FAILS)),
        Some(FirstStop::Raises(_)) => return Err(fails(CHECK_FAILS)),
        Some(FirstStop::Unsure(_)) => return Err(unknown(beyond)),
        Some(FirstStop::Placeholder(c)) => {
            return Err(unknown(&format!(
                "the model stops on its own limit there, past which TLC's value is unknown: {c}"
            )));
        }
        None => {}
    }
    let v = v.map_err(|m| match crate::cv::eval_message(&m) {
        Some(m) => fails(m),
        None => unknown(&m),
    })?;
    if let Some(m) = cx.failed.take() {
        return Err(fails(&m));
    }
    // TLC prints, and sets its registers, as it explores, which a count after the run cannot
    if g.builtins.skipped_prints() > skipped
        || !cx.effects.run().is_empty()
        || !cx.effects.start().is_empty()
    {
        return Err(Uncounted::Stops(Stop {
            name: pred.name.clone(),
            cause: Cause::Effects,
        }));
    }
    // over constants each check is a constant too, and one that fails is an error TLC raises
    for (code, kind) in &cx.checks {
        match (const_bool(code.code()), kind) {
            (Some(true), _) => {}
            (Some(false), Kind::Assert) => return Err(fails(ASSERT_FAILS)),
            (Some(false), Kind::Error(_)) => return Err(fails(CHECK_FAILS)),
            _ => return Err(unknown(beyond)),
        }
    }
    match v {
        V::C(CV::Bool(b)) => Ok(b),
        V::C(c) => Err(fails(&format!(
            "it is {}, not a Boolean",
            crate::const_eval::to_tlc_string(&c)
        ))),
        _ => Err(unknown(beyond)),
    }
}
