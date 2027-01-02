//! Trace conformance (`warpspec conform`) on tier 0 (`warpspec-interp`): checks whether a log
//! of real system states (JSON Lines or JSON array, flat or envelope, full or partial) is a
//! behavior of a spec, emitting the exact JSON schema that `src/conform.rs` deserializes.

use std::cell::Cell;
use std::collections::HashMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::time::Instant;

use serde_json::{Value as Json, json};
use warpspec_abi::wire::observe::{
    Actual, FailedCheck, LogError, Observation as Obs, RawLog, first_action_note,
    mixed_violation_note, raised_note, temporal_property, undecidable_note,
};

use warpspec_sema::plan::Uncounted;

use crate::action::{Sink, Succ, enumerate_from, enumerate_init};
use crate::check::{Breach, Checks, InModel, Limits, Stop, Verdict, first_invariant};
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{Machine, St, Stage};
use crate::fingerprint::{self, State};
use crate::load::Program;
use crate::memory::{BudgetedTable, BudgetedVec, Gate};
use crate::render::show_state;
use crate::startup::{Begun, Started, StartupMode, run_startup};
use crate::value::{Budget, Value};

fn hash_state(vals: &[Value]) -> u64 {
    let mut h = DefaultHasher::new();
    vals.hash(&mut h);
    h.finish()
}

fn hash_state_level(vals: &[Value], level: u64) -> u64 {
    let mut h = DefaultHasher::new();
    vals.hash(&mut h);
    level.hash(&mut h);
    h.finish()
}

/// Options for tier-0 trace conformance.
#[derive(Clone, Debug)]
pub struct ConformOptions<L = String> {
    pub log_text: L,
    pub hidden: u32,
    pub stutter: bool,
    pub invariants: bool,
    pub max_frontier: u64,
    pub nearest: usize,
    pub behavior: bool,
}

/// Failure running tier-0 trace conformance.
#[derive(Clone, Debug)]
pub enum ConformStop {
    /// A log parsing or variable/action resolution error (exit code 1).
    Log { line: Option<u64>, message: String },
    /// An interpreter or spec/cfg stop.
    Stop(Stop),
}

impl ConformStop {
    /// Explain a verdict reached before there was a model to match
    pub fn settled(verdict: Verdict) -> Self {
        let message = match verdict {
            Verdict::Assumption { message, .. } | Verdict::SpecError { message } => message,
            Verdict::TemporalError { property, failure } => format!("{property}: {failure}"),
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Violated { .. }
            | Verdict::InvariantError { .. }
            | Verdict::Deadlock
            | Verdict::PropertyViolated { .. }
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::InitError { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::ActionPropertyError { .. }
            | Verdict::Continued(_) => {
                return Self::Stop(Stop::Fault(
                    "startup returned a search verdict before matching the log".into(),
                ));
            }
        };
        Self::Stop(Stop::Spec(crate::check::SpecError::Written(message)))
    }
}

#[derive(Clone)]
struct Node {
    state: Vec<Value>,
    parent: Option<usize>,
    action: String,
    call: Option<String>,
    line: Option<usize>,
}

#[derive(Clone)]
struct Failed {
    node: usize,
    obs_line: usize,
    kind: FailedCheck,
    name: String,
}

#[derive(Clone)]
struct FrontierEntry {
    state: Vec<Value>,
    level: u64,
    clean: Option<usize>,
    violated: Option<(usize, Failed)>,
    failures: Vec<(FailedCheck, String)>,
}

impl FrontierEntry {
    fn rep_node(&self) -> usize {
        self.clean
            .or_else(|| self.violated.as_ref().map(|(id, _)| *id))
            .expect("frontier entry holds at least one node")
    }
}

/// Runs tier-0 trace conformance on `prog`, returning the JSON representation of `Run`.
pub(crate) fn run<'p>(
    prog: &'p Program,
    authority: crate::capability::Authority<'p>,
    opts: &ConformOptions,
    limits: Limits,
    stack: usize,
) -> Result<Json, ConformStop> {
    let start = Instant::now();
    let cutoff = crate::value::Cutoff {
        deadline: std::cell::Cell::new(limits.max_elapsed.map(|d| start + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, authority, cutoff, limits.memory, stack);
    let started =
        match run_startup(&m, StartupMode::Search, &mut Vec::new()).map_err(ConformStop::Stop)? {
            Begun::Searching(started) => started,
            Begun::Settled { verdict, .. } => return Err(ConformStop::settled(verdict)),
        };
    let options = ConformOptions {
        log_text: RawLog::parse(&opts.log_text)?,
        hidden: opts.hidden,
        stutter: opts.stutter,
        invariants: opts.invariants,
        max_frontier: opts.max_frontier,
        nearest: opts.nearest,
        behavior: opts.behavior,
    };
    run_started(&m, *started, &options, &limits)
}

/// Why matching cannot answer for this program, decided from the program alone so every
/// backend refuses it before matching, whether or not the walk would reach the construct
pub(crate) fn refusal(prog: &Program) -> Result<(), ConformStop> {
    let unsupported = |what: &str| Err(ConformStop::Stop(Stop::Unsupported(what.into())));
    // the walk checks no `_POSSIBLE` witness, which TLC reports on after its search
    if prog.possible {
        return Err(ConformStop::Stop(Stop::UncountedPossible(
            Uncounted::Conform,
        )));
    }
    // the walk keeps no behavior prefix per state, so `Trace` would show only the current one
    if prog.uses_trace {
        return unsupported("conform does not support TLCExt!Trace");
    }
    // the walk keeps no seen-state set, which `PickSuccessor` reads
    if prog.uses_pick_successor {
        return unsupported("conform does not support TLCExt!PickSuccessor");
    }
    Ok(())
}

pub(crate) fn run_started<'a>(
    m: &Machine<'a>,
    started: Started<'a>,
    opts: &ConformOptions<RawLog>,
    limits: &Limits,
) -> Result<Json, ConformStop> {
    // every entry to matching comes through here, so what it cannot answer is refused here
    refusal(m.prog)?;
    let r = walk(m, started, opts, Instant::now());
    if let Some(why) = m.limits.memory.stopped() {
        return Err(ConformStop::Stop(Stop::Memory(why)));
    }
    r.map_err(|e| match e {
        ConformStop::Stop(Stop::Unsupported(_) | Stop::Recovery { .. } | Stop::MaybeEval(_))
            if m.expired() =>
        {
            ConformStop::Stop(Stop::Limit(limits.passed()))
        }
        other => other,
    })
}

/// Match observations on the machine that evaluated the configuration and assumptions
fn walk<'a>(
    m: &Machine<'a>,
    started: Started<'a>,
    opts: &ConformOptions<RawLog>,
    start: Instant,
) -> Result<Json, ConformStop> {
    let prog = m.prog;
    let gate = Some(m.limits.memory.as_ref());
    let Started {
        init: init_expr,
        props,
        plan: temporal_plan,
        perms,
        ..
    } = started;
    let actions = m
        .actions
        .get()
        .expect("actions split at startup")
        .iter()
        .map(|a| {
            a.act
                .label()
                .call()
                .unwrap_or_else(|| a.act.name.to_string())
        })
        .collect::<Vec<_>>();
    let vars = prog.hir.vars.iter().map(String::as_str).collect::<Vec<_>>();
    let actions = actions.iter().map(String::as_str).collect::<Vec<_>>();
    let steps = opts.log_text.resolve(&vars, &actions)?.steps;
    let observations = steps.len() as u64;

    let checked_invs: Vec<String> = if opts.invariants {
        props.invariants.iter().map(|p| p.name.clone()).collect()
    } else {
        Vec::new()
    };
    let checked_props: Vec<String> = if opts.invariants {
        let mut names = Vec::new();
        for p in props.init_props.iter().chain(props.action_props.iter()) {
            if !names.contains(&p.name) {
                names.push(p.name.clone());
            }
        }
        names
    } else {
        Vec::new()
    };
    let unchecked_properties: Vec<String> = {
        let mut names = Vec::new();
        for t in &props.temporal {
            if !names.contains(&t.property) {
                names.push(t.property.clone());
            }
        }
        names
    };

    let mut notes: Vec<String> = first_action_note(&steps[0]).into_iter().collect();

    // the first error that left out initial states or successors. What was found still shows
    // that a log conforms, and nothing else follows from it
    let mut raised: Option<String> = None;
    let complete = |raised: &Option<String>| match raised {
        None => Ok(()),
        Some(why) => Err(ConformStop::Stop(Stop::Unsupported(why.clone()))),
    };
    // set where the error is about a state Init or Next gave: TLC cannot fingerprint it, or a
    // CONSTRAINT raises on an initial state. That stops the run in any case
    let unprepared = Cell::new(false);

    // only the full prepared state can answer observations, even under VIEW or SYMMETRY
    let prepare = |t: Succ<'_>, known: &Known, source: Option<(&[Value], u64)>, level| {
        m.with_levels(level, None, || -> R<Option<Vec<Value>>> {
            m.budget().tick()?;
            let parent = source.map(|(s, _)| s);
            match m
                .judge(parent, t.st(), level, known, Checks::All)
                .map_err(|(_, f)| f)?
            {
                InModel::NotBoolean(_, why) => Err(Fault::eval(why.to_string())),
                // no state of the model, so no behavior a log follows passes through it
                InModel::Pruned => Ok(None),
                InModel::Kept => {
                    let key = fingerprint::state_key(m, prog, &perms, State::Held(t), level)
                        .inspect_err(|_| unprepared.set(true))?;
                    Ok(Some(match key.state {
                        Some(state) => state.to_vec(),
                        None => t.iter().cloned().collect(),
                    }))
                }
            }
        })
    };

    // Stream Init states kept by CONSTRAINT, deduplicated through budgeted containers,
    // matching observation 0 and enforcing --max-frontier while enumerating.
    let first = &steps[0];
    let mut init_seen_states: BudgetedVec<Vec<Value>> = BudgetedVec::new();
    let mut init_seen_table: BudgetedTable<usize> = BudgetedTable::new();
    let mut init_missed: BudgetedVec<Vec<Value>> = BudgetedVec::new();
    let mut nodes: BudgetedVec<Node> = BudgetedVec::new();
    let mut frontier: BudgetedVec<FrontierEntry> = BudgetedVec::new();
    let mut init_count: u64 = 0;
    let mut limit_stop: Option<String> = None;
    let mut buf: Vec<Option<Value>> = vec![None; prog.hir.vars.len()];
    m.enter_stage(Stage::Init);
    let init_res = {
        let mut emit = |t: Succ<'_>, _act: &crate::action::Act, known: &Known| {
            let Some(vals) = prepare(t, known, None, 1).inspect_err(|_| unprepared.set(true))?
            else {
                return Ok(true);
            };
            let h = hash_state(&vals);
            if init_seen_table
                .find(h, |&idx| init_seen_states[idx] == vals)
                .is_some()
            {
                return Ok(true);
            }
            let idx = init_seen_states.len();
            init_seen_states.push(vals.clone(), gate, || "conformance Init states".into())?;
            init_seen_table.reserve(
                1,
                |&i| hash_state(&init_seen_states[i]),
                gate,
                || "conformance Init deduplication table".into(),
            )?;
            init_seen_table.insert_unique(h, idx, |&i| hash_state(&init_seen_states[i]));
            init_count += 1;

            if matches_obs(&vals, first, m.budget())? {
                if !init_missed.is_empty() {
                    init_missed.clear();
                }
                if (frontier.len() as u64) >= opts.max_frontier {
                    limit_stop = Some(format!(
                        "log line {} matched more than --max-frontier ({}) states",
                        first.line, opts.max_frontier
                    ));
                    return Ok(false);
                }
                let node_id = nodes.len();
                nodes.push(
                    Node {
                        state: vals.clone(),
                        parent: None,
                        action: "Initial predicate".to_string(),
                        call: None,
                        line: Some(first.line),
                    },
                    gate,
                    || "conformance trace nodes".into(),
                )?;
                let fail = if opts.invariants {
                    check_init_state(m, &props, temporal_plan.as_ref(), &vals)?
                } else {
                    None
                };
                let entry = match fail {
                    None => FrontierEntry {
                        state: vals,
                        level: 1,
                        clean: Some(node_id),
                        violated: None,
                        failures: Vec::new(),
                    },
                    Some((kind, name)) => FrontierEntry {
                        state: vals,
                        level: 1,
                        clean: None,
                        violated: Some((
                            node_id,
                            Failed {
                                node: node_id,
                                obs_line: first.line,
                                kind,
                                name: name.clone(),
                            },
                        )),
                        failures: vec![(kind, name)],
                    },
                };
                frontier.push(entry, gate, || "conformance frontier".into())?;
            } else if frontier.is_empty() {
                init_missed.push(vals, gate, || "conformance Init mismatch candidates".into())?;
            }
            Ok(true)
        };
        let mut sink = Sink::Succ(&mut emit);
        enumerate_init(m, init_expr, &mut buf, &mut sink, None)
    };
    m.enter_stage(Stage::Search);
    if let Err(e) = init_res {
        if e.fault.is_refusal() {
            return Err(e.fault.into());
        }
        let why = format!("Init evaluation failed: {}", e.fault.message());
        if unprepared.get() {
            return Err(ConformStop::Stop(Stop::Unsupported(why)));
        }
        raised = Some(why);
    }
    if let Some(why) = limit_stop {
        return Err(ConformStop::Stop(Stop::Limit(why)));
    }
    drop(init_seen_table);
    drop(init_seen_states);

    let mut explored: u64 = 0;

    if frontier.is_empty() {
        complete(&raised)?;
        let nearest = rank_init_candidates(
            prog,
            init_missed.as_slice(),
            first,
            opts.nearest,
            m.budget(),
        )
        .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?;
        return Ok(build_run_json(
            opts,
            observations,
            0,
            explored,
            0,
            0,
            start.elapsed().as_secs_f64(),
            &checked_invs,
            &checked_props,
            &unchecked_properties,
            notes,
            None,
            json!({
                "verdict": "init_mismatch",
                "mismatch": {
                    "line": first.line,
                    "expected": first.expected(&prog.hir.vars),
                    "nearest": nearest,
                    "init_states": init_count,
                }
            }),
        ));
    }
    drop(init_missed);

    let mut frontier_max = frontier.len() as u64;
    if frontier.iter().all(|e| e.clean.is_none()) {
        complete(&raised)?;
        if let Some(note) = mixed_failures(
            &frontier,
            nodes[frontier[0].rep_node()].line.expect("matched state"),
        ) {
            notes.push(note);
        }
        let (_, f) = frontier[0].violated.as_ref().expect("violated entry");
        let trace = build_trace(prog, m.budget(), nodes.as_slice(), f.node)
            .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?;
        return Ok(build_run_json(
            opts,
            observations,
            1,
            explored,
            frontier_max,
            0,
            start.elapsed().as_secs_f64(),
            &checked_invs,
            &checked_props,
            &unchecked_properties,
            notes,
            None,
            json!({
                "verdict": "violation",
                "violation": {
                    "line": f.obs_line,
                    "hidden": false,
                    "kind": f.kind,
                    "name": f.name,
                    "trace": trace,
                }
            }),
        ));
    }

    let mut matched: u64 = 1;
    let mut prev_line: usize = first.line;
    // like the compiled matcher, distinguish levels only when a runtime
    // operator can observe how a state was reached
    let track_level = crate::reach::observes_runtime(m);

    for obs in steps.iter().skip(1) {
        let mut next_map: BudgetedTable<usize> = BudgetedTable::new();
        let mut next_frontier: BudgetedVec<FrontierEntry> = BudgetedVec::new();
        let mut candidates: BudgetedVec<RawCandidate> = BudgetedVec::new();

        // 1. Stuttering steps (allowed when opts.stutter and obs names no action).
        if opts.stutter {
            for fe in frontier.iter() {
                let action_ok = obs.action.is_none();
                if action_ok
                    && matches_obs(&fe.state, obs, m.budget())
                        .map_err(|e| ConformStop::Stop(crate::check::stop(e)))?
                {
                    if !candidates.is_empty() {
                        candidates.clear();
                    }
                    admit_stutter(
                        fe,
                        obs.line,
                        &mut nodes,
                        &mut next_map,
                        &mut next_frontier,
                        gate,
                    )
                    .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?;
                    if (next_frontier.len() as u64) > opts.max_frontier {
                        return Err(ConformStop::Stop(Stop::Limit(format!(
                            "log line {} matched more than --max-frontier ({}) states",
                            obs.line, opts.max_frontier
                        ))));
                    }
                } else if next_frontier.is_empty() && opts.nearest > 0 {
                    candidates
                        .push(
                            RawCandidate {
                                state: fe.state.clone(),
                                level: fe.level,
                                action: "Stuttering".to_string(),
                                call: None,
                                action_matches: action_ok,
                                steps: vec!["Stuttering".to_string()],
                                from_node: fe.rep_node(),
                                from_line: prev_line,
                                is_stutter: true,
                            },
                            gate,
                            || "conformance mismatch candidates".into(),
                        )
                        .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?;
                }
            }
        }

        // collect steps in depth order before checking them. A dead end must not
        // change a register read by the checks on a matching path
        struct Source {
            entry: FrontierEntry,
            useful: bool,
            steps: Vec<String>,
            from_node: usize,
        }

        struct Edge {
            from: usize,
            hidden: Option<usize>,
            matched: Option<usize>,
            action: String,
            call: Option<String>,
        }

        let mut sources = BudgetedVec::new();
        let mut edges = BudgetedVec::new();
        for entry in frontier.iter() {
            sources.push(
                Source {
                    entry: entry.clone(),
                    useful: false,
                    steps: Vec::new(),
                    from_node: entry.rep_node(),
                },
                gate,
                || "conformance sources".into(),
            )?;
        }

        let mut layer = 0..sources.len();
        for depth in 0..=opts.hidden {
            if layer.is_empty() {
                break;
            }
            let mut hidden_map: BudgetedTable<usize> = BudgetedTable::new();
            let start = sources.len();
            for from in layer {
                let src = sources[from].entry.state.clone();
                let level = sources[from].entry.level;
                buf.fill(None);
                let _level = m.at_level(level);
                let mut limit = None;
                let mut emit = |t: Succ<'_>, act: &crate::action::Act, known: &Known| {
                    explored = explored
                        .checked_add(1)
                        .ok_or_else(|| Fault::unsupported("successor count overflow"))?;
                    let next = if track_level {
                        level
                            .checked_add(1)
                            .ok_or_else(|| Fault::unsupported("level overflow"))?
                    } else {
                        level
                    };
                    let Some(st) = prepare(t, known, Some((&src, level)), next)? else {
                        return Ok(true);
                    };
                    let label = act.label();
                    let action = label.name.to_string();
                    let call = label.call();
                    let action_matches = obs
                        .action
                        .as_ref()
                        .is_none_or(|a| a.slots.iter().any(|&k| u64::from(k) == act.split()));
                    let matched = if action_matches && matches_obs(&st, obs, m.budget())? {
                        candidates.clear();
                        let i = destination(&st, next, &mut next_map, &mut next_frontier, gate)?;
                        if next_frontier.len() as u64 > opts.max_frontier {
                            limit = Some(format!(
                                "log line {} matched more than --max-frontier ({}) states",
                                obs.line, opts.max_frontier
                            ));
                            return Ok(false);
                        }
                        Some(i)
                    } else {
                        if next_frontier.is_empty() && opts.nearest > 0 {
                            let mut steps = sources[from].steps.clone();
                            steps.push(call.clone().unwrap_or_else(|| action.clone()));
                            candidates.push(
                                RawCandidate {
                                    state: st.clone(),
                                    level: next,
                                    action: action.clone(),
                                    call: call.clone(),
                                    action_matches,
                                    steps,
                                    from_node: sources[from].from_node,
                                    from_line: prev_line,
                                    is_stutter: false,
                                },
                                gate,
                                || "conformance mismatch candidates".into(),
                            )?;
                        }
                        None
                    };
                    let hidden = if depth < opts.hidden {
                        let hash = hash_state_level(&st, next);
                        if let Some(&i) = hidden_map.find(hash, |&i| {
                            sources[i].entry.level == next && sources[i].entry.state == st
                        }) {
                            Some(i)
                        } else {
                            if (sources.len() - start) as u64 >= opts.max_frontier {
                                limit = Some(format!(
                                    "hidden step {} before log line {} exceeded --max-frontier ({}) states",
                                    depth + 1,
                                    obs.line,
                                    opts.max_frontier
                                ));
                                return Ok(false);
                            }
                            let i = sources.len();
                            let mut steps = sources[from].steps.clone();
                            steps.push(call.clone().unwrap_or_else(|| action.clone()));
                            sources.push(
                                Source {
                                    entry: FrontierEntry::pending(st, next),
                                    useful: false,
                                    steps,
                                    from_node: sources[from].from_node,
                                },
                                gate,
                                || "conformance hidden states".into(),
                            )?;
                            let key = |&i: &usize| {
                                hash_state_level(&sources[i].entry.state, sources[i].entry.level)
                            };
                            hidden_map
                                .reserve(1, key, gate, || "conformance hidden index".into())?;
                            hidden_map.insert_unique(hash, i, key);
                            Some(i)
                        }
                    } else {
                        None
                    };
                    if matched.is_some() || hidden.is_some() {
                        edges.push(
                            Edge {
                                from,
                                hidden,
                                matched,
                                action,
                                call,
                            },
                            gate,
                            || "conformance edges".into(),
                        )?;
                    }
                    Ok(true)
                };
                let mut sink = Sink::Succ(&mut emit);
                let mut action = 0;
                while let Err((at, e)) = enumerate_from(m, &src, &mut buf, &mut sink, action) {
                    if e.fault.is_refusal() {
                        return Err(e.fault.into());
                    }
                    let why = format!(
                        "action {} raised an error during conformance (incomplete successor expansion): {}",
                        e.action.as_deref().unwrap_or("Next"),
                        e.fault.message()
                    );
                    if unprepared.get() {
                        return Err(ConformStop::Stop(Stop::Unsupported(why)));
                    }
                    raised.get_or_insert(why);
                    // the actions after it take steps of their own
                    buf.fill(None);
                    action = at + 1;
                }
                if let Some(why) = limit {
                    return Err(ConformStop::Stop(Stop::Limit(why)));
                }
            }
            layer = start..sources.len();
        }

        // mark the ancestors of all matches, then evaluate each useful edge once,
        // even when it is both a hidden and an observed step
        for edge in edges.iter().rev() {
            if edge.matched.is_some() || edge.hidden.is_some_and(|i| sources[i].useful) {
                sources[edge.from].useful = true;
            }
        }
        for edge in edges.iter() {
            let hidden = edge.hidden.filter(|&i| sources[i].useful);
            let src = &sources[edge.from].entry;
            let dst = match (edge.matched, hidden) {
                (Some(i), _) => &next_frontier[i],
                (_, Some(i)) => &sources[i].entry,
                (None, None) => continue,
            };
            let failure = if opts.invariants && src.clean.is_some() {
                check_predicates(
                    m,
                    &props,
                    Some((&src.state, src.level)),
                    St::Full(&dst.state),
                    dst.level,
                )?
            } else {
                None
            };
            let mut paths = |line| {
                advance_paths(
                    src.clean,
                    src.violated.as_ref(),
                    &src.failures,
                    &dst.state,
                    &edge.action,
                    edge.call.clone(),
                    line,
                    obs.line,
                    failure.clone(),
                    &mut nodes,
                    gate,
                )
            };
            let logged = edge
                .matched
                .map(|i| paths(Some(obs.line)).map(|p| (i, p)))
                .transpose()?;
            if let Some(i) = hidden {
                let paths = paths(None)?;
                sources[i].entry.merge(paths);
            }
            if let Some((i, paths)) = logged {
                next_frontier[i].merge(paths);
            }
        }

        if next_frontier.is_empty() {
            complete(&raised)?;
            let last_states: Vec<Json> = frontier
                .iter()
                .take(opts.nearest)
                .map(|fe| state_vals_json(prog, m.budget(), &fe.state))
                .collect::<R<Vec<_>>>()
                .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?;
            let (nearest, from_node) = rank_step_candidates(
                prog,
                candidates.drain(..).collect(),
                obs,
                opts.nearest,
                m.budget(),
            )
            .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?;
            // with no candidate, as when a matched state deadlocks, show how the first was reached
            let trace = build_trace(
                prog,
                m.budget(),
                nodes.as_slice(),
                from_node.unwrap_or_else(|| frontier[0].rep_node()),
            )
            .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?;
            return Ok(build_run_json(
                opts,
                observations,
                matched,
                explored,
                frontier_max,
                0,
                start.elapsed().as_secs_f64(),
                &checked_invs,
                &checked_props,
                &unchecked_properties,
                notes,
                None,
                json!({
                    "verdict": "transition_mismatch",
                    "mismatch": {
                        "line": obs.line,
                        "expected": obs.expected(&prog.hir.vars),
                        "nearest": nearest,
                        "last_matched": {
                            "line": prev_line,
                            "total": frontier.len() as u64,
                            "states": last_states,
                        },
                        "trace": trace,
                    }
                }),
            ));
        }

        matched += 1;
        frontier = next_frontier;
        frontier_max = frontier_max.max(frontier.len() as u64);
        prev_line = obs.line;

        if frontier.iter().all(|e| e.clean.is_none()) {
            complete(&raised)?;
            if let Some(note) = mixed_failures(
                &frontier,
                nodes[frontier[0].rep_node()].line.expect("matched state"),
            ) {
                notes.push(note);
            }
            let (_, f) = frontier[0].violated.as_ref().expect("violated entry");
            let trace = build_trace(prog, m.budget(), nodes.as_slice(), f.node)
                .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?;
            let hidden = nodes[f.node].line.is_none();
            return Ok(build_run_json(
                opts,
                observations,
                matched,
                explored,
                frontier_max,
                0,
                start.elapsed().as_secs_f64(),
                &checked_invs,
                &checked_props,
                &unchecked_properties,
                notes,
                None,
                json!({
                    "verdict": "violation",
                    "violation": {
                        "line": f.obs_line,
                        "hidden": hidden,
                        "kind": f.kind,
                        "name": f.name,
                        "trace": trace,
                    }
                }),
            ));
        }
    }

    // All observations conformed; note any undecidable checks under partial observations.
    notes.extend(raised.as_deref().map(raised_note));
    let mut undecidable: Vec<(FailedCheck, String)> = Vec::new();
    for fe in frontier.iter() {
        for f in &fe.failures {
            if !undecidable.contains(f) {
                undecidable.push(f.clone());
            }
        }
    }
    for (kind, name) in undecidable {
        notes.push(undecidable_note(
            kind,
            &name,
            checked_invs.len() + checked_props.len() > 1,
        ));
    }

    let behavior = if opts.behavior {
        let clean_node = frontier
            .iter()
            .find_map(|fe| fe.clean)
            .unwrap_or_else(|| frontier[0].rep_node());
        Some(
            build_trace(prog, m.budget(), nodes.as_slice(), clean_node)
                .map_err(|f| ConformStop::Stop(crate::check::stop(f)))?,
        )
    } else {
        None
    };

    Ok(build_run_json(
        opts,
        observations,
        matched,
        explored,
        frontier_max,
        frontier.len() as u64,
        start.elapsed().as_secs_f64(),
        &checked_invs,
        &checked_props,
        &unchecked_properties,
        notes,
        behavior,
        json!({ "verdict": "conforms" }),
    ))
}

#[allow(clippy::too_many_arguments)]
fn build_run_json(
    opts: &ConformOptions<RawLog>,
    observations: u64,
    matched: u64,
    explored: u64,
    frontier_max: u64,
    frontier: u64,
    seconds: f64,
    invariants: &[String],
    properties: &[String],
    unchecked_properties: &[String],
    notes: Vec<String>,
    behavior: Option<Vec<Json>>,
    verdict_obj: Json,
) -> Json {
    let mut out = json!({
        "observations": observations,
        "matched": matched,
        "hidden": opts.hidden,
        "stutter": opts.stutter,
        "explored": explored,
        "frontier_max": frontier_max,
        "frontier": frontier,
        "seconds": seconds,
        "checked": {
            "invariants": invariants,
            "properties": properties,
        },
        "unchecked_properties": unchecked_properties,
        "notes": notes,
    });
    if let Some(b) = behavior {
        out["behavior"] = json!(b);
    }
    if let (Some(dst), Json::Object(src)) = (out.as_object_mut(), verdict_obj) {
        for (k, v) in src {
            dst.insert(k, v);
        }
    }
    out
}

fn admit_stutter(
    fe: &FrontierEntry,
    obs_line: usize,
    nodes: &mut BudgetedVec<Node>,
    next_map: &mut BudgetedTable<usize>,
    next_frontier: &mut BudgetedVec<FrontierEntry>,
    gate: Option<&Gate>,
) -> Result<(), Fault> {
    let clean = match fe.clean {
        Some(p) => {
            let id = nodes.len();
            nodes.push(
                Node {
                    state: fe.state.clone(),
                    parent: Some(p),
                    action: "Stuttering".to_string(),
                    call: None,
                    line: Some(obs_line),
                },
                gate,
                || "conformance trace nodes".into(),
            )?;
            Some(id)
        }
        None => None,
    };
    let violated = match fe.violated.as_ref() {
        Some((p, f)) => {
            let id = nodes.len();
            nodes.push(
                Node {
                    state: fe.state.clone(),
                    parent: Some(*p),
                    action: "Stuttering".to_string(),
                    call: None,
                    line: Some(obs_line),
                },
                gate,
                || "conformance trace nodes".into(),
            )?;
            Some((id, f.clone()))
        }
        None => None,
    };
    let idx = destination(&fe.state, fe.level, next_map, next_frontier, gate)?;
    next_frontier[idx].merge(AdvancedPaths {
        clean,
        violated,
        failures: fe.failures.clone(),
    });
    Ok(())
}

fn destination(
    state: &[Value],
    level: u64,
    map: &mut BudgetedTable<usize>,
    entries: &mut BudgetedVec<FrontierEntry>,
    gate: Option<&Gate>,
) -> R<usize> {
    let hash = hash_state_level(state, level);
    if let Some(&idx) = map.find(hash, |&i| {
        entries[i].level == level && entries[i].state == state
    }) {
        return Ok(idx);
    }
    let idx = entries.len();
    entries.push(FrontierEntry::pending(state.to_vec(), level), gate, || {
        "conformance frontier".into()
    })?;
    let key = |&i: &usize| hash_state_level(&entries[i].state, entries[i].level);
    map.reserve(1, key, gate, || "conformance frontier index".into())?;
    map.insert_unique(hash, idx, key);
    Ok(idx)
}

impl FrontierEntry {
    fn pending(state: Vec<Value>, level: u64) -> Self {
        Self {
            state,
            level,
            clean: None,
            violated: None,
            failures: Vec::new(),
        }
    }

    fn merge(&mut self, paths: AdvancedPaths) {
        self.clean = self.clean.or(paths.clean);
        if self.violated.is_none() {
            self.violated = paths.violated;
        }
        for failure in paths.failures {
            if !self.failures.contains(&failure) {
                self.failures.push(failure);
            }
        }
    }
}

impl From<Fault> for ConformStop {
    fn from(fault: Fault) -> Self {
        Self::Stop(crate::check::stop(fault))
    }
}

struct AdvancedPaths {
    clean: Option<usize>,
    violated: Option<(usize, Failed)>,
    failures: Vec<(FailedCheck, String)>,
}

#[allow(clippy::too_many_arguments)]
fn advance_paths(
    src_clean: Option<usize>,
    src_violated: Option<&(usize, Failed)>,
    src_failures: &[(FailedCheck, String)],
    state: &[Value],
    action: &str,
    call: Option<String>,
    node_line: Option<usize>,
    obs_line: usize,
    step_fail: Option<(FailedCheck, String)>,
    nodes: &mut BudgetedVec<Node>,
    gate: Option<&Gate>,
) -> Result<AdvancedPaths, Fault> {
    let mut new_clean = None;
    let mut new_viol = None;
    let mut new_fails = src_failures.to_vec();

    if let Some(p) = src_clean {
        let id = nodes.len();
        nodes.push(
            Node {
                state: state.to_vec(),
                parent: Some(p),
                action: action.to_string(),
                call: call.clone(),
                line: node_line,
            },
            gate,
            || "conformance trace nodes".into(),
        )?;
        match &step_fail {
            None => new_clean = Some(id),
            Some((kind, name)) => {
                new_viol = Some((
                    id,
                    Failed {
                        node: id,
                        obs_line,
                        kind: *kind,
                        name: name.clone(),
                    },
                ));
                let pair = (*kind, name.clone());
                if !new_fails.contains(&pair) {
                    new_fails.push(pair);
                }
            }
        }
    }
    if new_viol.is_none()
        && let Some((p, f)) = src_violated
    {
        let id = nodes.len();
        nodes.push(
            Node {
                state: state.to_vec(),
                parent: Some(*p),
                action: action.to_string(),
                call,
                line: node_line,
            },
            gate,
            || "conformance trace nodes".into(),
        )?;
        new_viol = Some((id, f.clone()));
    }
    Ok(AdvancedPaths {
        clean: new_clean,
        violated: new_viol,
        failures: new_fails,
    })
}

fn check_predicates<'p>(
    m: &Machine<'p>,
    props: &crate::startup::ResolvedChecks<'p>,
    source: Option<(&[Value], u64)>,
    state: St<'_>,
    level: u64,
) -> R<Option<(FailedCheck, String)>> {
    m.with_levels(level, None, || {
        let failed = |kind, name: &str, breach| match breach {
            Breach::False => Ok(Some((kind, name.to_owned()))),
            Breach::Error { .. } => {
                let kind = match kind {
                    FailedCheck::Invariant | FailedCheck::InvariantError => {
                        FailedCheck::InvariantError
                    }
                    FailedCheck::Initial | FailedCheck::Action | FailedCheck::PropertyError => {
                        FailedCheck::PropertyError
                    }
                };
                Ok(Some((kind, name.to_owned())))
            }
        };
        if let Some((i, breach)) = first_invariant(m, props, state)? {
            return failed(FailedCheck::Invariant, &props.invariants[i].name, breach);
        }
        match source {
            None => {
                if let Some((i, breach)) = m.init_properties(props, state)? {
                    return failed(FailedCheck::Initial, &props.init_props[i].name, breach);
                }
            }
            Some((parent, level)) => {
                if let Some((i, breach)) = m.action_properties(props, parent, state, level)? {
                    return failed(FailedCheck::Action, &props.action_props[i].name, breach);
                }
            }
        }
        Ok(None)
    })
}

fn check_init_state<'p>(
    m: &Machine<'p>,
    props: &crate::startup::ResolvedChecks<'p>,
    temporal_plan: Option<&crate::live::Plan<'p>>,
    state: &[Value],
) -> R<Option<(FailedCheck, String)>> {
    m.with_levels(1, None, || {
        // the property of the first of `atoms` whose evaluation raises an error TLC raises too
        let raises = |plan: &crate::live::Plan<'p>, atoms: &[usize]| {
            for &i in atoms {
                let atom = &plan.state[i];
                if let Err(fault) = crate::live::eval_state_raw(m, atom, state) {
                    Breach::raised(fault)?;
                    let property = atom.label.split(':').next().unwrap_or(&atom.label);
                    let name = temporal_property(property);
                    return Ok(Some((FailedCheck::PropertyError, name)));
                }
            }
            Ok::<_, Fault>(None)
        };
        // TLC adds the initial state to the tableau before the safety checks
        if let Some(plan) = temporal_plan
            && let Some(failed) = raises(plan, &plan.tableau_atoms)?
        {
            return Ok(Some(failed));
        }
        let failure = check_predicates(m, props, None, St::Full(state), 1)?;
        match temporal_plan {
            Some(plan) if failure.is_none() => raises(plan, &plan.source_atoms),
            _ => Ok(failure),
        }
    })
}

fn state_vals_json(prog: &Program, budget: Budget<'_>, state: &[Value]) -> R<Json> {
    let (_, vars, tla) = show_state(prog, budget, state.iter().map(Some))?;
    Ok(json!({ "vars": vars, "tla": tla }))
}

fn build_trace(prog: &Program, budget: Budget<'_>, nodes: &[Node], end: usize) -> R<Vec<Json>> {
    let mut chain = Vec::new();
    let mut cur = Some(end);
    while let Some(id) = cur {
        chain.push(id);
        cur = nodes[id].parent;
    }
    chain.reverse();
    chain
        .into_iter()
        .enumerate()
        .map(|(i, id)| {
            let n = &nodes[id];
            let (_, vars, tla) = show_state(prog, budget, n.state.iter().map(Some))?;
            let mut step = json!({
                "state": (i + 1) as u64,
                "line": n.line,
                "action": n.action,
                "vars": vars,
                "tla": tla,
            });
            if let Some(c) = &n.call {
                step["call"] = json!(c);
            }
            Ok(step)
        })
        .collect()
}

struct RawCandidate {
    state: Vec<Value>,
    /// The level it was reached at, which tells states apart as the frontier does
    level: u64,
    action: String,
    call: Option<String>,
    action_matches: bool,
    steps: Vec<String>,
    from_node: usize,
    from_line: usize,
    is_stutter: bool,
}

fn rank_init_candidates(
    prog: &Program,
    states: &[Vec<Value>],
    obs: &Obs,
    limit: usize,
    budget: Budget<'_>,
) -> R<Vec<Json>> {
    let mut ranked: Vec<(u64, usize, Vec<Json>, Json)> = states
        .iter()
        .enumerate()
        .map(|(idx, st)| {
            let diffs = compute_diffs(prog, st, obs, budget)?;
            let dist = diffs.len() as u64;
            Ok((dist, idx, diffs, state_vals_json(prog, budget, st)?))
        })
        .collect::<R<Vec<_>>>()?;
    ranked.sort_by_key(|(d, idx, _, _)| (*d, *idx));
    Ok(ranked
        .into_iter()
        .take(limit)
        .map(|(dist, _, diff, state)| {
            json!({
                "distance": dist,
                "action": "Initial predicate",
                "action_matches": true,
                "steps": ["Initial predicate"],
                "state": state,
                "diff": diff,
            })
        })
        .collect())
}

/// The `limit` candidates nearest to `obs`, each state once at its best rank, and the node the
/// nearest one steps from
fn rank_step_candidates(
    prog: &Program,
    cands: Vec<RawCandidate>,
    obs: &Obs,
    limit: usize,
    budget: Budget<'_>,
) -> R<(Vec<Json>, Option<usize>)> {
    let mut ranked: Vec<(u64, bool, bool, usize, RawCandidate, Vec<Json>)> = cands
        .into_iter()
        .enumerate()
        .map(|(idx, c)| {
            let diffs = compute_diffs(prog, &c.state, obs, budget)?;
            let dist = diffs.len() as u64 + u64::from(!c.action_matches);
            let act_miss = !c.action_matches;
            let stut = c.is_stutter;
            Ok((dist, act_miss, stut, idx, c, diffs))
        })
        .collect::<R<Vec<_>>>()?;
    ranked.sort_by_key(|(d, am, st, idx, _, _)| (*d, *am, *st, *idx));
    // sorted, the first offer of each state is its best one, and the earliest at that rank
    let mut kept: HashMap<u64, Vec<usize>> = HashMap::new();
    let mut first = vec![false; ranked.len()];
    for (i, (_, _, _, _, c, _)) in ranked.iter().enumerate() {
        let same = kept.entry(hash_state_level(&c.state, c.level)).or_default();
        if !same.iter().any(|&j| {
            let k = &ranked[j].4;
            k.level == c.level && k.state == c.state
        }) {
            same.push(i);
            first[i] = true;
        }
    }
    let mut first = first.into_iter();
    ranked.retain(|_| first.next().unwrap_or(false));
    ranked.truncate(limit);
    let from_node = ranked.first().map(|(_, _, _, _, c, _)| c.from_node);
    let out = ranked
        .into_iter()
        .map(|(dist, _, _, _, c, diff)| {
            let mut obj = json!({
                "distance": dist,
                "action": c.action,
                "action_matches": c.action_matches,
                "steps": c.steps,
                "state": state_vals_json(prog, budget, &c.state)?,
                "diff": diff,
                "from_line": c.from_line,
            });
            if let Some(call) = c.call {
                obj["call"] = json!(call);
            }
            Ok(obj)
        })
        .collect::<R<Vec<_>>>()?;
    Ok((out, from_node))
}

fn compute_diffs(prog: &Program, st: &[Value], obs: &Obs, budget: Budget<'_>) -> R<Vec<Json>> {
    let (_, vars, tla) = show_state(prog, budget, st.iter().map(Some))?;
    let mut diffs = Vec::new();
    for v in &obs.vars {
        if !v.value.matches(&actual(&st[v.var], budget)?) {
            let name = &prog.hir.vars[v.var];
            diffs.push(json!({
                "var": name, "expected": v.raw,
                "actual": vars[name], "actual_tla": tla[name],
            }));
        }
    }
    Ok(diffs)
}

fn matches_obs(st: &[Value], obs: &Obs, budget: Budget<'_>) -> R<bool> {
    for v in &obs.vars {
        if !v.value.matches(&actual(&st[v.var], budget)?) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn actual(v: &Value, budget: Budget<'_>) -> R<Actual> {
    let decode = |v: &Value| actual(v, budget);
    Ok(match v {
        Value::Misread(m) => decode(m.look())?,
        Value::Int(i) => Actual::Int(*i),
        Value::Bool(b) => Actual::Bool(*b),
        Value::Str(s) | Value::Model(s) => Actual::Text(s.as_str().to_owned()),
        Value::Seq(xs, _) => Actual::Seq(xs.iter().map(decode).collect::<R<_>>()?),
        Value::Set(xs) => Actual::Set(xs.iter().map(decode).collect::<R<_>>()?),
        Value::Rec(xs, _) => Actual::Rec(
            xs.iter()
                .map(|(k, v)| Ok((k.as_str().to_owned(), decode(v)?)))
                .collect::<R<_>>()?,
        ),
        Value::Fun(xs, _) => Actual::Fun(
            xs.iter()
                .map(|(k, v)| Ok((decode(k)?, decode(v)?)))
                .collect::<R<_>>()?,
        ),
        Value::LazyFun(_) => return decode(&v.graph_copy(budget)?),
        Value::Lazy(_) => Actual::Set(v.members(budget)?.iter().map(decode).collect::<R<_>>()?),
    })
}

impl From<LogError> for ConformStop {
    fn from(e: LogError) -> Self {
        Self::Log {
            line: e.line.map(|n| n as u64),
            message: e.message,
        }
    }
}

fn mixed_failures(frontier: &[FrontierEntry], line: usize) -> Option<String> {
    let mut failures = Vec::new();
    for failure in frontier.iter().flat_map(|entry| &entry.failures) {
        if !failures.contains(failure) {
            failures.push(failure.clone());
        }
    }
    (failures.len() > 1).then(|| mixed_violation_note(line, &failures))
}
