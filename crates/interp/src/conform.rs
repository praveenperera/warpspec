//! Trace conformance (`warpspec conform`) on tier 0 (`warpspec-interp`): checks whether a log
//! of real system states (JSON Lines or JSON array, flat or envelope, full or partial) is a
//! behavior of a spec, emitting the exact JSON schema that `src/conform.rs` deserializes.

use std::collections::HashSet;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::time::Instant;

use serde_json::{Map, Value as Json, json};

use crate::action::{Sink, Succ, enumerate_init, enumerate_named};
use crate::check::{Limits, Stop, run_startup, show_state};
use crate::diag::next_action_names;
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, St, Stage};
use crate::load::Program;
use crate::memory::{BudgetedTable, BudgetedVec, Gate};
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
pub struct ConformOptions {
    pub log_text: String,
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

struct Obs {
    line: u64,
    /// `(var_index, expected_json)`
    vars: Vec<(usize, Json)>,
    raw_vars: Map<String, Json>,
    action: Option<String>,
}

#[derive(Clone)]
struct Node {
    state: Vec<Value>,
    parent: Option<usize>,
    action: String,
    call: Option<String>,
    line: Option<u64>,
}

#[derive(Clone)]
struct Failed {
    node: usize,
    obs_line: u64,
    kind: &'static str,
    name: String,
}

struct FrontierEntry {
    state: Vec<Value>,
    level: u64,
    clean: Option<usize>,
    violated: Option<(usize, Failed)>,
    failures: Vec<(&'static str, String)>,
}

impl FrontierEntry {
    fn rep_node(&self) -> usize {
        self.clean
            .or_else(|| self.violated.as_ref().map(|(id, _)| *id))
            .expect("frontier entry holds at least one node")
    }
}

/// Runs tier-0 trace conformance on `prog`, returning the JSON representation of `Run`.
pub(crate) fn run(
    prog: &Program,
    opts: &ConformOptions,
    limits: Limits,
    stack: usize,
) -> Result<Json, ConformStop> {
    if prog.possible {
        return Err(ConformStop::Stop(Stop::Unsupported(
            "the cfg's _POSSIBLE".into(),
        )));
    }
    let start = Instant::now();
    let cutoff = crate::value::Cutoff {
        deadline: std::cell::Cell::new(limits.max_elapsed.map(|d| start + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, cutoff, limits.memory, stack);
    let r = run_inner(&m, prog, opts, start);
    if let Some(why) = m.memory.stopped() {
        return Err(ConformStop::Stop(Stop::Memory(why)));
    }
    r.map_err(|e| match e {
        ConformStop::Stop(Stop::Unsupported(_) | Stop::MaybeEval(_)) if m.expired() => {
            ConformStop::Stop(Stop::Limit(limits.passed()))
        }
        other => other,
    })
}

fn run_inner<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    opts: &ConformOptions,
    start: Instant,
) -> Result<Json, ConformStop> {
    let gate = Some(&m.memory);
    if let Some(fail) = run_startup(m, prog).map_err(ConformStop::Stop)? {
        let msg = match fail {
            crate::check::StartupFail::Assumption { message } => {
                format!("assumption failed: {message}")
            }
            crate::check::StartupFail::SpecError { message } => message,
        };
        return Err(ConformStop::Stop(Stop::Unsupported(msg)));
    }
    let Some(init_expr) = &prog.init else {
        return Err(ConformStop::Stop(Stop::Config(
            "The configuration file did not specify the initial state predicate.".into(),
        )));
    };

    let props = crate::live::resolve_props(m).map_err(ConformStop::Stop)?;
    let temporal_plan = if opts.invariants && !props.temporal.is_empty() {
        crate::live::Plan::new(m, &props.temporal).map_err(|e| {
            ConformStop::Stop(match e {
                crate::live::PlanError::Fault(Fault::MaybeEval(w)) => Stop::MaybeEval(w),
                crate::live::PlanError::Fault(Fault::Unsupported(w)) => Stop::Unsupported(w),
                crate::live::PlanError::Fault(other) => {
                    Stop::Unsupported(other.message().to_string())
                }
                crate::live::PlanError::Temporal { error, .. } => {
                    Stop::Unsupported(error.to_string())
                }
            })
        })?
    } else {
        None
    };

    let known_actions = next_action_names(prog);
    let steps = parse_and_resolve(&opts.log_text, &prog.vars, &known_actions)?;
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

    let mut notes: Vec<String> = Vec::new();
    if steps[0].action.is_some() {
        notes.push(format!(
            "log line {} names an action, which is not checked against Init",
            steps[0].line
        ));
    }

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
    let mut buf: Vec<Option<Value>> = vec![None; prog.vars.len()];
    m.stage.set(Stage::Init);
    m.level.set(0);
    let init_res = {
        let mut emit = |t: Succ<'_>, _act: &crate::action::Act, _known: &Known| {
            m.budget().tick()?;
            let vals: Vec<Value> = t.iter().cloned().collect();
            if !state_kept(m, prog, None, &vals, 1)? {
                return Ok(true);
            }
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

            if matches_obs(&vals, first, m.budget()) {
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
                    check_init_state(m, &props, temporal_plan.as_ref(), &vals, 1)?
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
        let mut sink = Sink::new(&mut emit);
        enumerate_init(m, init_expr, &mut buf, &mut sink, None)
    };
    m.stage.set(Stage::Search);
    if let Err(e) = init_res {
        return Err(ConformStop::Stop(match e.fault {
            Fault::Unsupported(w) => Stop::Unsupported(w),
            Fault::MaybeEval(w) => Stop::MaybeEval(w),
            f => Stop::Unsupported(format!("Init evaluation failed: {}", f.message())),
        }));
    }
    if let Some(why) = limit_stop {
        return Err(ConformStop::Stop(Stop::Limit(why)));
    }
    drop(init_seen_table);
    drop(init_seen_states);

    let mut explored: u64 = 0;

    if frontier.is_empty() {
        let nearest = rank_init_candidates(
            prog,
            init_missed.as_slice(),
            first,
            opts.nearest,
            m.budget(),
        )
        .map_err(|f| ConformStop::Stop(Stop::Unsupported(f.message().to_string())))?;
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
                    "expected": {
                        "vars": first.raw_vars,
                        "action": first.action,
                    },
                    "nearest": nearest,
                    "init_states": init_count,
                }
            }),
        ));
    }
    drop(init_missed);

    let mut frontier_max = frontier.len() as u64;
    if frontier.iter().all(|e| e.clean.is_none()) {
        let (_, f) = frontier[0].violated.as_ref().expect("violated entry");
        let trace = build_trace(prog, nodes.as_slice(), f.node)
            .map_err(|f| ConformStop::Stop(Stop::Unsupported(f.message().to_string())))?;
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

    let next_name: Rc<str> = Rc::from("Next");
    let mut matched: u64 = 1;
    let mut prev_line: u64 = first.line;

    for obs in steps.iter().skip(1) {
        let mut next_map: BudgetedTable<usize> = BudgetedTable::new();
        let mut next_frontier: BudgetedVec<FrontierEntry> = BudgetedVec::new();
        let mut candidates: BudgetedVec<RawCandidate> = BudgetedVec::new();
        let step_notes: Vec<String> = Vec::new();

        // 1. Stuttering steps (allowed when opts.stutter and obs names no action).
        if opts.stutter {
            for fe in frontier.iter() {
                let action_ok = obs.action.is_none();
                if action_ok && matches_obs(&fe.state, obs, m.budget()) {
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
                    .map_err(|f| ConformStop::Stop(Stop::Unsupported(f.message().to_string())))?;
                    if (next_frontier.len() as u64) > opts.max_frontier {
                        return Err(ConformStop::Stop(Stop::Limit(format!(
                            "log line {} matched more than --max-frontier ({}) states",
                            obs.line, opts.max_frontier
                        ))));
                    }
                } else if next_frontier.is_empty() {
                    candidates
                        .push(
                            RawCandidate {
                                state: fe.state.clone(),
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
                        .map_err(|f| {
                            ConformStop::Stop(Stop::Unsupported(f.message().to_string()))
                        })?;
                }
            }
        }

        // 2. Hidden steps (0..=opts.hidden) followed by 1 logged step of Next.
        #[derive(Clone)]
        struct HiddenEntry {
            state: Vec<Value>,
            level: u64,
            clean: Option<usize>,
            violated: Option<(usize, Failed)>,
            failures: Vec<(&'static str, String)>,
            steps: Vec<String>,
            from_node: usize,
        }

        let mut layer: BudgetedVec<HiddenEntry> = BudgetedVec::new();
        for fe in frontier.iter() {
            layer
                .push(
                    HiddenEntry {
                        state: fe.state.clone(),
                        level: fe.level,
                        clean: fe.clean,
                        violated: fe.violated.clone(),
                        failures: fe.failures.clone(),
                        steps: Vec::new(),
                        from_node: fe.rep_node(),
                    },
                    gate,
                    || "conformance hidden layer".into(),
                )
                .map_err(|f| ConformStop::Stop(Stop::Unsupported(f.message().to_string())))?;
        }

        for h in 0..=opts.hidden {
            let mut next_hidden_map: BudgetedTable<usize> = BudgetedTable::new();
            let mut next_hidden: BudgetedVec<HiddenEntry> = BudgetedVec::new();

            for src in layer.iter() {
                buf.iter_mut().for_each(|x| *x = None);
                m.level.set(src.level);
                let mut step_limit_stop: Option<String> = None;
                let res = {
                    let mut emit = |t: Succ<'_>, act: &crate::action::Act, _known: &Known| {
                        m.budget().tick()?;
                        explored += 1;
                        let st: Vec<Value> = t.iter().cloned().collect();
                        if !state_kept(m, prog, Some(&src.state), &st, src.level + 1)? {
                            return Ok(true);
                        }
                        let label = act.label();
                        let act_name = label.name.to_string();
                        let call = label.call();
                        let step_fail = if opts.invariants {
                            check_step_and_state(
                                m,
                                &props,
                                &src.state,
                                &st,
                                src.level,
                                src.level + 1,
                            )?
                        } else {
                            None
                        };

                        // A) Try matching this step directly against `obs`.
                        let action_ok = obs
                            .action
                            .as_deref()
                            .is_none_or(|want| action_matches(want, &act_name, call.as_deref()));
                        if action_ok && matches_obs(&st, obs, m.budget()) {
                            if !candidates.is_empty() {
                                candidates.clear();
                            }
                            admit_match(
                                src.clean,
                                src.violated.as_ref(),
                                &src.failures,
                                &st,
                                src.level + 1,
                                &act_name,
                                call.clone(),
                                obs.line,
                                step_fail.clone(),
                                &mut nodes,
                                &mut next_map,
                                &mut next_frontier,
                                gate,
                            )?;
                            if (next_frontier.len() as u64) > opts.max_frontier {
                                step_limit_stop = Some(format!(
                                    "log line {} matched more than --max-frontier ({}) states",
                                    obs.line, opts.max_frontier
                                ));
                                return Ok(false);
                            }
                        } else if next_frontier.is_empty() {
                            let mut cand_steps = src.steps.clone();
                            cand_steps.push(call.clone().unwrap_or_else(|| act_name.clone()));
                            candidates.push(
                                RawCandidate {
                                    state: st.clone(),
                                    action: act_name.clone(),
                                    call: call.clone(),
                                    action_matches: action_ok,
                                    steps: cand_steps,
                                    from_node: src.from_node,
                                    from_line: prev_line,
                                    is_stutter: false,
                                },
                                gate,
                                || "conformance mismatch candidates".into(),
                            )?;
                        }

                        // B) If more hidden steps are allowed, carry into next hidden layer.
                        if h < opts.hidden {
                            let mut hsteps = src.steps.clone();
                            hsteps.push(call.clone().unwrap_or_else(|| act_name.clone()));
                            let next_lvl = src.level + 1;
                            let AdvancedPaths {
                                clean: new_clean,
                                violated: new_viol,
                                failures: new_fails,
                            } = advance_paths(
                                src.clean,
                                src.violated.as_ref(),
                                &src.failures,
                                &st,
                                &act_name,
                                call,
                                None,
                                obs.line,
                                step_fail,
                                &mut nodes,
                                gate,
                            )?;
                            let hh = hash_state_level(&st, next_lvl);
                            if let Some(&idx) = next_hidden_map.find(hh, |&i| {
                                next_hidden[i].level == next_lvl && next_hidden[i].state == st
                            }) {
                                let existing = &mut next_hidden[idx];
                                if existing.clean.is_none() {
                                    existing.clean = new_clean;
                                }
                                if existing.violated.is_none() {
                                    existing.violated = new_viol;
                                }
                                for nf in new_fails {
                                    if !existing.failures.contains(&nf) {
                                        existing.failures.push(nf);
                                    }
                                }
                            } else {
                                if (next_hidden.len() as u64) >= opts.max_frontier {
                                    step_limit_stop = Some(format!(
                                        "hidden step {} before log line {} exceeded --max-frontier ({}) states",
                                        h + 1,
                                        obs.line,
                                        opts.max_frontier
                                    ));
                                    return Ok(false);
                                }
                                let idx = next_hidden.len();
                                next_hidden.push(
                                    HiddenEntry {
                                        state: st,
                                        level: next_lvl,
                                        clean: new_clean,
                                        violated: new_viol,
                                        failures: new_fails,
                                        steps: hsteps,
                                        from_node: src.from_node,
                                    },
                                    gate,
                                    || "conformance hidden layer".into(),
                                )?;
                                next_hidden_map.reserve(
                                    1,
                                    |&i| {
                                        hash_state_level(
                                            &next_hidden[i].state,
                                            next_hidden[i].level,
                                        )
                                    },
                                    gate,
                                    || "conformance hidden index".into(),
                                )?;
                                next_hidden_map.insert_unique(hh, idx, |&i| {
                                    hash_state_level(&next_hidden[i].state, next_hidden[i].level)
                                });
                            }
                        }
                        Ok(true)
                    };
                    let mut sink = Sink::new(&mut emit);
                    enumerate_named(
                        m, &prog.next, &None, &src.state, &mut buf, &next_name, &mut sink,
                    )
                };
                if let Err(e) = res {
                    return Err(match e.fault {
                        Fault::Unsupported(w) => ConformStop::Stop(Stop::Unsupported(w)),
                        Fault::MaybeEval(w) => ConformStop::Stop(Stop::MaybeEval(w)),
                        f => ConformStop::Stop(Stop::Unsupported(format!(
                            "action {} raised an error during conformance (incomplete successor expansion): {}",
                            e.action.as_deref().unwrap_or("Next"),
                            f.message()
                        ))),
                    });
                }
                if let Some(why) = step_limit_stop {
                    return Err(ConformStop::Stop(Stop::Limit(why)));
                }
            }
            layer = next_hidden;
        }

        if next_frontier.is_empty() {
            let last_states: Vec<Json> = frontier
                .iter()
                .take(opts.nearest)
                .map(|fe| state_vals_json(prog, &fe.state))
                .collect::<R<Vec<_>>>()
                .map_err(|f| ConformStop::Stop(Stop::Unsupported(f.message().to_string())))?;
            let (nearest, trace) = rank_step_candidates(
                prog,
                nodes.as_slice(),
                candidates.drain(..).collect(),
                obs,
                opts.nearest,
                m.budget(),
            )
            .map_err(|f| ConformStop::Stop(Stop::Unsupported(f.message().to_string())))?;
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
                        "expected": {
                            "vars": obs.raw_vars,
                            "action": obs.action,
                        },
                        "nearest": nearest,
                        "last_matched": {
                            "line": prev_line,
                            "total": frontier.len() as u64,
                            "states": last_states,
                        },
                        "trace": trace,
                        "notes": step_notes,
                    }
                }),
            ));
        }

        matched += 1;
        frontier = next_frontier;
        frontier_max = frontier_max.max(frontier.len() as u64);
        prev_line = obs.line;

        if frontier.iter().all(|e| e.clean.is_none()) {
            let (_, f) = frontier[0].violated.as_ref().expect("violated entry");
            let trace = build_trace(prog, nodes.as_slice(), f.node)
                .map_err(|f| ConformStop::Stop(Stop::Unsupported(f.message().to_string())))?;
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
    let mut undecidable: Vec<(&'static str, String)> = Vec::new();
    for fe in frontier.iter() {
        for f in &fe.failures {
            if !undecidable.contains(f) {
                undecidable.push(f.clone());
            }
        }
    }
    if !undecidable.is_empty() {
        let names: Vec<String> = undecidable
            .iter()
            .map(|(k, n)| format!("{k} {n}"))
            .collect();
        notes.push(format!(
            "partial observations leave whether {} failed undecidable: at least one consistent behavior satisfies all checks while another violates it",
            names.join(", ")
        ));
    }

    let behavior = if opts.behavior {
        let clean_node = frontier
            .iter()
            .find_map(|fe| fe.clean)
            .unwrap_or_else(|| frontier[0].rep_node());
        Some(
            build_trace(prog, nodes.as_slice(), clean_node)
                .map_err(|f| ConformStop::Stop(Stop::Unsupported(f.message().to_string())))?,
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
    opts: &ConformOptions,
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
    obs_line: u64,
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
    let h = hash_state_level(&fe.state, fe.level);
    if let Some(&idx) = next_map.find(h, |&i| {
        next_frontier[i].level == fe.level && next_frontier[i].state == fe.state
    }) {
        let existing = &mut next_frontier[idx];
        if existing.clean.is_none() {
            existing.clean = clean;
        }
        if existing.violated.is_none() {
            existing.violated = violated;
        }
        for f in &fe.failures {
            if !existing.failures.contains(f) {
                existing.failures.push(f.clone());
            }
        }
    } else {
        let idx = next_frontier.len();
        next_frontier.push(
            FrontierEntry {
                state: fe.state.clone(),
                level: fe.level,
                clean,
                violated,
                failures: fe.failures.clone(),
            },
            gate,
            || "conformance frontier".into(),
        )?;
        next_map.reserve(
            1,
            |&i| hash_state_level(&next_frontier[i].state, next_frontier[i].level),
            gate,
            || "conformance frontier index".into(),
        )?;
        next_map.insert_unique(h, idx, |&i| {
            hash_state_level(&next_frontier[i].state, next_frontier[i].level)
        });
    }
    Ok(())
}

struct AdvancedPaths {
    clean: Option<usize>,
    violated: Option<(usize, Failed)>,
    failures: Vec<(&'static str, String)>,
}

#[allow(clippy::too_many_arguments)]
fn advance_paths(
    src_clean: Option<usize>,
    src_violated: Option<&(usize, Failed)>,
    src_failures: &[(&'static str, String)],
    state: &[Value],
    action: &str,
    call: Option<String>,
    node_line: Option<u64>,
    obs_line: u64,
    step_fail: Option<(&'static str, String)>,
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
                        kind,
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

#[allow(clippy::too_many_arguments)]
fn admit_match(
    src_clean: Option<usize>,
    src_violated: Option<&(usize, Failed)>,
    src_failures: &[(&'static str, String)],
    state: &[Value],
    level: u64,
    action: &str,
    call: Option<String>,
    obs_line: u64,
    step_fail: Option<(&'static str, String)>,
    nodes: &mut BudgetedVec<Node>,
    next_map: &mut BudgetedTable<usize>,
    next_frontier: &mut BudgetedVec<FrontierEntry>,
    gate: Option<&Gate>,
) -> Result<(), Fault> {
    let AdvancedPaths {
        clean: new_clean,
        violated: new_viol,
        failures: new_fails,
    } = advance_paths(
        src_clean,
        src_violated,
        src_failures,
        state,
        action,
        call,
        Some(obs_line),
        obs_line,
        step_fail,
        nodes,
        gate,
    )?;
    let h = hash_state_level(state, level);
    if let Some(&idx) = next_map.find(h, |&i| {
        next_frontier[i].level == level && next_frontier[i].state == state
    }) {
        let existing = &mut next_frontier[idx];
        if existing.clean.is_none() {
            existing.clean = new_clean;
        }
        if existing.violated.is_none() {
            existing.violated = new_viol;
        }
        for nf in new_fails {
            if !existing.failures.contains(&nf) {
                existing.failures.push(nf);
            }
        }
    } else {
        let idx = next_frontier.len();
        next_frontier.push(
            FrontierEntry {
                state: state.to_vec(),
                level,
                clean: new_clean,
                violated: new_viol,
                failures: new_fails,
            },
            gate,
            || "conformance frontier".into(),
        )?;
        next_map.reserve(
            1,
            |&i| hash_state_level(&next_frontier[i].state, next_frontier[i].level),
            gate,
            || "conformance frontier index".into(),
        )?;
        next_map.insert_unique(h, idx, |&i| {
            hash_state_level(&next_frontier[i].state, next_frontier[i].level)
        });
    }
    Ok(())
}

pub(crate) fn state_kept<'a>(
    m: &Machine<'a>,
    prog: &'a Program,
    cur: Option<&[Value]>,
    next: &[Value],
    level: u64,
) -> Result<bool, Fault> {
    let prev = m.level.get();
    let state_constraints = || -> Result<bool, Fault> {
        m.level.set(level);
        for c in &prog.constraints {
            match m.eval(c, &None, &Ctx::succ(None, St::Full(next)))? {
                Value::Bool(true) => {}
                Value::Bool(false) => return Ok(false),
                v => {
                    return Err(Fault::eval(format!(
                        "CONSTRAINT evaluated to non-Boolean {v}"
                    )));
                }
            }
        }
        Ok(true)
    };
    let out = (|| -> Result<bool, Fault> {
        // state constraints see the candidate in Trace, action constraints see only its prefix
        let extend = !prog.constraints.is_empty() && m.trace_prefix.borrow().is_some();
        if extend {
            let rec = m.state_record(next)?;
            m.trace_prefix.borrow_mut().as_mut().unwrap().push(rec);
        }
        let kept = state_constraints();
        if extend {
            m.trace_prefix.borrow_mut().as_mut().unwrap().pop();
        }
        if !kept? {
            return Ok(false);
        }
        if let Some(cur) = cur {
            m.level.set(level.saturating_sub(1));
            let cx = Ctx::succ(Some(cur), St::Full(next));
            for c in &prog.action_constraints {
                match m.eval(c, &None, &cx)? {
                    Value::Bool(true) => {}
                    Value::Bool(false) => return Ok(false),
                    v => {
                        return Err(Fault::eval(format!(
                            "ACTION_CONSTRAINT evaluated to non-Boolean {v}"
                        )));
                    }
                }
            }
        }
        Ok(true)
    })();
    m.level.set(prev);
    out
}

fn check_init_state<'p>(
    m: &Machine<'p>,
    props: &crate::live::ResolvedProps<'p>,
    temporal_plan: Option<&crate::live::Plan<'p>>,
    state: &[Value],
    level: u64,
) -> Result<Option<(&'static str, String)>, Fault> {
    let prev = m.level.get();
    let out = (|| -> Result<Option<(&'static str, String)>, Fault> {
        m.level.set(level);
        // TLC checks an initial state in order:
        // 1. Initial tableau temporal atoms (`LiveCheck.addInitState`),
        // 2. Invariants,
        // 3. Initial-state PROPERTY conjuncts in cfg order,
        // 4. Remaining temporal state atoms (`OrderOfSolution.checkState`).
        if let Some(plan) = temporal_plan {
            for &atom_idx in &plan.tableau_atoms {
                let atom = &plan.state[atom_idx];
                match crate::live::eval_state_raw(m, atom, state) {
                    Ok(_) => {}
                    Err(Fault::Unsupported(w)) => return Err(Fault::Unsupported(w)),
                    Err(Fault::MaybeEval(w)) => return Err(Fault::MaybeEval(w)),
                    Err(_) => {
                        let prop_name = atom.label.split(':').next().unwrap_or(&atom.label).trim();
                        return Ok(Some((
                            "property evaluation error",
                            format!("temporal property {prop_name}"),
                        )));
                    }
                }
            }
        }
        for inv in &props.invariants {
            match m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(state))) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => return Ok(Some(("invariant", inv.name.clone()))),
                Ok(_)
                | Err(
                    Fault::Eval(_)
                    | Fault::Sourced(_)
                    | Fault::Undefined(_)
                    | Fault::Module(_)
                    | Fault::Overflow(_)
                    | Fault::Assert(_),
                ) => {
                    return Ok(Some(("invariant evaluation error", inv.name.clone())));
                }
                Err(u) => return Err(u),
            }
        }
        for prop in &props.init_props {
            match m.eval(prop.expr, &prop.env, &Ctx::succ(None, St::Full(state))) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => {
                    return Ok(Some(("initial-state property", prop.name.clone())));
                }
                Ok(_)
                | Err(
                    Fault::Eval(_)
                    | Fault::Sourced(_)
                    | Fault::Undefined(_)
                    | Fault::Module(_)
                    | Fault::Overflow(_)
                    | Fault::Assert(_),
                ) => {
                    return Ok(Some(("property evaluation error", prop.name.clone())));
                }
                Err(u) => return Err(u),
            }
        }
        if let Some(plan) = temporal_plan {
            for &atom_idx in &plan.source_atoms {
                let atom = &plan.state[atom_idx];
                match crate::live::eval_state_raw(m, atom, state) {
                    Ok(_) => {}
                    Err(Fault::Unsupported(w)) => return Err(Fault::Unsupported(w)),
                    Err(Fault::MaybeEval(w)) => return Err(Fault::MaybeEval(w)),
                    Err(_) => {
                        let prop_name = atom.label.split(':').next().unwrap_or(&atom.label).trim();
                        return Ok(Some((
                            "property evaluation error",
                            format!("temporal property {prop_name}"),
                        )));
                    }
                }
            }
        }
        Ok(None)
    })();
    m.level.set(prev);
    out
}

fn check_step_and_state<'a>(
    m: &Machine<'a>,
    props: &crate::live::ResolvedProps<'a>,
    cur: &[Value],
    next: &[Value],
    cur_level: u64,
    next_level: u64,
) -> Result<Option<(&'static str, String)>, Fault> {
    let prev = m.level.get();
    let out = (|| -> Result<Option<(&'static str, String)>, Fault> {
        m.level.set(next_level);
        for inv in &props.invariants {
            match m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(next))) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => return Ok(Some(("invariant", inv.name.clone()))),
                Ok(_)
                | Err(
                    Fault::Eval(_)
                    | Fault::Sourced(_)
                    | Fault::Undefined(_)
                    | Fault::Module(_)
                    | Fault::Overflow(_)
                    | Fault::Assert(_),
                ) => {
                    return Ok(Some(("invariant evaluation error", inv.name.clone())));
                }
                Err(u) => return Err(u),
            }
        }
        m.level.set(cur_level);
        let cx = Ctx::succ(Some(cur), St::Full(next));
        for prop in &props.action_props {
            match m.eval(prop.expr, &prop.env, &cx) {
                Ok(Value::Bool(true)) => {}
                Ok(Value::Bool(false)) => return Ok(Some(("action property", prop.name.clone()))),
                Ok(_)
                | Err(
                    Fault::Eval(_)
                    | Fault::Sourced(_)
                    | Fault::Undefined(_)
                    | Fault::Module(_)
                    | Fault::Overflow(_)
                    | Fault::Assert(_),
                ) => {
                    return Ok(Some(("property evaluation error", prop.name.clone())));
                }
                Err(u) => return Err(u),
            }
        }
        Ok(None)
    })();
    m.level.set(prev);
    out
}

fn state_vals_json(prog: &Program, state: &[Value]) -> R<Json> {
    let (_, vars, tla) = show_state(prog, state.iter().map(Some))?;
    Ok(json!({ "vars": vars, "tla": tla }))
}

fn build_trace(prog: &Program, nodes: &[Node], end: usize) -> R<Vec<Json>> {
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
            let (_, vars, tla) = show_state(prog, n.state.iter().map(Some))?;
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
    action: String,
    call: Option<String>,
    action_matches: bool,
    steps: Vec<String>,
    from_node: usize,
    from_line: u64,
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
            Ok((dist, idx, diffs, state_vals_json(prog, st)?))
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

fn rank_step_candidates(
    prog: &Program,
    nodes: &[Node],
    cands: Vec<RawCandidate>,
    obs: &Obs,
    limit: usize,
    budget: Budget<'_>,
) -> R<(Vec<Json>, Option<Vec<Json>>)> {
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
    let trace = ranked
        .first()
        .map(|(_, _, _, _, c, _)| build_trace(prog, nodes, c.from_node))
        .transpose()?;
    let out = ranked
        .into_iter()
        .take(limit)
        .map(|(dist, _, _, _, c, diff)| {
            let mut obj = json!({
                "distance": dist,
                "action": c.action,
                "action_matches": c.action_matches,
                "steps": c.steps,
                "state": state_vals_json(prog, &c.state)?,
                "diff": diff,
                "from_line": c.from_line,
            });
            if let Some(call) = c.call {
                obj["call"] = json!(call);
            }
            Ok(obj)
        })
        .collect::<R<Vec<_>>>()?;
    Ok((out, trace))
}

fn compute_diffs(prog: &Program, st: &[Value], obs: &Obs, budget: Budget<'_>) -> R<Vec<Json>> {
    let (_, vars, tla) = show_state(prog, st.iter().map(Some))?;
    let mut diffs = Vec::new();
    for (idx, expected) in &obs.vars {
        if !value_matches_json(&st[*idx], expected, budget) {
            let name = &prog.vars[*idx];
            diffs.push(json!({
                "var": name,
                "expected": expected,
                "actual": vars.get(name).cloned().unwrap_or(Json::Null),
                "actual_tla": tla.get(name).and_then(Json::as_str).unwrap_or(""),
            }));
        }
    }
    Ok(diffs)
}

fn matches_obs(st: &[Value], obs: &Obs, budget: Budget<'_>) -> bool {
    obs.vars
        .iter()
        .all(|(idx, expected)| value_matches_json(&st[*idx], expected, budget))
}

fn action_matches(want: &str, act_name: &str, call: Option<&str>) -> bool {
    let base = act_name.split_once('(').map_or(act_name, |(b, _)| b);
    want == act_name || want == base || call.is_some_and(|c| want == c)
}

/// Matches a `Value` against a JSON observation value (including ITF `#set`, `#tup`, `#map`,
/// `#bigint` forms), following `docs/conform.md`.
fn value_matches_json(val: &Value, expected: &Json, budget: Budget<'_>) -> bool {
    if let Value::LazyFun(id) = val {
        return budget
            .lazy_eval()
            .and_then(|ev| ev.fun_materialize(*id))
            .is_ok_and(|mat| value_matches_json(&mat, expected, budget));
    }
    match expected {
        Json::Bool(b) => matches!(val, Value::Bool(x) if x == b),
        Json::Number(n) => {
            let Some(i) = n.as_i64() else {
                return false;
            };
            matches!(val, Value::Int(x) if *x == i)
        }
        Json::String(s) => match val {
            Value::Str(a) => a.as_str() == s.as_str(),
            Value::Model(a) => a.as_str() == s.as_str(),
            _ => false,
        },
        Json::Array(arr) => match val {
            Value::Seq(xs, _) => {
                xs.len() == arr.len()
                    && xs
                        .iter()
                        .zip(arr)
                        .all(|(v, e)| value_matches_json(v, e, budget))
            }
            Value::Set(xs) => {
                xs.iter()
                    .all(|v| arr.iter().any(|e| value_matches_json(v, e, budget)))
                    && arr
                        .iter()
                        .all(|e| xs.iter().any(|v| value_matches_json(v, e, budget)))
            }
            Value::Fun(kv, _) => {
                // Either a function on 1..n matching arr in order, or an array of [k, v] pairs.
                let as_seq = kv.len() == arr.len()
                    && kv.iter().enumerate().all(|(i, (k, v))| {
                        matches!(k, Value::Int(n) if *n == (i as i64 + 1))
                            && value_matches_json(v, &arr[i], budget)
                    });
                if as_seq {
                    return true;
                }
                let pairs: Option<Vec<(&Json, &Json)>> = arr
                    .iter()
                    .map(|e| match e {
                        Json::Array(p) if p.len() == 2 => Some((&p[0], &p[1])),
                        _ => None,
                    })
                    .collect();
                if let Some(pairs) = pairs
                    && pairs.len() == kv.len()
                {
                    return pairs_match_bijective(kv, &pairs, budget);
                }
                false
            }
            Value::Lazy(_) if val.is_set() => {
                let Ok(xs) = val.members(budget) else {
                    return false;
                };
                xs.iter()
                    .all(|v| arr.iter().any(|e| value_matches_json(v, e, budget)))
                    && arr
                        .iter()
                        .all(|e| xs.iter().any(|v| value_matches_json(v, e, budget)))
            }
            _ => false,
        },
        Json::Object(obj) => {
            if obj.len() == 1 {
                if let Some(Json::Array(arr)) = obj.get("#set") {
                    let Ok(xs) = val.members(budget) else {
                        return false;
                    };
                    return xs
                        .iter()
                        .all(|v| arr.iter().any(|e| value_matches_json(v, e, budget)))
                        && arr
                            .iter()
                            .all(|e| xs.iter().any(|v| value_matches_json(v, e, budget)));
                }
                if let Some(Json::Array(arr)) = obj.get("#tup") {
                    return match val {
                        Value::Seq(xs, _) => {
                            xs.len() == arr.len()
                                && xs
                                    .iter()
                                    .zip(arr)
                                    .all(|(v, e)| value_matches_json(v, e, budget))
                        }
                        Value::Fun(kv, _) => {
                            kv.len() == arr.len()
                                && kv.iter().enumerate().all(|(i, (k, v))| {
                                    matches!(k, Value::Int(n) if *n == (i as i64 + 1))
                                        && value_matches_json(v, &arr[i], budget)
                                })
                        }
                        _ => false,
                    };
                }
                if let Some(Json::Array(arr)) = obj.get("#map") {
                    let Ok(Some(graph)) = val.graph(budget) else {
                        return false;
                    };
                    let pairs: Option<Vec<(&Json, &Json)>> = arr
                        .iter()
                        .map(|e| match e {
                            Json::Array(p) if p.len() == 2 => Some((&p[0], &p[1])),
                            _ => None,
                        })
                        .collect();
                    let Some(pairs) = pairs else {
                        return false;
                    };
                    return pairs_match_bijective(&graph, &pairs, budget);
                }
                if let Some(Json::String(s)) = obj.get("#bigint") {
                    let Ok(i) = s.trim().parse::<i64>() else {
                        return false;
                    };
                    return matches!(val, Value::Int(x) if *x == i);
                }
            }
            match val {
                Value::Rec(fs) => {
                    fs.len() == obj.len()
                        && fs.iter().all(|(k, v)| {
                            obj.get(k.as_str())
                                .is_some_and(|e| value_matches_json(v, e, budget))
                        })
                }
                Value::Fun(kv, _) => {
                    if kv.len() != obj.len() {
                        return false;
                    }
                    // Require a strict bijection between function keys and JSON object keys so
                    // distinct keys with identical string forms (e.g. `1` and `"1"`) cannot both
                    // match the same JSON field and leave another observed field unchecked.
                    let mut used = HashSet::with_capacity(obj.len());
                    kv.iter().all(|(k, v)| {
                        key_string(k).is_some_and(|s| {
                            obj.get(&s)
                                .is_some_and(|e| used.insert(s) && value_matches_json(v, e, budget))
                        })
                    }) && used.len() == obj.len()
                }
                Value::Seq(xs, _) => {
                    xs.len() == obj.len()
                        && xs.iter().enumerate().all(|(i, v)| {
                            obj.get(&(i + 1).to_string())
                                .is_some_and(|e| value_matches_json(v, e, budget))
                        })
                }
                _ => false,
            }
        }
        Json::Null => false,
    }
}

fn key_string(k: &Value) -> Option<String> {
    match k {
        Value::Int(i) => Some(i.to_string()),
        Value::Bool(b) => Some(if *b { "TRUE" } else { "FALSE" }.to_string()),
        Value::Str(a) | Value::Model(a) => Some(a.as_str().to_string()),
        _ => None,
    }
}

/// Checks whether `entries` and observed `[key, val]` `pairs` admit a one-to-one bijection
/// where each `(k, v)` matches its paired `(ek, ev)`, preventing two distinct TLA+ keys with
/// colliding JSON representations (e.g. model value `m` and string `"m"`) from both matching
/// one observed pair and leaving another observed pair unchecked.
fn pairs_match_bijective(
    entries: &[(Value, Value)],
    pairs: &[(&Json, &Json)],
    budget: Budget<'_>,
) -> bool {
    let n = entries.len();
    if n != pairs.len() {
        return false;
    }
    let adj: Vec<Vec<usize>> = entries
        .iter()
        .map(|(k, v)| {
            pairs
                .iter()
                .enumerate()
                .filter_map(|(j, (ek, ev))| {
                    (value_matches_json(k, ek, budget) && value_matches_json(v, ev, budget))
                        .then_some(j)
                })
                .collect()
        })
        .collect();
    if adj.iter().any(Vec::is_empty) {
        return false;
    }
    fn augment(
        u: usize,
        adj: &[Vec<usize>],
        seen: &mut [bool],
        matched: &mut [Option<usize>],
    ) -> bool {
        for &v in &adj[u] {
            if seen[v] {
                continue;
            }
            seen[v] = true;
            if matched[v].is_none_or(|prev| augment(prev, adj, seen, matched)) {
                matched[v] = Some(u);
                return true;
            }
        }
        false
    }
    let mut matched: Vec<Option<usize>> = vec![None; n];
    for u in 0..n {
        let mut seen = vec![false; n];
        if !augment(u, &adj, &mut seen, &mut matched) {
            return false;
        }
    }
    true
}

/// Parses JSONL or JSON array log text and resolves variables and actions against `vars` / `actions`.
fn parse_and_resolve(
    text: &str,
    vars: &[String],
    known_actions: &[String],
) -> Result<Vec<Obs>, ConformStop> {
    let trimmed = text.trim();
    if trimmed.is_empty() {
        return Err(ConformStop::Log {
            line: None,
            message: "the log holds no observations".to_string(),
        });
    }
    let raw_lines: Vec<(u64, Map<String, Json>)> = if trimmed.starts_with('[') {
        let items = match serde_json::from_str::<Json>(text) {
            Ok(Json::Array(items)) => items,
            Ok(_) => {
                return Err(ConformStop::Log {
                    line: Some(1),
                    message: "expected a JSON array".to_string(),
                });
            }
            Err(e) => {
                return Err(ConformStop::Log {
                    line: Some(e.line().max(1) as u64),
                    message: format!("malformed JSON: {e}"),
                });
            }
        };
        if items.is_empty() {
            return Err(ConformStop::Log {
                line: None,
                message: "the log holds no observations".to_string(),
            });
        }
        let mut out = Vec::with_capacity(items.len());
        for (i, item) in items.into_iter().enumerate() {
            match item {
                Json::Object(fields) => out.push(((i + 1) as u64, fields)),
                _ => {
                    return Err(ConformStop::Log {
                        line: Some((i + 1) as u64),
                        message: "expected a JSON object".to_string(),
                    });
                }
            }
        }
        out
    } else {
        let mut out = Vec::new();
        for (i, l) in text.lines().enumerate() {
            if l.trim().is_empty() {
                continue;
            }
            let line = (i + 1) as u64;
            match serde_json::from_str::<Json>(l) {
                Ok(Json::Object(fields)) => out.push((line, fields)),
                Ok(_) => {
                    return Err(ConformStop::Log {
                        line: Some(line),
                        message: "expected a JSON object".to_string(),
                    });
                }
                Err(e) => {
                    return Err(ConformStop::Log {
                        line: Some(line),
                        message: format!("malformed JSON: {e}"),
                    });
                }
            }
        }
        if out.is_empty() {
            return Err(ConformStop::Log {
                line: None,
                message: "the log holds no observations".to_string(),
            });
        }
        out
    };

    let has_state_var = vars.iter().any(|v| v == "state");
    let has_action_var = vars.iter().any(|v| v == "action");
    let mut out = Vec::with_capacity(raw_lines.len());

    for (line, mut fields) in raw_lines {
        let is_envelope = !has_state_var && matches!(fields.get("state"), Some(Json::Object(_)));
        let (action, var_map) = if is_envelope {
            for k in fields.keys() {
                if k == "state" || k == "action" {
                    continue;
                }
                if vars.iter().any(|v| v == k) {
                    return Err(ConformStop::Log {
                        line: Some(line),
                        message: format!("spec variable {k} appears outside \"state\" in envelope"),
                    });
                }
                if k.eq_ignore_ascii_case("action") {
                    return Err(ConformStop::Log {
                        line: Some(line),
                        message: format!("unrecognized key {k:?}; use \"action\""),
                    });
                }
            }
            let action = parse_action(line, fields.remove("action"))?;
            let Some(Json::Object(vm)) = fields.remove("state") else {
                unreachable!()
            };
            (action, vm)
        } else {
            let action = if !has_action_var {
                parse_action(line, fields.remove("action"))?
            } else {
                None
            };
            (action, fields)
        };

        if let Some(a) = &action
            && !known_actions.is_empty()
            && !known_actions.iter().any(|k| {
                let base = a.split_once('(').map_or(a.as_str(), |(b, _)| b);
                k == a || k == base
            })
        {
            return Err(ConformStop::Log {
                line: Some(line),
                message: format!(
                    "unknown action {a}; the spec has: {}",
                    known_actions.join(", ")
                ),
            });
        }

        let mut resolved_vars = Vec::with_capacity(var_map.len());
        for (k, v) in &var_map {
            validate_json_value(line, v)?;
            let Some(idx) = vars.iter().position(|name| name == k) else {
                return Err(ConformStop::Log {
                    line: Some(line),
                    message: format!("unknown variable {k}; the spec has: {}", vars.join(", ")),
                });
            };
            resolved_vars.push((idx, v.clone()));
        }
        out.push(Obs {
            line,
            vars: resolved_vars,
            raw_vars: var_map,
            action,
        });
    }
    Ok(out)
}

fn parse_action(line: u64, v: Option<Json>) -> Result<Option<String>, ConformStop> {
    match v {
        None | Some(Json::Null) => Ok(None),
        Some(Json::String(s)) => Ok(Some(s)),
        Some(_) => Err(ConformStop::Log {
            line: Some(line),
            message: "\"action\" must be a string or null".to_string(),
        }),
    }
}

fn validate_json_value(line: u64, v: &Json) -> Result<(), ConformStop> {
    match v {
        Json::Null => Err(ConformStop::Log {
            line: Some(line),
            message: "null is not a TLA+ value".to_string(),
        }),
        Json::Number(n) if n.as_i64().is_none() => Err(ConformStop::Log {
            line: Some(line),
            message: format!("number {n} is not a 64-bit integer"),
        }),
        Json::Array(xs) => {
            for x in xs {
                validate_json_value(line, x)?;
            }
            Ok(())
        }
        Json::Object(map) => {
            for x in map.values() {
                validate_json_value(line, x)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}
