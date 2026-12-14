//! The cfg's `POSTCONDITION`s, evaluated once the check ends, as TLC evaluates them after
//! its search or simulation (`Tool.checkPostCondition`)
//!
//! A POSTCONDITION changes no generated code, so every backend's run is followed by the same
//! hook: the check hands the generator (`tla-gpu-gen --eval-postcondition`, see
//! gen/src/postcond.rs) what `TLCGet` reads after the run and the counterexample
//! `TLCExt!CounterExample` reads, built from the trace in the report, and the generator folds
//! each POSTCONDITION in order. As in TLC, the first that is FALSE or fails to evaluate stops
//! the rest, and turns a run that found no error into exit 10 (TLC's
//! `TLC_POSTCONDITION_FALSE` and `TLC_POSTCONDITION_EVALUATION_ERROR` map to
//! `VIOLATION_ASSUMPTION`); after a violation it is reported, and the violation's exit code
//! stands. One warpspec cannot evaluate, which TLC would, stops a run that found no
//! error without a verdict (exit 1), as its exit code hangs on that value

use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use crate::cache::Cache;
use crate::generator::{self, GenFlags};
use crate::outcome::{PostFailure, PostViolation, Stats, Stop, StopKind, Verdict};
use crate::report::{Draft, Mode};

/// How TLC words an error its Java `TLCGet` raised
const TLCGET_FAILED: &str = "Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value tlc2.module.TLCGetSet.TLCGetEval(tlc2.tool.impl.Tool,tla2sany.semantic.ExprOrOpArgNode[],tlc2.util.Context,tlc2.tool.TLCState,tlc2.tool.TLCState,int,tlc2.tool.coverage.CostModel),\nbut it produced the following error:\n";

/// What the report says about the POSTCONDITIONs
#[derive(Clone, Debug, Default, PartialEq)]
pub struct PostReport {
    /// Each POSTCONDITION evaluated, in order, up to the first that failed
    pub results: Vec<PostResult>,
    /// What they printed through Print and PrintT, as TLC prints it after the run
    pub printed: Vec<String>,
    /// Why they could not be evaluated at all
    pub error: Option<String>,
}

/// How one POSTCONDITION came out
#[derive(Clone, Debug, PartialEq)]
pub struct PostResult {
    pub name: String,
    /// TLC's location of its definition's right-hand side
    pub location: Option<String>,
    pub outcome: PostOutcome,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PostOutcome {
    True,
    False,
    /// Evaluating it failed as TLC's evaluation fails, with TLC's message
    Error(String),
    /// The generator cannot fold it, though TLC evaluates it, for this reason
    Unchecked(String),
}

impl PostReport {
    pub fn to_json(&self) -> Value {
        let results: Vec<Value> = self
            .results
            .iter()
            .map(|r| {
                let (result, message) = match &r.outcome {
                    PostOutcome::True => ("true", None),
                    PostOutcome::False => ("false", None),
                    PostOutcome::Error(m) => ("error", Some(m)),
                    PostOutcome::Unchecked(m) => ("unchecked", Some(m)),
                };
                json!({"name": r.name, "location": r.location, "result": result, "message": message})
            })
            .collect();
        json!({"results": results, "printed": self.printed, "error": self.error})
    }

    /// The lines TLC prints for the POSTCONDITION that stopped the rest, and warnings for
    /// those warpspec could not evaluate
    pub fn lines(&self) -> Vec<String> {
        let mut out = Vec::new();
        for r in &self.results {
            let fail = |f| failure_line(&r.name, r.location.as_deref(), &f);
            match &r.outcome {
                PostOutcome::True => {}
                PostOutcome::False => out.push(fail(PostFailure::False)),
                PostOutcome::Error(m) => out.push(fail(PostFailure::Error(m.clone()))),
                PostOutcome::Unchecked(m) => out.push(format!(
                    "Warning: POSTCONDITION {} not checked: {m}; TLC evaluates it after the run, though the violation above decides the exit code",
                    r.name
                )),
            }
        }
        if let Some(e) = &self.error {
            out.push(format!(
                "Warning: the POSTCONDITIONs were not checked: {e}; TLC evaluates them after the run, though the violation above decides the exit code"
            ));
        }
        out
    }
}

/// TLC's line for a POSTCONDITION that failed
pub fn failure_line(name: &str, location: Option<&str>, failure: &PostFailure) -> String {
    let at = location.map(|l| format!(" at {l}")).unwrap_or_default();
    match failure {
        PostFailure::False => format!("Error: Postcondition {name}{at} is false."),
        PostFailure::Error(m) => format!("Error: Evaluating postcondition {name}{at} failed.\n{m}"),
    }
}

/// Everything evaluating the POSTCONDITIONs needs, from the check
pub struct PostRun {
    pub gen_bin: PathBuf,
    pub spec: PathBuf,
    pub cfg: PathBuf,
    pub flags: GenFlags,
    pub bundled: PathBuf,
    pub cache: Cache,
    pub no_deadlock: bool,
}

/// Whether the cfg at `path` names a POSTCONDITION; a cfg that does not parse names none
/// here, and the generator reports why
pub fn configured(path: &Path) -> bool {
    warpspec_syntax::cfg::parse_file(path).is_ok_and(|c| !c.postconditions.is_empty())
}

/// Whether TLC reaches its POSTCONDITIONs after a run that ended with `verdict`, and whether
/// one that fails then decides the exit code: after a run with no error, or after a
/// violation it reports, not after an error that stops TLC first
fn reached(verdict: &Verdict) -> Option<bool> {
    match verdict {
        Verdict::Passed(_) | Verdict::Simulated => Some(true),
        Verdict::Violated { .. }
        | Verdict::PropertyViolated { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::Deadlock
        | Verdict::Violations { .. } => Some(false),
        _ => None,
    }
}

/// Evaluates the POSTCONDITIONs after the check `draft` and `verdict` describe, putting
/// what they gave in the draft and, after a run with no error, a failure in the verdict
pub fn apply(run: &PostRun, draft: &mut Draft, verdict: &mut Verdict) {
    let Some(decides) = reached(verdict) else {
        return;
    };
    let req = request(run, draft, verdict);
    let report = match evaluate(run, &req) {
        Ok(r) => r,
        Err(e) => PostReport {
            error: Some(e),
            ..PostReport::default()
        },
    };
    let failed = report.results.iter().find_map(|r| match &r.outcome {
        PostOutcome::False => Some((r.name.clone(), PostFailure::False)),
        PostOutcome::Error(m) => Some((r.name.clone(), PostFailure::Error(m.clone()))),
        _ => None,
    });
    if decides {
        if let Some((name, failure)) = failed {
            let location = report
                .results
                .iter()
                .find(|r| r.name == name)
                .and_then(|r| r.location.clone());
            *verdict = Verdict::Postcondition(Box::new(PostViolation {
                name,
                location,
                failure,
                stats: verdict.stats().cloned(),
            }));
        } else if let Some(why) = unchecked(&report) {
            // TLC's exit code then hangs on a value warpspec does not have, so the run
            // reaches no verdict rather than claiming TLC's pass
            *verdict = Verdict::Stopped(Stop::new(StopKind::Generation, why).with_hint(
                "TLC evaluates every POSTCONDITION after the run; drop it from the cfg to check the rest",
            ));
        }
    }
    draft.postcondition = Some(report);
}

/// Why the first POSTCONDITION warpspec could not evaluate was not, or why none was
fn unchecked(report: &PostReport) -> Option<String> {
    let first = report.results.iter().find_map(|r| match &r.outcome {
        PostOutcome::Unchecked(m) => Some(format!("POSTCONDITION {} not checked: {m}", r.name)),
        _ => None,
    });
    first.or_else(|| {
        report
            .error
            .as_ref()
            .map(|e| format!("the POSTCONDITIONs were not checked: {e}"))
    })
}

/// The run as the generator reads it: the counts `TLCGet` gives after it, and the
/// counterexample
fn request(run: &PostRun, draft: &Draft, verdict: &Verdict) -> Value {
    let secs = draft.timings.run_s.max(0.0) as u64;
    let num = |n: u64| json!({"tla": n.to_string()});
    let mut counts = serde_json::Map::new();
    let mut simulate = Value::Null;
    match (&draft.mode, &draft.simulation) {
        (Mode::Simulate, Some(sim)) => {
            // TLC's simulator keeps these for its search only, so reading them fails
            for k in ["distinct", "generated", "queue"] {
                counts.insert(
                    k.into(),
                    json!({"error": format!("{TLCGET_FAILED}TLCGet({k}) was undefined.")}),
                );
            }
            counts.insert("diameter".into(), num(0));
            counts.insert("duration".into(), num(secs));
            counts.insert(
                "stats".into(),
                json!({"unavailable": "warpspec does not keep the simulator's statistics, whose level mean and variance TLC updates as its workers race"}),
            );
            simulate = json!({
                "depth": sim.plan.depth,
                "traces": sim.plan.traces,
                "seed": sim.plan.seed,
                "no_deadlock": run.no_deadlock,
            });
        }
        _ => match verdict.stats() {
            Some(s) => search_counts(&mut counts, s, secs),
            None => {
                let why = json!({"unavailable": "warpspec reports no counts for a search a violation stopped"});
                for k in ["distinct", "generated", "diameter", "queue", "stats"] {
                    counts.insert(k.into(), why.clone());
                }
                counts.insert("duration".into(), num(secs));
            }
        },
    }
    json!({
        "counts": counts,
        "simulate": simulate,
        "counterexample": counterexample(draft, verdict),
    })
}

/// `TLCGet`'s counts after a search that ran to its end (`AbstractChecker.getStatistics`)
fn search_counts(counts: &mut serde_json::Map<String, Value>, s: &Stats, secs: u64) {
    let num = |n: u64| json!({"tla": n.to_string()});
    counts.insert("distinct".into(), num(s.distinct));
    counts.insert("generated".into(), num(s.generated));
    counts.insert("diameter".into(), num(s.depth));
    counts.insert("queue".into(), num(0));
    counts.insert("duration".into(), num(secs));
    counts.insert(
        "stats".into(),
        json!({"tla": format!(
            "[queue |-> 0, distinct |-> {}, initial |-> {}, generated |-> {}, diameter |-> {}, duration |-> {secs}, worker |-> 0]",
            s.distinct, s.search.init, s.generated, s.depth
        )}),
    );
}

/// The counterexample the run printed, as states and steps by index: null when it found no
/// violation, so `CounterExample` is TLC's empty one
fn counterexample(draft: &Draft, verdict: &Verdict) -> Value {
    if matches!(verdict, Verdict::Passed(_) | Verdict::Simulated) {
        return Value::Null;
    }
    let tla = |s: &Value| s.get("tla").cloned().unwrap_or(Value::Null);
    let action = |s: &Value| s.get("action").cloned().unwrap_or(Value::Null);
    if let Some(steps) = draft.trace.as_ref().and_then(Value::as_array) {
        let states: Vec<Value> = steps.iter().map(tla).collect();
        let edges: Vec<Value> = (1..steps.len())
            .map(|i| json!([i - 1, action(&steps[i]), i]))
            .collect();
        return json!({"states": states, "steps": edges});
    }
    if let Some(l) = &draft.lasso_trace {
        let part = |k: &str| {
            l.get(k)
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default()
        };
        let all: Vec<Value> = part("stem").into_iter().chain(part("cycle")).collect();
        if all.is_empty() {
            return json!({"unavailable": "the lasso has no states"});
        }
        let states: Vec<Value> = all.iter().map(tla).collect();
        let mut edges: Vec<Value> = (1..all.len())
            .map(|i| json!([i - 1, action(&all[i]), i]))
            .collect();
        // the step that closes the cycle: back to a state, or the last state stuttering
        // forever, which TLC labels with the action that reached it (none for an initial one)
        let last = all.len() - 1;
        let back = &l["back_to"];
        match (back["action"].as_str(), back["state"].as_u64()) {
            (Some(a), Some(k)) if a != "Stuttering" => {
                edges.push(json!([last, a, k.saturating_sub(1)]));
            }
            _ if last == 0 => edges.push(json!([0, null, 0])),
            _ => edges.push(json!([last, action(&all[last]), last])),
        }
        return json!({"states": states, "steps": edges});
    }
    json!({"unavailable": "the run printed no counterexample (--no-trace, or its trace could not be decoded)"})
}

/// The generator's results for `req`
fn evaluate(run: &PostRun, req: &Value) -> Result<PostReport, String> {
    let scratch = run
        .cache
        .scratch("postcondition")
        .map_err(|e| format!("{e:#}"))?;
    let input = scratch.path().join("run.json");
    let out = scratch.path().join("postconditions.json");
    std::fs::write(&input, req.to_string())
        .map_err(|e| format!("write {}: {e}", input.display()))?;
    generator::eval_postcondition(
        &run.gen_bin,
        &run.spec,
        &run.cfg,
        &run.flags,
        &run.bundled,
        &input,
        &out,
    )?;
    let text = std::fs::read_to_string(&out).map_err(|e| format!("read {}: {e}", out.display()))?;
    let v: Value =
        serde_json::from_str(&text).map_err(|e| format!("the generator's output: {e}"))?;
    let str_of = |v: &Value, k: &str| v.get(k).and_then(Value::as_str).map(str::to_string);
    let mut results = Vec::new();
    for r in v["postconditions"].as_array().into_iter().flatten() {
        let message = str_of(r, "message").unwrap_or_default();
        let outcome = match r["result"].as_str() {
            Some("true") => PostOutcome::True,
            Some("false") => PostOutcome::False,
            Some("error") => PostOutcome::Error(message),
            Some("unchecked") => PostOutcome::Unchecked(message),
            other => return Err(format!("the generator's postcondition result {other:?}")),
        };
        results.push(PostResult {
            name: str_of(r, "name").unwrap_or_default(),
            location: str_of(r, "location"),
            outcome,
        });
    }
    let printed = v["printed"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|l| l.as_str().map(str::to_string))
        .collect();
    Ok(PostReport {
        results,
        printed,
        error: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn step(x: u64, action: &str) -> Value {
        json!({"state": 0, "action": action, "vars": {"x": x}, "tla": {"x": x.to_string()}})
    }

    #[test]
    fn counterexamples_index_states_and_close_lassos() {
        let mut draft = Draft::new(None);
        let violated = Verdict::Violated {
            property: "Inv".into(),
        };
        draft.trace = Some(json!([step(0, "Initial predicate"), step(1, "Inc")]));
        assert_eq!(
            counterexample(&draft, &violated),
            json!({"states": [{"x": "0"}, {"x": "1"}], "steps": [[0, "Inc", 1]]})
        );

        draft.trace = None;
        draft.lasso_trace = Some(json!({
            "stem": [step(0, "Initial predicate")],
            "cycle": [step(1, "Inc"), step(2, "Inc")],
            "back_to": {"state": 2, "action": "Dec"},
        }));
        let live = Verdict::LivenessViolated {
            property: "P".into(),
            lasso: None,
            stats: None,
        };
        assert_eq!(
            counterexample(&draft, &live)["steps"],
            json!([[0, "Inc", 1], [1, "Inc", 2], [2, "Dec", 1]])
        );
        // a stuttering lasso's last state steps to itself by the action that reached it
        draft.lasso_trace = Some(json!({
            "stem": [step(0, "Initial predicate")],
            "cycle": [step(1, "Inc")],
            "back_to": {"state": 2, "action": "Stuttering"},
        }));
        assert_eq!(
            counterexample(&draft, &live)["steps"],
            json!([[0, "Inc", 1], [1, "Inc", 1]])
        );
        draft.lasso_trace = Some(json!({
            "stem": [],
            "cycle": [step(0, "Initial predicate")],
            "back_to": {"state": 1, "action": "Stuttering"},
        }));
        assert_eq!(
            counterexample(&draft, &live)["steps"],
            json!([[0, null, 0]])
        );

        // a passing run has TLC's empty CounterExample, a violation with no trace none
        assert_eq!(counterexample(&draft, &Verdict::Simulated), Value::Null);
        draft.lasso_trace = None;
        assert!(counterexample(&draft, &violated)["unavailable"].is_string());
    }
}
