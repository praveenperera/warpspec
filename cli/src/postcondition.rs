//! The cfg's `POSTCONDITION`s: constant operators TLC evaluates once the check is done
//!
//! TLC evaluates them after a search or simulation that found nothing, and after the
//! counterexample of a violation it printed, but not after a liveness violation its
//! breadth-first search found (`ModelChecker.doPeriodicWork`, `liveCheck.finalCheck`). The
//! generator evaluates them (`tla-gpu-gen --eval-postcondition`, see
//! gen/src/postcondition.rs) over what the run counted and the counterexample it printed, so
//! `TLCGet("distinct")`, `TLCGet("stats")` and TLCExt's `CounterExample` read what TLC's
//! would. The first one that is FALSE or fails to evaluate is TLC's error, which exits 10 when
//! the check found nothing else; after a violation, the violation's exit code stands, as in
//! TLC
//!
//! What warpspec cannot count as TLC does, it leaves unknown, and a POSTCONDITION reading it
//! is refused rather than given a different number: the counts of a breadth-first search
//! stopped by a violation (TLC's depend on its workers' timing), and the `behavior` and
//! `actions` records of a simulation's `TLCGet("stats")`

use serde_json::{Value, json};

use crate::generator::{After, AfterCheck, EvalFailure};
use crate::outcome::{Stats, Stop, StopKind, Verdict};
use crate::report::{Draft, Mode};

/// What the report says about the POSTCONDITIONs
#[derive(Clone, Debug, Default, PartialEq)]
pub struct PostconditionReport {
    /// Each one evaluated, in cfg order, up to the first that does not hold
    pub checked: Vec<Checked>,
    /// What they printed, one line each
    pub printed: Vec<String>,
    /// Why they could not be evaluated, when they could not
    pub error: Option<String>,
}

/// One POSTCONDITION and what it came to
#[derive(Clone, Debug, PartialEq)]
pub struct Checked {
    pub name: String,
    /// Where its definition's right-hand side is, as TLC names it:
    /// `line a, col b to line c, col d of module M`
    pub location: String,
    pub holds: Holds,
}

/// What one POSTCONDITION came to
#[derive(Clone, Debug, PartialEq)]
pub enum Holds {
    True,
    False,
    /// TLC's evaluation fails too, with this message
    Failed(String),
    /// The generator cannot evaluate it, for this reason, where TLC would
    Refused(String),
}

impl Checked {
    /// TLC's error for a POSTCONDITION that does not hold (`EC.TLC_POSTCONDITION_FALSE` and
    /// `EC.TLC_POSTCONDITION_EVALUATION_ERROR`), without its `Error: `
    pub fn tlc_error(&self) -> Option<String> {
        let (name, at) = (&self.name, &self.location);
        match &self.holds {
            Holds::True | Holds::Refused(_) => None,
            Holds::False => Some(format!("Postcondition {name} at {at} is false.")),
            Holds::Failed(m) => Some(format!(
                "Evaluating postcondition {name} at {at} failed.\n{m}"
            )),
        }
    }
}

impl PostconditionReport {
    /// The POSTCONDITION that does not hold, if one does not
    pub fn failed(&self) -> Option<&Checked> {
        self.checked
            .iter()
            .find(|c| matches!(c.holds, Holds::False | Holds::Failed(_)))
    }

    /// Why the POSTCONDITIONs could not all be evaluated, when they could not
    pub fn refusal(&self) -> Option<String> {
        self.error.clone().or_else(|| {
            self.checked.iter().find_map(|c| match &c.holds {
                Holds::Refused(m) => Some(format!("POSTCONDITION {}: {m}", c.name)),
                _ => None,
            })
        })
    }

    /// The lines it adds to the output, after what the check printed: what the
    /// POSTCONDITIONs printed, then the error of one that does not hold or could not be
    /// evaluated
    pub fn lines(&self) -> Vec<String> {
        let mut out = self.printed.clone();
        if let Some(e) = self.failed().and_then(Checked::tlc_error) {
            out.push(format!("Error: {e}"));
        } else if let Some(r) = self.refusal() {
            out.push(format!("Error: {r}."));
        }
        out
    }

    pub fn to_json(&self) -> Value {
        let checked: Vec<Value> = self
            .checked
            .iter()
            .map(|c| {
                let (outcome, message) = match &c.holds {
                    Holds::True => ("true", None),
                    Holds::False => ("false", None),
                    Holds::Failed(m) => ("failed", Some(m)),
                    Holds::Refused(m) => ("refused", Some(m)),
                };
                json!({ "name": c.name, "location": c.location, "outcome": outcome, "message": message })
            })
            .collect();
        json!({ "checked": checked, "printed": self.printed, "error": self.error })
    }
}

/// What `TLCGet("config")` says of the run, beside its mode and, for a simulation, its plan
pub struct RunSettings {
    /// The workers the check ran on, TLC's `-workers`
    pub workers: usize,
    /// Whether it checked deadlock: the cfg's CHECK_DEADLOCK, unless `--no-deadlock`
    pub deadlock: bool,
}

/// The POSTCONDITIONs the cfg at `path` names, in order; a cfg that does not parse names
/// none here, and the generator reports why
pub fn configured(path: &std::path::Path) -> Vec<String> {
    warpspec_syntax::cfg::parse_file(path)
        .map(|c| {
            c.postconditions
                .iter()
                .map(|n| n.as_str().to_string())
                .collect()
        })
        .unwrap_or_default()
}

/// Evaluates the POSTCONDITIONs over the finished check, when TLC would, putting what they
/// came to into `draft` and, when the check found nothing else, `verdict`; stops when the
/// check's generator can no longer evaluate them
pub fn apply(
    check: &AfterCheck,
    run: &RunSettings,
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<(), Stop> {
    let simulate = draft.mode == Mode::Simulate;
    let evaluated = match &*verdict {
        Verdict::Passed(_)
        | Verdict::Simulated
        | Verdict::Violated { .. }
        | Verdict::PropertyViolated { .. }
        | Verdict::Deadlock
        | Verdict::Violations { .. } => true,
        // the simulator checks them after each behavior's liveness; the breadth-first
        // search returns before it
        Verdict::LivenessViolated { .. } => simulate,
        // the search did not finish, or TLC stopped before evaluating them
        Verdict::Error(_)
        | Verdict::Stopped(_)
        | Verdict::Built
        | Verdict::Paused { .. }
        | Verdict::PostconditionFailed { .. } => false,
    };
    if !evaluated {
        return Ok(());
    }
    let report = match evaluate(check, &request(run, draft, verdict)) {
        Ok(r) => r,
        Err(EvalFailure::Generator(stop)) => return Err(stop),
        Err(EvalFailure::Failed(e)) => PostconditionReport {
            error: Some(e),
            ..PostconditionReport::default()
        },
    };
    let finished_clean = matches!(verdict, Verdict::Passed(_) | Verdict::Simulated);
    if finished_clean {
        if let Some(c) = report.failed() {
            *verdict = Verdict::PostconditionFailed {
                postcondition: c.name.clone(),
                message: c.tlc_error().unwrap_or_default(),
                stats: verdict.stats().cloned().map(Box::new),
            };
        } else if let Some(r) = report.refusal() {
            *verdict = Verdict::Stopped(Stop::new(StopKind::Generation, r).with_hint(
                "the search itself found no error; remove the POSTCONDITION from the cfg to check the model without it",
            ));
        }
    }
    draft.postcondition = Some(report);
    Ok(())
}

/// What the generator reads: `{"mode", "config", "counters", "stats", "missing",
/// "counterexample"}`
fn request(run: &RunSettings, draft: &Draft, verdict: &Verdict) -> Value {
    let (mode, counters, stats, missing) = match (draft.mode, verdict) {
        (Mode::Simulate, _) => match draft.simulation.as_ref().and_then(|s| s.run.as_ref()) {
            Some(r) => {
                let duration = r.seconds as i64;
                let traces = r.traces_completed + u64::from(r.failing_trace.is_some());
                (
                    "simulate",
                    // TLC's simulator counts no distinct states and keeps no queue
                    json!({ "diameter": 0, "duration": duration }),
                    json!({
                        "traces": traces,
                        "duration": duration,
                        "generated": r.states_generated,
                        "worker": 0,
                        "distinct": -1,
                        "distinctvalues": -1,
                        "retries": -1,
                        "levelmean": (r.mean_depth + 1.0).round() as i64,
                    }),
                    None,
                )
            }
            None => (
                "simulate",
                json!({}),
                Value::Null,
                Some("the simulation reported no counts"),
            ),
        },
        // a --continue search runs to its end, so its counts are TLC's too
        (_, Verdict::Passed(s) | Verdict::Violations { stats: s, .. }) => {
            let (counters, stats) = bfs_counts(s);
            ("bfs", counters, stats, None)
        }
        _ => (
            "bfs",
            json!({}),
            Value::Null,
            Some(
                "warpspec does not count the states a search explored before a violation stopped it as TLC does",
            ),
        ),
    };
    let mut config = json!({
        "worker": run.workers,
        "deadlock": run.deadlock,
    });
    if let Some(sim) = &draft.simulation {
        let p = &sim.plan;
        config["seed"] = p.seed.to_string().into();
        config["traces"] = p.traces.into();
        config["depth"] = p.depth.into();
        config["aril"] = "0".into();
        config["sched"] = "random".into();
    }
    json!({
        "mode": mode,
        "config": config,
        "counters": counters,
        "stats": stats,
        "missing": missing,
        "counterexample": counter_example(draft, verdict),
    })
}

/// `TLCGet`'s counters and `TLCGet("stats")` for a search that ran to the end
fn bfs_counts(s: &Stats) -> (Value, Value) {
    let duration = s.search.seconds as i64;
    (
        json!({
            "distinct": s.distinct,
            "generated": s.generated,
            "diameter": s.depth,
            "queue": 0,
            "duration": duration,
        }),
        json!({
            "distinct": s.distinct,
            "generated": s.generated,
            "diameter": s.depth,
            "queue": 0,
            "duration": duration,
            "initial": s.search.init.distinct,
            "worker": 0,
        }),
    )
}

/// The counterexample the check printed as `{"states": [{var: TLA+ text}], "actions":
/// [{"from", "to", "name"}]}`, or null for none. TLC builds the breadth-first search's from
/// the trace as printed, through the ALIAS, and the simulator's from the states
fn counter_example(draft: &Draft, verdict: &Verdict) -> Value {
    // a --continue search evaluates them once at the end, with none
    if matches!(
        verdict,
        Verdict::Passed(_) | Verdict::Simulated | Verdict::Violations { .. }
    ) {
        return Value::Null;
    }
    let steps: Vec<&Value> = match (&draft.trace, &draft.lasso_trace) {
        (Some(t), _) => t.as_array().map(|a| a.iter().collect()).unwrap_or_default(),
        (None, Some(l)) => ["stem", "cycle"]
            .iter()
            .flat_map(|k| l.get(*k).and_then(Value::as_array).into_iter().flatten())
            .collect(),
        (None, None) => return Value::Null,
    };
    let simulate = draft.mode == Mode::Simulate;
    let states: Vec<Value> = steps
        .iter()
        .map(|s| match s.get("unaliased").filter(|_| simulate) {
            Some(u) => u["tla"].clone(),
            None => s["tla"].clone(),
        })
        .collect();
    let mut actions: Vec<Value> = steps
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, s)| json!({ "from": i, "to": i + 1, "name": s["action"] }))
        .collect();
    // TLC counts the step closing a lasso's cycle among its actions
    if draft.trace.is_none()
        && let Some(back) = draft.lasso_trace.as_ref().map(|l| &l["back_to"])
    {
        let last = steps.len();
        actions.push(match (back["action"].as_str(), back["state"].as_u64()) {
            (Some("Stuttering"), _) | (_, None) => {
                json!({ "from": last, "to": last, "stuttering": true })
            }
            (name, Some(to)) => json!({ "from": last, "to": to, "name": name }),
        });
    }
    json!({ "states": states, "actions": actions })
}

/// The generator's verdict on each POSTCONDITION
fn evaluate(check: &AfterCheck, req: &Value) -> Result<PostconditionReport, EvalFailure> {
    let scratch = check
        .cache
        .scratch("postcondition")
        .map_err(|e| format!("POSTCONDITION: {e:#}"))?;
    let input = scratch.path().join("run.json");
    let out = scratch.path().join("checked.json");
    std::fs::write(&input, req.to_string())
        .map_err(|e| format!("POSTCONDITION: write {}: {e}", input.display()))?;
    check.eval(After::Postcondition, &input, &out)?;
    let text = std::fs::read_to_string(&out)
        .map_err(|e| format!("POSTCONDITION: read {}: {e}", out.display()))?;
    let v: Value = serde_json::from_str(&text)
        .map_err(|e| format!("POSTCONDITION: the generator's output: {e}"))?;
    Ok(parse(&v)?)
}

/// The generator's `{"results": [{name, location, outcome, message}], "printed": [line]}`
fn parse(v: &Value) -> Result<PostconditionReport, String> {
    let text = |r: &Value, k: &str| r[k].as_str().unwrap_or_default().to_string();
    let checked = v["results"]
        .as_array()
        .ok_or("POSTCONDITION: the generator's output has no results")?
        .iter()
        .map(|r| {
            let holds = match r["outcome"].as_str() {
                Some("true") => Holds::True,
                Some("false") => Holds::False,
                Some("error") => Holds::Failed(text(r, "message")),
                Some("refused") => Holds::Refused(text(r, "message")),
                o => return Err(format!("POSTCONDITION: unknown outcome {o:?}")),
            };
            Ok(Checked {
                name: text(r, "name"),
                location: text(r, "location"),
                holds,
            })
        })
        .collect::<Result<_, String>>()?;
    let printed = v["printed"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|l| l.as_str().map(str::to_string))
        .collect();
    Ok(PostconditionReport {
        checked,
        printed,
        error: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_postcondition_that_fails_is_tlcs_error() {
        let v = json!({
            "results": [
                {"name": "Ok", "location": "line 3, col 7 to line 3, col 10 of module M", "outcome": "true", "message": null},
                {"name": "Bad", "location": "line 4, col 8 to line 4, col 29 of module M", "outcome": "false", "message": null},
            ],
            "printed": ["<<\"stats\", 4>>"],
        });
        let r = parse(&v).unwrap();
        assert_eq!(r.failed().map(|c| c.name.as_str()), Some("Bad"));
        assert_eq!(
            r.lines(),
            [
                "<<\"stats\", 4>>",
                "Error: Postcondition Bad at line 4, col 8 to line 4, col 29 of module M is false."
            ]
        );
        assert_eq!(r.refusal(), None);
    }

    #[test]
    fn a_failed_evaluation_carries_its_message() {
        let v = json!({
            "results": [{"name": "P", "location": "line 6, col 9 to line 6, col 51 of module M", "outcome": "error", "message": "TLCGet(distinct) was undefined."}],
            "printed": [],
        });
        let r = parse(&v).unwrap();
        assert_eq!(
            r.lines(),
            [
                "Error: Evaluating postcondition P at line 6, col 9 to line 6, col 51 of module M failed.\nTLCGet(distinct) was undefined."
            ]
        );
    }

    #[test]
    fn a_refused_postcondition_names_its_reason() {
        let v = json!({
            "results": [{"name": "P", "location": "x", "outcome": "refused", "message": "TLCGet(\"stats\") in a POSTCONDITION: unknown"}],
            "printed": [],
        });
        let r = parse(&v).unwrap();
        assert_eq!(r.failed(), None);
        assert_eq!(
            r.refusal().as_deref(),
            Some("POSTCONDITION P: TLCGet(\"stats\") in a POSTCONDITION: unknown")
        );
    }
}
