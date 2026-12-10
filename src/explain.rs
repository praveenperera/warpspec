//! `--tlc-ints`: a counterexample that ends in TLC's integer overflow, reported as TLC
//! reports it
//!
//! A backend raises one flag for a successor it cannot build, and one for an error evaluating
//! an invariant; the CPU trace tells an evaluation error from a value outside the encoding,
//! but not which evaluation error. After the check, the generator
//! stages Next, or the invariant, over the counterexample's last state as constants
//! (`tla-gpu-gen --explain-error`, see gen/src/explain.rs), where each of TLC's errors is
//! raised with TLC's text. When that is TLC's integer overflow, the verdict becomes it, with
//! TLC's message and exit code, so a trace that any backend found is reported the same way.
//! Anything else, or a state the generator cannot decide, keeps the verdict the run gave

use serde_json::{Value, json};

use crate::generator::{After, AfterCheck, EvalFailure};
use crate::outcome::{
    CheckStage, EvalError, Failure, IntError, OverflowAt, OverflowSite, PrunedCause, Raised, Stop,
    StopKind, Verdict,
};
use crate::report::{Draft, Mode, describe};

/// Where the check failed, for the generator's request
enum Site {
    Next { action: Option<String> },
    Constraint { action: Option<String> },
    ActionConstraint { action: Option<String> },
    Invariant { name: String, pruned: bool },
}

/// Whether `verdict` is an error [`apply`] needs the generator for: one TLC's integer overflow
/// may be behind under `tlc_ints`, or an invariant's error on a pruned successor, whose
/// exception class decides TLC's exit code, so a check that ends otherwise never needs it
pub fn applies(verdict: &Verdict, tlc_ints: bool) -> bool {
    needs_pruned(verdict) || site(verdict, tlc_ints).is_some()
}

/// Where the error `verdict` reports was raised, when TLC's integer overflow may be behind it
/// under `tlc_ints`, or when it is an invariant's error on a pruned successor
fn site(verdict: &Verdict, tlc_ints: bool) -> Option<Site> {
    Some(match verdict {
        Verdict::EncodingLimit(OverflowSite::Next { action, .. })
        | Verdict::Error(EvalError::Composed { action })
            if tlc_ints =>
        {
            Site::Next {
                action: action.clone(),
            }
        }
        // TLC's integer overflow is raised by the Naturals and Integers operators, which a model
        // may flag as a standard module's error
        Verdict::Error(EvalError::Next {
            action,
            raised: Raised::Error | Raised::Module | Raised::Undefined,
            stage,
        }) if tlc_ints => match stage {
            CheckStage::Next => Site::Next {
                action: action.clone(),
            },
            CheckStage::Constraint => Site::Constraint {
                action: action.clone(),
            },
            CheckStage::ActionConstraint => Site::ActionConstraint {
                action: action.clone(),
            },
        },
        Verdict::Error(
            EvalError::Invariant(n)
            | EvalError::InvariantReplayed(n)
            | EvalError::InitInvariant(n)
            | EvalError::SimInitInvariant(n),
        ) if tlc_ints => Site::Invariant {
            name: n.clone(),
            pruned: false,
        },
        Verdict::Error(EvalError::PrunedInvariant { name, .. }) => Site::Invariant {
            name: name.clone(),
            pruned: true,
        },
        _ => return None,
    })
}

/// Whether `verdict` holds a pruned-successor invariant evaluation error whose exact TLC
/// exception class (`Assert` / `Module` / `Eval`) must be classified even without `--tlc-ints`
fn needs_pruned(verdict: &Verdict) -> bool {
    match verdict {
        Verdict::Error(EvalError::PrunedInvariant { .. }) => true,
        Verdict::Violations { found, .. } => found
            .all()
            .iter()
            .any(|f| matches!(f.failure, Failure::PrunedEvaluation { .. })),
        _ => false,
    }
}

/// Extracts `(tla_state, level, initial)` from `trace` (its last state) or `pruned_state`
/// (`{"tla": ..., "level": ...}`) when no trace was rendered
fn state_and_level<'a>(
    trace: Option<&'a Value>,
    pruned_state: Option<&'a Value>,
) -> Option<(&'a Value, usize, bool)> {
    if let Some(steps) = trace.and_then(Value::as_array)
        && let Some(last) = steps.last()
    {
        return Some((&last["tla"], steps.len(), steps.len() == 1));
    }
    let ps = pruned_state?;
    let tla = ps.get("tla")?;
    let level = ps.get("level")?.as_u64()? as usize;
    Some((tla, level, level <= 1))
}

/// Parses `gen --explain-error`'s `"kind"` field into a `PrunedCause`
fn pruned_cause(found: &Value) -> Option<PrunedCause> {
    match found["kind"].as_str()? {
        "assert" => Some(PrunedCause::Assert),
        "module" => Some(PrunedCause::Module),
        "core" => Some(PrunedCause::Eval),
        _ => None,
    }
}

/// The stop of a check whose error evaluating invariant `name` on a pruned successor cannot
/// be classified, for `why`: TLC's exit code depends on the exception it raises, so the check
/// never guesses one
fn unclassified(name: &str, why: &str) -> Stop {
    Stop::new(
        StopKind::Generation,
        format!(
            "cannot tell which error TLC raises evaluating invariant {name} on a successor CONSTRAINT or ACTION_CONSTRAINT prunes, which decides TLC's exit code: {why}"
        ),
    )
}

/// TLC's exception class for the error the generator's staging `found` evaluating invariant
/// `name` on a pruned successor, or the stop saying why there is none
fn classified(name: &str, found: &Value) -> Result<PrunedCause, Stop> {
    pruned_cause(found).ok_or_else(|| {
        let why = found["refused"]
            .as_str()
            .unwrap_or("the generator finds no error there");
        unclassified(name, why)
    })
}

/// Rewrites `verdict` (and its trace heading in `draft`) when `--tlc-ints` sees TLC's integer
/// overflow, and classifies pruned-successor invariant evaluation errors (`Assert` -> exit 14,
/// module `EvalException` -> exit 255, core error -> exit 75) so BFS and `--continue` match
/// TLC's exact exit codes; stops when the check's generator can no longer evaluate it
pub fn apply(
    run: &AfterCheck,
    draft: &mut Draft,
    verdict: &mut Verdict,
    tlc_ints: bool,
) -> Result<(), Stop> {
    if let Verdict::Violations { found, .. } = verdict {
        for f in found.all_mut() {
            let Failure::PrunedEvaluation { name, cause } = &mut f.failure else {
                continue;
            };
            let Some((tla, level, _)) = state_and_level(f.trace.as_ref(), f.pruned_state.as_ref())
            else {
                return Err(unclassified(name, "the run names no pruned state"));
            };
            let request =
                json!({ "state": tla, "level": level, "site": "invariant", "invariant": name });
            let explained = match evaluate(run, &request) {
                Ok(v) => v,
                Err(EvalFailure::Generator(stop)) => return Err(stop),
                Err(EvalFailure::Failed(e)) => return Err(unclassified(name, &e)),
            };
            *cause = classified(name, &explained)?;
        }
        return Ok(());
    }
    let site = match site(verdict, tlc_ints) {
        None => return Ok(()),
        // a simulation's trace ends at the source state, as TLC's simulator's does, so the
        // replay runs from it through Next and the constraints
        Some(Site::Constraint { action } | Site::ActionConstraint { action })
            if draft.mode == Mode::Simulate =>
        {
            Site::Next { action }
        }
        Some(site) => site,
    };
    let pruned_state = draft
        .runner
        .as_ref()
        .and_then(|r| r.get("pruned_state"))
        .filter(|p| p.is_object());
    let Some((tla, level, initial)) = state_and_level(draft.trace.as_ref(), pruned_state) else {
        return match site {
            Site::Invariant { name, pruned: true } => {
                Err(unclassified(&name, "the run names no pruned state"))
            }
            _ => Ok(()),
        };
    };
    let request = match &site {
        Site::Next { .. } => json!({ "state": tla, "level": level, "site": "next" }),
        Site::Constraint { .. } => json!({ "state": tla, "level": level, "site": "constraint" }),
        Site::ActionConstraint { .. } => {
            // the step's source state, the trace's state before its last
            let from = draft
                .trace
                .as_ref()
                .and_then(Value::as_array)
                .and_then(|steps| steps.len().checked_sub(2).and_then(|i| steps.get(i)));
            let Some(from) = from else {
                return Ok(());
            };
            json!({
                "from": from["tla"],
                "state": tla,
                "level": level - 1,
                "site": "action_constraint",
            })
        }
        Site::Invariant { name, .. } => {
            json!({ "state": tla, "level": level, "site": "invariant", "invariant": name })
        }
    };
    let found = match evaluate(run, &request) {
        Ok(v) => v,
        Err(EvalFailure::Generator(stop)) => return Err(stop),
        Err(EvalFailure::Failed(e)) => {
            if let Site::Invariant { name, pruned: true } = &site {
                return Err(unclassified(name, &e));
            }
            draft.notes.push(format!(
                "--tlc-ints could not tell whether the trace ends in TLC's integer overflow: {e}"
            ));
            return Ok(());
        }
    };
    if tlc_ints && let Some(error) = found["error"].as_str().and_then(IntError::parse) {
        let at = match site {
            Site::Next { action }
            | Site::Constraint { action }
            | Site::ActionConstraint { action } => OverflowAt::Next { action },
            Site::Invariant { name, pruned } => OverflowAt::Invariant {
                name,
                initial,
                pruned,
            },
        };
        *verdict = Verdict::Error(EvalError::Int { at, error });
        // the runner's heading names the flag it raised; TLC's names the overflow
        if let Some(t) = &mut draft.trace_text {
            let rest = t.split_once('\n').map(|(_, r)| r).unwrap_or_default();
            *t = format!("{}\n{rest}", describe(verdict));
        }
        return Ok(());
    }
    if let Verdict::Error(EvalError::PrunedInvariant { name, cause }) = verdict {
        *cause = classified(name, &found)?;
        return Ok(());
    }
    if let Some(r) = found["refused"].as_str() {
        draft.notes.push(format!(
            "--tlc-ints could not tell whether the trace ends in TLC's integer overflow: {r}"
        ));
    }
    Ok(())
}

/// The generator's answer to `request`
fn evaluate(run: &AfterCheck, request: &Value) -> Result<Value, EvalFailure> {
    let scratch = run.cache.scratch("explain").map_err(|e| format!("{e:#}"))?;
    let input = scratch.path().join("state.json");
    let out = scratch.path().join("explained.json");
    // the generator replays the startup as the model's generation saw it run, so an error's
    // evaluation reads the values TLC computed once
    let mut request = request.clone();
    if let Some(r) = &run.assumed_io {
        request["assumed_io"] = r.clone();
    }
    std::fs::write(&input, request.to_string())
        .map_err(|e| format!("write {}: {e}", input.display()))?;
    run.eval(After::Explain, &input, &out)?;
    let text = std::fs::read_to_string(&out).map_err(|e| format!("read {}: {e}", out.display()))?;
    Ok(serde_json::from_str(&text).map_err(|e| format!("the generator's answer: {e}"))?)
}
