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
use crate::outcome::{EvalError, IntError, OverflowAt, OverflowSite, Raised, Stop, Verdict};
use crate::report::{Draft, describe};

/// Where the check failed, for the generator's request
enum Site {
    Next { action: Option<String> },
    Invariant(String),
}

/// Whether `verdict` is an error [`apply`] may find TLC's integer overflow behind, so a
/// check that ends otherwise never needs the generator for it
pub fn applies(verdict: &Verdict) -> bool {
    site(verdict).is_some()
}

/// Where the error `verdict` reports was raised, when TLC's integer overflow may be behind it
fn site(verdict: &Verdict) -> Option<Site> {
    Some(match verdict {
        Verdict::Error(
            EvalError::EncodingOverflow(OverflowSite::Next { action, .. })
            | EvalError::Composed { action }
            | EvalError::Next {
                action,
                raised: Raised::Error | Raised::Module,
            },
        ) => Site::Next {
            action: action.clone(),
        },
        Verdict::Error(
            EvalError::Invariant(n)
            | EvalError::InvariantReplayed(n)
            | EvalError::InitInvariant(n)
            | EvalError::SimInitInvariant(n),
        ) => Site::Invariant(n.clone()),
        _ => return None,
    })
}

/// Rewrites `verdict`, and the trace's heading in `draft`, as TLC's integer overflow when that
/// is the error TLC raises at the trace's last state; stops when the check's generator can no
/// longer evaluate it
pub fn apply(run: &AfterCheck, draft: &mut Draft, verdict: &mut Verdict) -> Result<(), Stop> {
    let Some(site) = site(verdict) else {
        return Ok(());
    };
    let Some(steps) = draft.trace.as_ref().and_then(Value::as_array) else {
        return Ok(());
    };
    let (Some(last), initial) = (steps.last(), steps.len() == 1) else {
        return Ok(());
    };
    // the trace starts at the initial state, TLC's level 1
    let level = steps.len();
    let request = match &site {
        Site::Next { .. } => json!({ "state": last["tla"], "level": level, "site": "next" }),
        Site::Invariant(n) => {
            json!({ "state": last["tla"], "level": level, "site": "invariant", "invariant": n })
        }
    };
    let found = match evaluate(run, &request) {
        Ok(v) => v,
        Err(EvalFailure::Generator(stop)) => return Err(stop),
        Err(EvalFailure::Failed(e)) => {
            draft.notes.push(format!(
                "--tlc-ints could not tell whether the trace ends in TLC's integer overflow: {e}"
            ));
            return Ok(());
        }
    };
    let Some(error) = found["error"].as_str().and_then(IntError::parse) else {
        if let Some(r) = found["refused"].as_str() {
            draft.notes.push(format!(
                "--tlc-ints could not tell whether the trace ends in TLC's integer overflow: {r}"
            ));
        }
        return Ok(());
    };
    let at = match site {
        Site::Next { action } => OverflowAt::Next { action },
        Site::Invariant(name) => OverflowAt::Invariant { name, initial },
    };
    *verdict = Verdict::Error(EvalError::Int { at, error });
    // the runner's heading names the flag it raised; TLC's names the overflow
    if let Some(t) = &mut draft.trace_text {
        let rest = t.split_once('\n').map(|(_, r)| r).unwrap_or_default();
        *t = format!("{}\n{rest}", describe(verdict));
    }
    Ok(())
}

/// The generator's answer to `request`
fn evaluate(run: &AfterCheck, request: &Value) -> Result<Value, EvalFailure> {
    let scratch = run.cache.scratch("explain").map_err(|e| format!("{e:#}"))?;
    let input = scratch.path().join("state.json");
    let out = scratch.path().join("explained.json");
    std::fs::write(&input, request.to_string())
        .map_err(|e| format!("write {}: {e}", input.display()))?;
    run.eval(After::Explain, &input, &out)?;
    let text = std::fs::read_to_string(&out).map_err(|e| format!("read {}: {e}", out.display()))?;
    Ok(serde_json::from_str(&text).map_err(|e| format!("the generator's answer: {e}"))?)
}
