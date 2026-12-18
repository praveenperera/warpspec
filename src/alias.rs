//! The cfg's `ALIAS`: every counterexample a check printed, rewritten through it
//!
//! Every backend's trace ends up in the report as JSON steps, each with its variables as TLA+
//! text, and as TLC's text. The generator folds the ALIAS over those states
//! (`tla-gpu-gen --eval-alias`, see gen/src/alias.rs) in one run after the check, so a trace
//! the CPU runner, the Cranelift JIT, Metal or CUDA found is aliased the same way. Each step's
//! `tla` and `vars` then hold the ALIAS's fields, its `unaliased` the state's variables, and
//! each state's lines in the text are the ALIAS's
//!
//! Each state steps to the next one in its trace for the ALIAS's primed variables, as TLC
//! evaluates it: the last state of a safety trace or of a stuttering lasso steps to itself,
//! and the last state of a lasso's cycle steps back to the state the cycle returns to

use std::path::Path;

use serde_json::{Value, json};

use crate::generator::{After, AfterCheck, EvalFailure};
use crate::outcome::{Found, Stop, StopTotals, Verdict};
use crate::report::{Draft, ViewError};

/// What the report says about the ALIAS
#[derive(Clone, Debug, Default, PartialEq)]
pub struct AliasReport {
    /// The operator the cfg names
    pub name: String,
    /// Why the traces, or some of their states, could not be printed through it, which
    /// leaves those unaliased
    pub error: Option<String>,
    /// States TLC prints unaliased too: an error evaluating the ALIAS, or a value that is no
    /// record
    pub warnings: Vec<String>,
}

impl AliasReport {
    pub fn to_json(&self) -> Value {
        json!({ "name": self.name, "error": self.error, "warnings": self.warnings })
    }
}

/// Everything rewriting the traces needs, from the check that printed them
pub struct AliasRun {
    pub name: String,
    pub check: AfterCheck,
    /// How a state the ALIAS gives no record for prints
    pub unaliased: Unaliased,
}

/// How TLC prints a state whose ALIAS is no record
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unaliased {
    /// Its variables
    Variables,
    /// Through the cfg's VIEW, under `-view`
    View,
    /// Through the VIEW, under `-view` with `-difftrace`, whose diff over a mix of aliased and
    /// viewed states warpspec does not reproduce
    ViewDiffed,
}

/// The ALIAS the cfg at `path` names, if any; a cfg that does not parse names none here, and
/// the generator reports why
pub fn configured(path: &Path) -> Option<String> {
    warpspec_syntax::cfg::parse_file(path)
        .ok()?
        .alias
        .map(|n| n.as_str().to_string())
}

/// The states and steps the generator aliases: `{"states": [tla], "steps": [[i, next,
/// first]]}`, `first` the first state of `i`'s trace, where TLCExt's `Trace` starts
#[derive(Default)]
struct Request {
    states: Vec<Value>,
    steps: Vec<[usize; 3]>,
}

impl Request {
    /// The steps of one trace, its last state stepping to the state `last_next` indexes in
    /// it, or to itself
    fn behavior(&mut self, steps: &[&Value], last_next: Option<usize>) {
        let base = self.states.len();
        for s in steps {
            self.states
                .push(s.get("tla").cloned().unwrap_or(Value::Null));
        }
        let n = steps.len();
        for i in 0..n {
            let next = if i + 1 < n {
                i + 1
            } else {
                last_next.filter(|&j| j < n).unwrap_or(i)
            };
            self.steps.push([base + i, base + next, base]);
        }
    }
}

/// A safety trace's steps
fn trace_steps(t: &Value) -> Vec<&Value> {
    t.as_array().map(|a| a.iter().collect()).unwrap_or_default()
}

/// A lasso's steps, stem then cycle, and the index the last one steps back to
fn lasso_steps(l: &Value) -> (Vec<&Value>, Option<usize>) {
    let part = |k: &str| l.get(k).and_then(Value::as_array).into_iter().flatten();
    let steps: Vec<&Value> = part("stem").chain(part("cycle")).collect();
    let back = &l["back_to"];
    let next = (back["action"] != "Stuttering")
        .then(|| back["state"].as_u64())
        .flatten()
        .and_then(|k| usize::try_from(k).ok()?.checked_sub(1));
    (steps, next)
}

/// Why a state prints its variables instead of the ALIAS's fields
#[derive(PartialEq)]
enum Why {
    /// Evaluating the ALIAS failed with this message, as TLC reports
    Failed(String),
    /// The ALIAS is no record, which TLC prints unaliased too
    NotRecord,
    /// The generator cannot fold the ALIAS on the state, for this reason, where TLC would
    Refused(String),
}

/// States TLC prints unaliased for one reason, by number
struct UnaliasedStates {
    why: Why,
    states: Vec<u64>,
}

/// The warnings for the states TLC prints unaliased too, one per reason, and the error for
/// those the generator could not alias, if any
fn findings(
    name: &str,
    found: Vec<UnaliasedStates>,
    unaliased: Unaliased,
) -> (Vec<String>, Option<String>) {
    let mut warnings = Vec::new();
    let mut errors = Vec::new();
    for u in found {
        let one = u.states.len() == 1;
        let states = u
            .states
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        let (on, print) = if one {
            ("state", "that state prints its")
        } else {
            ("states", "those states print their")
        };
        match u.why {
            Why::Failed(m) => warnings.push(format!(
                "ALIAS {name} failed to evaluate on {on} {states} ({m}); as TLC does, {print} variables and _ALIASEvalError"
            )),
            Why::NotRecord => warnings.push(match unaliased {
                Unaliased::Variables => format!(
                    "ALIAS {name} is no record on {on} {states}; as TLC does, {print} variables"
                ),
                Unaliased::View | Unaliased::ViewDiffed => format!(
                    "ALIAS {name} is no record on {on} {states}; as TLC's -view does, {print} VIEW"
                ),
            }),
            Why::Refused(m) => errors.push(format!("{m}; on {on} {states}, {print} variables")),
        }
    }
    (warnings, (!errors.is_empty()).then(|| errors.join(". ")))
}

/// The failures whose traces print beside the verdict's own: the false invariants TLC's
/// `-continue` reported before the stop it stops at, then a continued search's failures
fn found_traces<'a>(draft: &'a Draft, verdict: &'a Verdict) -> impl Iterator<Item = &'a Found> {
    let before = match &draft.stopped_bfs {
        Some(StopTotals::Interrupted(stop)) => stop.before.as_slice(),
        _ => &[],
    };
    let found = match verdict {
        Verdict::Violations { found, .. } => found.all(),
        _ => &[],
    };
    before.iter().chain(found)
}

/// [`found_traces`], to rewrite, in the same order
fn found_traces_mut<'a>(
    stopped: &'a mut Option<StopTotals>,
    verdict: &'a mut Verdict,
) -> impl Iterator<Item = &'a mut Found> {
    let before = match stopped {
        Some(StopTotals::Interrupted(stop)) => stop.before.as_mut_slice(),
        _ => &mut [],
    };
    let found = match verdict {
        Verdict::Violations { found, .. } => found.all_mut(),
        _ => &mut [],
    };
    before.iter_mut().chain(found)
}

/// The states of every trace in `draft` and `verdict`, in the order the rewrites take them
fn request(draft: &Draft, verdict: &Verdict) -> Request {
    let mut req = Request::default();
    if let Some(t) = &draft.trace {
        req.behavior(&trace_steps(t), None);
    }
    if let Some(l) = &draft.lasso_trace {
        let (steps, next) = lasso_steps(l);
        req.behavior(&steps, next);
    }
    for f in found_traces(draft, verdict) {
        if let Some(t) = &f.trace {
            req.behavior(&trace_steps(t), None);
        }
    }
    req
}

/// Rewrites every trace in `draft` and `verdict` through the ALIAS; stops when the check's
/// generator can no longer evaluate it
pub fn apply(
    replay: Option<&mut warpspec_abi::effect_gate::OrderedReplay>,
    run: &AliasRun,
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<(), Stop> {
    let mut report = AliasReport {
        name: run.name.clone(),
        ..AliasReport::default()
    };
    let req = request(draft, verdict);
    let lasso = draft.lasso_trace.is_some();
    if !req.steps.is_empty() {
        let what = format!("ALIAS {}", run.name);
        let replay =
            replay.ok_or_else(|| crate::effects::refused("no ordered replay for the alias"))?;
        let phase = warpspec_gen::Finalizer::Replay(replay, &mut draft.finalizer_writes);
        let results = evaluate(&run.check, &what, &req, After::Finalizer(phase))
            .map_err(|e| match e {
                EvalFailure::Generator(stop) => Fallback::Generator(stop),
                EvalFailure::Failed(m) => Fallback::Unprinted(m),
            })
            .and_then(|r| view_unaliased(run, &req, r));
        match results {
            Err(Fallback::Generator(stop)) => return Err(stop),
            Err(Fallback::Stop(why)) => {
                *verdict = Verdict::Stopped(Stop::unsupported(why));
            }
            Err(Fallback::Unprinted(e)) if lasso => return Err(Stop::unsupported(e)),
            Err(Fallback::Unprinted(e)) => {
                report.error = Some(format!("{e}; the trace prints the states' variables"));
            }
            Ok((results, viewed)) => {
                // a trace is aliased whole or not at all
                let saved = (
                    draft.trace.clone(),
                    draft.lasso_trace.clone(),
                    draft.trace_text.clone(),
                    draft.stopped_bfs.clone(),
                    verdict.clone(),
                );
                let mut found = Vec::new();
                match rewrite_all(draft, verdict, &results, &mut found) {
                    Ok(()) => {
                        // a refused expression gives no evidence of the fields TLC prints
                        if lasso
                            && let Some(message) = found.iter().find_map(|u| match &u.why {
                                Why::Refused(m) => Some(m),
                                Why::Failed(_) | Why::NotRecord => None,
                            })
                        {
                            return Err(Stop::unsupported(message.clone()));
                        }
                        (report.warnings, report.error) = findings(&run.name, found, run.unaliased);
                        // a safety trace whose last state prints through the VIEW ends where
                        // the VIEW's text does, as `apply_view` leaves it
                        let trace_len = draft.trace.as_ref().map_or(0, |t| trace_steps(t).len());
                        draft.trace_bare_end = draft.lasso_trace.is_none()
                            && trace_len
                                .checked_sub(1)
                                .is_some_and(|last| viewed.contains(&last))
                            && results[trace_len - 1]["text"]
                                .as_str()
                                .is_some_and(|s| !s.ends_with('\n'));
                    }
                    Err(e) if lasso => return Err(Stop::unsupported(e)),
                    Err(e) => {
                        (
                            draft.trace,
                            draft.lasso_trace,
                            draft.trace_text,
                            draft.stopped_bfs,
                            *verdict,
                        ) = saved;
                        report.error = Some(format!(
                            "ALIAS {} could not be applied to the trace: {e}; the trace prints the states' variables",
                            run.name
                        ));
                    }
                }
            }
        }
    }
    draft.alias = Some(report);
    Ok(())
}

/// Why the states the ALIAS gives no record for could not print as TLC prints them
enum Fallback {
    /// The check's pinned generator can no longer answer for this check
    Generator(Stop),
    /// Evaluating the ALIAS failed, which leaves every state printing its variables
    Unprinted(String),
    /// TLC prints them through the VIEW, which warpspec cannot reproduce here
    Stop(String),
}

/// Under `-view`, the ALIAS's `results` with each state it gives no record for printed
/// through the VIEW, as TLC prints it, and the indexes of those states
fn view_unaliased(
    run: &AliasRun,
    req: &Request,
    mut results: Vec<Value>,
) -> Result<(Vec<Value>, Vec<usize>), Fallback> {
    let unaliased: Vec<usize> = (results.iter().enumerate())
        .filter(|(_, r)| r["kind"] == "not_record")
        .map(|(i, _)| i)
        .collect();
    if unaliased.is_empty() || run.unaliased == Unaliased::Variables {
        return Ok((results, Vec::new()));
    }
    let stop = |why: String| {
        Fallback::Stop(format!(
            "-view: ALIAS {} is no record on a state of the counterexample, which TLC prints through the VIEW, {why}",
            run.name
        ))
    };
    if run.unaliased == Unaliased::ViewDiffed {
        return Err(stop(
            "and -difftrace's diff over aliased and viewed states is not reproduced".into(),
        ));
    }
    let viewed = evaluate(&run.check, "-view", req, After::Alias).map_err(|e| match e {
        EvalFailure::Generator(s) => Fallback::Generator(s),
        EvalFailure::Failed(m) => stop(m),
    })?;
    for &i in &unaliased {
        let v = &viewed[i];
        if v["kind"] == "eval_error" || v["kind"] == "refused" {
            let m = v["message"].as_str().unwrap_or_default();
            return Err(stop(format!("where the VIEW cannot be printed ({m})")));
        }
        results[i]["text"] = v["text"].clone();
    }
    Ok((results, unaliased))
}

/// Rewrites the text of every trace in `draft` and `verdict` through the cfg's VIEW, as TLC's
/// `-view` prints them; the JSON steps keep the states' variables, as TLC's `-dumpTrace`
/// writes them. A state the generator cannot print through the VIEW as TLC does stops the
/// check, with no verdict, rather than print its variables or anything else TLC would not.
/// With `diff`, TLC's `-difftrace`, which prints the last state whole when it holds, the trace
/// is diffed over the states' variables first, as TLC diffs them, and only the states it
/// prints whole print through the VIEW. Says whether it rewrote the traces, and so diffed them
pub fn apply_view(
    check: &AfterCheck,
    diff: Option<bool>,
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<bool, Stop> {
    let req = request(draft, verdict);
    if req.steps.is_empty() {
        return Ok(false);
    }
    // the counterexample TLC prints is not known, so the check stops without one
    let unprinted = |why: String, draft: &mut Draft, verdict: &mut Verdict| {
        let why = match why.starts_with("-view") {
            true => why,
            false => format!("-view: {why}"),
        };
        *verdict = Verdict::Stopped(
            Stop::unsupported(format!("{why}; the counterexample is not printed rather than printed other than as TLC prints it"),
            )
            .with_hint("rerun without -view to print the counterexample's variables"),
        );
        draft.trace = None;
        draft.lasso_trace = None;
        draft.trace_text = None;
        Ok(false)
    };
    let results = match evaluate(check, "-view", &req, After::Alias) {
        Ok(r) => r,
        Err(EvalFailure::Generator(stop)) => return Err(stop),
        Err(EvalFailure::Failed(e)) => return unprinted(e, draft, verdict),
    };
    // TLC stops printing a trace at the first state it prints through the VIEW that fails to
    // evaluate, with that error, which a safety counterexample prints after the states
    // before it; any other is refused rather than printed differently
    let printed =
        |i: usize, n: usize| diff.is_none_or(|whole_last| i == 0 || (whole_last && i + 1 == n));
    // a state that prints through the VIEW in a way the generator does not know stops the
    // check, wherever it is, as which states TLC prints whole is decided after
    if let Some(m) = (results.iter())
        .find(|r| r["kind"] == "refused")
        .and_then(|r| r["message"].as_str())
    {
        return unprinted(m.to_string(), draft, verdict);
    }
    let failed_at = |from: usize, n: usize| {
        (0..n).find(|&i| printed(i, n) && results[from + i]["kind"] == "eval_error")
    };
    let trace_len = draft.trace.as_ref().map_or(0, |t| trace_steps(t).len());
    let lasso = draft.lasso_trace.is_some();
    let in_trace = (!lasso).then(|| failed_at(0, trace_len)).flatten();
    let elsewhere = results[if lasso { 0 } else { trace_len }..]
        .iter()
        .find(|r| r["kind"] == "eval_error");
    // the failing state's place in a safety trace, or None for one anywhere else
    let failure = match (in_trace, elsewhere) {
        (Some(i), _) => Some((Some(i), &results[i])),
        (None, Some(r)) => Some((None, r)),
        (None, None) => None,
    };
    if let Some((at, r)) = failure {
        let message = r["message"].as_str().unwrap_or_default().to_string();
        match at.and_then(std::num::NonZeroUsize::new) {
            Some(state) => draft.view_error = Some(ViewError { state, message }),
            None => {
                *verdict = Verdict::Stopped(Stop::unsupported(format!(
                    "-view: the VIEW fails to evaluate on a state of the counterexample ({message}), where TLC stops printing it, which warpspec reproduces only after a safety counterexample's first state"
                )));
                return Ok(false);
            }
        }
    }
    let saved = (
        draft.trace_text.clone(),
        draft.stopped_bfs.clone(),
        verdict.clone(),
    );
    let mut at = 0;
    let mut blocks = |n: usize| -> Vec<String> {
        let b = results[at..at + n]
            .iter()
            .map(|r| r["text"].as_str().unwrap_or_default().to_string())
            .collect();
        at += n;
        b
    };
    // TLC prints a whole state through the VIEW, and diffs the others over their variables
    let through = |text: &mut Option<String>, b: Vec<String>| -> Result<(), String> {
        let Some(whole_last) = diff else {
            return rewrite_text(text, &b);
        };
        let Some(t) = text.as_mut() else {
            return Ok(());
        };
        let last = (whole_last && !crate::trace_dump::is_lasso(t)).then(|| b.len() - 1);
        *t = crate::trace_dump::diff_trace(t, whole_last);
        let masked: Vec<Option<&str>> = b
            .iter()
            .enumerate()
            .map(|(i, s)| (i == 0 || Some(i) == last).then_some(s.as_str()))
            .collect();
        rewrite_masked(text, &masked)
    };
    let mut bare_end = false;
    let mut rewrite = || -> Result<(), String> {
        let lasso = draft.lasso_trace.is_some();
        if let Some(t) = &draft.trace {
            let b = blocks(trace_steps(t).len());
            if !lasso {
                // the last state prints through the VIEW unless -difftrace diffs it
                let last_viewed = diff.is_none_or(|whole_last| whole_last);
                bare_end = last_viewed && b.last().is_some_and(|s| !s.ends_with('\n'));
                through(&mut draft.trace_text, b)?;
            }
        }
        if let Some(l) = &draft.lasso_trace {
            let b = blocks(lasso_steps(l).0.len());
            through(&mut draft.trace_text, b)?;
        }
        for f in found_traces_mut(&mut draft.stopped_bfs, verdict) {
            if let Some(t) = &f.trace {
                let b = blocks(trace_steps(t).len());
                through(&mut f.trace_text, b)?;
            }
        }
        Ok(())
    };
    let rewritten = rewrite();
    if let Err(e) = rewritten {
        (draft.trace_text, draft.stopped_bfs, *verdict) = saved;
        return unprinted(e, draft, verdict);
    }
    draft.trace_bare_end = bare_end;
    Ok(true)
}

/// The generator's steps through `what`, the ALIAS or with `view` the VIEW, one per step of
/// `req`
fn evaluate(
    check: &AfterCheck,
    what: &str,
    req: &Request,
    phase: After<'_>,
) -> Result<Vec<Value>, EvalFailure> {
    let scratch = check
        .cache
        .scratch("alias")
        .map_err(|e| format!("{what}: {e:#}"))?;
    let input = scratch.path().join("states.json");
    let out = scratch.path().join("aliased.json");
    let view = matches!(phase, After::Alias);
    let mut body = json!({ "states": req.states, "steps": req.steps, "view": view });
    // the generator replays the ASSUMEs as the model's generation saw them run
    check.startup_request(&mut body);
    // and reads the states' variables as the model read them
    if let Some(s) = &check.stored_sets {
        body["stored_sets"] = json!(s);
    }
    std::fs::write(&input, body.to_string())
        .map_err(|e| format!("{what}: write {}: {e}", input.display()))?;
    check.eval(phase, &input, &out)?;
    let text = std::fs::read_to_string(&out)
        .map_err(|e| format!("{what}: read {}: {e}", out.display()))?;
    let v: Value =
        serde_json::from_str(&text).map_err(|e| format!("{what}: the generator's output: {e}"))?;
    let steps = v["steps"].as_array().cloned().unwrap_or_default();
    if steps.len() != req.steps.len() {
        return Err(format!(
            "{what}: the generator printed {} states of {}",
            steps.len(),
            req.steps.len()
        )
        .into());
    }
    Ok(steps)
}

/// Puts `results` into every trace, in the order `apply` asked for them
fn rewrite_all(
    draft: &mut Draft,
    verdict: &mut Verdict,
    results: &[Value],
    found: &mut Vec<UnaliasedStates>,
) -> Result<(), String> {
    let mut at = 0;
    let lasso = draft.lasso_trace.is_some();
    if let Some(t) = draft.trace.as_mut() {
        let blocks = rewrite_steps(
            t.as_array_mut().into_iter().flatten(),
            results,
            &mut at,
            found,
        );
        if !lasso {
            rewrite_text(&mut draft.trace_text, &blocks)?;
        }
    }
    if let Some(Value::Object(l)) = draft.lasso_trace.as_mut() {
        let mut blocks = Vec::new();
        for k in ["stem", "cycle"] {
            let steps = l
                .get_mut(k)
                .and_then(Value::as_array_mut)
                .into_iter()
                .flatten();
            blocks.extend(rewrite_steps(steps, results, &mut at, found));
        }
        rewrite_text(&mut draft.trace_text, &blocks)?;
    }
    for f in found_traces_mut(&mut draft.stopped_bfs, verdict) {
        if let Some(t) = f.trace.as_mut() {
            let blocks = rewrite_steps(
                t.as_array_mut().into_iter().flatten(),
                results,
                &mut at,
                found,
            );
            rewrite_text(&mut f.trace_text, &blocks)?;
        }
    }
    Ok(())
}

/// Each step's JSON through its result, returning each state's text
fn rewrite_steps<'v>(
    steps: impl Iterator<Item = &'v mut Value>,
    results: &[Value],
    at: &mut usize,
    found: &mut Vec<UnaliasedStates>,
) -> Vec<String> {
    let mut blocks = Vec::new();
    for step in steps {
        let r = &results[*at];
        *at += 1;
        let number = step["state"].as_u64().unwrap_or(0);
        let unaliased = json!({ "tla": step["tla"].take(), "vars": step["vars"].take() });
        step["tla"] = r["tla"].clone();
        step["vars"] = r["vars"].clone();
        step["unaliased"] = unaliased;
        let why = match r["kind"].as_str() {
            Some("eval_error") => Some(Why::Failed(
                r["message"].as_str().unwrap_or_default().to_string(),
            )),
            Some("not_record") => Some(Why::NotRecord),
            Some("refused") => Some(Why::Refused(
                r["message"].as_str().unwrap_or_default().to_string(),
            )),
            _ => None,
        };
        if let Some(why) = why {
            match found.iter_mut().find(|u| u.why == why) {
                Some(u) => u.states.push(number),
                None => found.push(UnaliasedStates {
                    why,
                    states: vec![number],
                }),
            }
        }
        blocks.push(r["text"].as_str().unwrap_or_default().to_string());
    }
    blocks
}

/// Replaces the variable lines of each state in TLC's text with `blocks`, in order: the lines
/// after `State n: <...>`, or after the line ending `by the initial state:`, up to and with
/// the blank line that ends them. TLC prints a state as its text and a newline, so the lines
/// of the default form end in a blank line and a `_format` without `%n` in none. The text
/// ends where it did: after its last state's last line, without the newline the report
/// prints after it, so a `_format` that ends in more than one `%n` keeps the rest
fn rewrite_text(text: &mut Option<String>, blocks: &[String]) -> Result<(), String> {
    let blocks: Vec<Option<&str>> = blocks.iter().map(|b| Some(b.as_str())).collect();
    rewrite_masked(text, &blocks)
}

/// `rewrite_text`, keeping the lines of each state whose block is None
fn rewrite_masked(text: &mut Option<String>, blocks: &[Option<&str>]) -> Result<(), String> {
    let Some(t) = text.as_ref() else {
        return Ok(());
    };
    let mut out = String::new();
    let mut lines = t.lines().peekable();
    let mut next = blocks.iter();
    let mut last_block = None;
    while let Some(line) = lines.next() {
        out.push_str(line);
        out.push('\n');
        last_block = None;
        let header = (line.starts_with("State ") && line.contains(": <"))
            || line.ends_with(" by the initial state:");
        if !header {
            continue;
        }
        let Some(block) = next
            .next()
            .ok_or("the text prints more states than the trace holds")?
        else {
            continue;
        };
        while lines.next_if(|l| !l.is_empty()).is_some() {}
        lines.next_if(|l| l.is_empty());
        out.push_str(block);
        out.push('\n');
        last_block = Some(block);
    }
    if next.next().is_some() {
        return Err("the text prints fewer states than the trace holds".to_string());
    }
    // the newline after the last line or state, then the one ending that state's last line
    out.pop();
    if last_block.is_some_and(|b| b.ends_with('\n')) {
        out.pop();
    }
    if t.ends_with('\n') {
        out.push('\n');
    }
    *text = Some(out);
    Ok(())
}

/// Rewrites the trace in `draft` through the rows the interpreter's printer showed under the
/// ALIAS `name`, as TLC printed them, refusing a trace whose states the rows do not match
pub(crate) fn apply_interpreted(
    name: String,
    rows: &[warpspec_interp::DisplayRow],
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<(), Stop> {
    let states = request(draft, verdict).steps.len();
    let results: Vec<Value> = rows
        .iter()
        // the trace text prints each state's lines with the newline that ends the last one
        .map(|r| json!({"text": format!("{}\n", r.shown.text), "tla": r.shown.tla, "vars": r.shown.vars}))
        .collect();
    let mut found = Vec::new();
    let alone = draft.lasso_trace.is_none() && found_traces(draft, verdict).next().is_none();
    match draft.trace.as_mut() {
        _ if rows.len() == states => {
            rewrite_all(draft, verdict, &results, &mut found).map_err(Stop::unsupported)?;
        }
        // TLC's printer stopped rebuilding the last step, after the rows before it. The text
        // keeps the last state, which the report drops behind the rebuild error
        Some(t) if alone && draft.rebuild.is_some() && rows.len() + 1 == states => {
            let steps = t.as_array_mut().into_iter().flatten().take(rows.len());
            let blocks = rewrite_steps(steps, &results, &mut 0, &mut found);
            let masked: Vec<Option<&str>> = blocks
                .iter()
                .map(|b| Some(b.as_str()))
                .chain(std::iter::once(None))
                .collect();
            rewrite_masked(&mut draft.trace_text, &masked).map_err(Stop::unsupported)?;
        }
        _ => {
            return Err(Stop::unsupported(format!(
                "an ALIAS on {} of a trace of {states} states",
                rows.len()
            )));
        }
    }
    draft.alias = Some(AliasReport {
        name,
        ..AliasReport::default()
    });
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lasso_last_state_steps_back_to_the_cycle() {
        let l = json!({
            "stem": [{"state": 1, "tla": {"x": "0"}}],
            "cycle": [{"state": 2, "tla": {"x": "1"}}, {"state": 3, "tla": {"x": "2"}}],
            "back_to": {"state": 2, "action": "Next", "slot": 0},
        });
        let (steps, next) = lasso_steps(&l);
        let mut req = Request::default();
        req.behavior(&steps, next);
        assert_eq!(req.steps, vec![[0, 1, 0], [1, 2, 0], [2, 1, 0]]);

        let stutter = json!({
            "stem": [],
            "cycle": [{"state": 1, "tla": {"x": "0"}}],
            "back_to": {"state": 1, "action": "Stuttering"},
        });
        let (steps, next) = lasso_steps(&stutter);
        req.behavior(&steps, next);
        // the safety trace and the stuttering state step to themselves at the end
        assert_eq!(req.steps[3], [3, 3, 3]);
        req.behavior(&trace_steps(&json!([{"tla": {}}, {"tla": {}}])), None);
        assert_eq!(req.steps[4..], [[4, 5, 4], [5, 5, 4]]);
    }

    #[test]
    fn text_blocks_are_replaced_in_order() {
        let mut text = Some(
            "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\nState 2: <Inc>\n/\\ x = 1\n/\\ y = 0".to_string(),
        );
        rewrite_text(
            &mut text,
            &["s = 0\n".to_string(), "/\\ s = 1\n/\\ n = 2\n".to_string()],
        )
        .unwrap();
        assert_eq!(
            text.as_deref(),
            Some(
                "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\ns = 0\n\nState 2: <Inc>\n/\\ s = 1\n/\\ n = 2"
            )
        );

        let mut init =
            Some("Error: Invariant Inv is violated by the initial state:\nx = 0".to_string());
        rewrite_text(&mut init, &["a = 1\n".to_string()]).unwrap();
        assert_eq!(
            init.as_deref(),
            Some("Error: Invariant Inv is violated by the initial state:\na = 1")
        );

        let mut lasso = Some(
            "Error: Temporal property Live was violated.\n\nError: The following behavior constitutes a counter-example:\n\nState 1: <Initial predicate>\nx = 0\n\nState 2: Stuttering".to_string(),
        );
        rewrite_text(&mut lasso, &["/\\ x = 0\n/\\ nx = 0\n".to_string()]).unwrap();
        assert!(
            lasso
                .unwrap()
                .ends_with("/\\ x = 0\n/\\ nx = 0\n\nState 2: Stuttering")
        );

        // a _format without %n runs into the next state's header, as in TLC
        let mut line = Some(
            "State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 0\n\nState 2: <Inc>\n/\\ x = 1\n/\\ y = 0"
                .to_string(),
        );
        rewrite_text(&mut line, &["x=0y=0".into(), "x=1y=0".into()]).unwrap();
        assert_eq!(
            line.as_deref(),
            Some("State 1: <Initial predicate>\nx=0y=0\nState 2: <Inc>\nx=1y=0")
        );

        // a _format's last %n of the last state is the newline the report prints after it,
        // and any before it stay
        let mut twice = Some("State 1: <Initial predicate>\nx = 0".to_string());
        rewrite_text(&mut twice, &["x=0\n\n".into()]).unwrap();
        assert_eq!(
            twice.as_deref(),
            Some("State 1: <Initial predicate>\nx=0\n")
        );

        let mut short = Some("State 1: <Initial predicate>\nx = 0".to_string());
        assert!(rewrite_text(&mut short, &[]).is_err());
        assert!(rewrite_text(&mut short, &["a\n".into(), "b\n".into()]).is_err());
    }
}
