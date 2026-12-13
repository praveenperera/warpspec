//! A counterexample that ends in TLC's integer overflow, reported as TLC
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
//!
//! The same staging tells the class of an invariant's error that TLC's exit depends on: on a
//! successor the constraints prune, on another successor TLC's replay of the step meets
//! first, and the error `-continue` stops at, which it records again with its own class (14
//! for a false `Assert`, 255 for any other). A check that needs a class it cannot tell stops
//! rather than guess

use serde_json::{Value, json};

use crate::generator::{After, AfterCheck, EvalFailure};
use crate::outcome::{
    CheckStage, ContinuedRaise, EvalError, EvaluatedOn, Failure, IntError, InvariantReplay,
    KeepCallStack, OverflowAt, OverflowSite, PrunedCause, Raised, Stop, StopKind, StopTotals,
    Verdict,
};
use crate::report::{Draft, Mode, describe};
use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::CheckMode;

/// Where the check failed, for the generator's request
enum Site {
    Next { action: Option<String> },
    Constraint { action: Option<String> },
    ActionConstraint { action: Option<String> },
    Invariant { name: String, pruned: bool },
}

/// Whether `verdict` (or an error that preceded a continued deadlock stop) is an error
/// [`apply`] needs the generator for: one TLC's integer overflow may be behind under
/// `tlc_ints`, or an invariant's error on a pruned successor, whose exception class decides
/// TLC's exit code, so a check that ends otherwise never needs it
pub fn applies(verdict: &Verdict, stopped_bfs: Option<&StopTotals>, tlc_ints: bool) -> bool {
    needs_class(verdict)
        || site(verdict, tlc_ints).is_some()
        || raised_before_deadlock_site(verdict, stopped_bfs, tlc_ints).is_some()
}

/// The site of a `Next` error that preceded a continued deadlock stop when `--tlc-ints` may
/// classify it as TLC's integer overflow
fn raised_before_deadlock_site(
    verdict: &Verdict,
    stopped_bfs: Option<&StopTotals>,
    tlc_ints: bool,
) -> Option<Site> {
    if !tlc_ints || !matches!(verdict, Verdict::Deadlock) {
        return None;
    }
    let Some(StopTotals::Interrupted(stop)) = stopped_bfs else {
        return None;
    };
    let raised = stop.raised.as_ref()?;
    site(&Verdict::Error(raised.clone()), tlc_ints)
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
            raised: raised @ (Raised::Error | Raised::Module | Raised::Undefined | Raised::Unknown),
            stage,
            ..
        }) if tlc_ints || *raised == Raised::Module => match stage {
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
            EvalError::Invariant { name: n, .. } | EvalError::ContinuedInvariant { name: n, .. },
        ) if tlc_ints => Site::Invariant {
            name: n.clone(),
            pruned: false,
        },
        Verdict::Error(EvalError::InitInvariant(n) | EvalError::SimInitInvariant(n)) => {
            Site::Invariant {
                name: n.clone(),
                pruned: false,
            }
        }
        Verdict::Error(EvalError::PrunedInvariant { name, .. }) => Site::Invariant {
            name: name.clone(),
            pruned: true,
        },
        _ => return None,
    })
}

/// Whether `verdict` holds an invariant evaluation error whose exact TLC exception class
/// (`Assert` / `Module` / `Eval`) must be classified even without `--tlc-ints`: on a pruned
/// successor, on the successor TLC's replay raised first, or the one `-continue` stops at
pub(crate) fn needs_class(verdict: &Verdict) -> bool {
    match verdict {
        Verdict::Error(EvalError::ContinuedInvariant { raised, .. }) => {
            continued_needs_class(raised)
        }
        Verdict::Error(EvalError::PrunedInvariant { .. })
        | Verdict::Error(EvalError::Invariant {
            replay: InvariantReplay::Unclassified { .. },
            ..
        }) => true,
        Verdict::Violations { found, .. } => found.all().iter().any(|f| match &f.failure {
            Failure::PrunedEvaluation { .. } => true,
            Failure::Evaluation {
                on: EvaluatedOn::Later(raised),
                ..
            } => continued_needs_class(raised),
            _ => false,
        }),
        _ => false,
    }
}

/// Whether the error `-continue` stops at needs a class the generator can tell: its own, or
/// that of the error its replay raised first
fn continued_needs_class(raised: &ContinuedRaise) -> bool {
    matches!(raised.replay, InvariantReplay::Unclassified { .. })
        || (raised.own.is_none() && raised.state.is_some())
}

/// Both integer modes report a confirmed module overflow. Only TLC mode also
/// investigates encoding limits that might hide one
fn integer_error(found: &Value) -> Result<Option<IntError>, Stop> {
    serde_json::from_value(found["integer"].clone()).map_err(|e| {
        Stop::new(
            StopKind::Generation,
            format!("invalid integer diagnostic: {e}"),
        )
    })
}

/// The class the generator's staging `found` gives the error, if it found one
fn raised_kind(found: &Value) -> Option<RaisedKind> {
    match pruned_cause(found)? {
        PrunedCause::Assert => Some(RaisedKind::Assert),
        PrunedCause::Module => Some(RaisedKind::Module),
        PrunedCause::Eval => Some(RaisedKind::Core),
    }
}

/// The class of the error evaluating invariant `name` on `state` (`{"tla", "level"}`), or
/// why the generator cannot tell it; a stop only where the generator itself failed
fn state_class(
    run: &AfterCheck,
    name: &str,
    state: &Value,
) -> Result<Result<RaisedKind, String>, Stop> {
    let (Some(tla), Some(level)) = (state.get("tla"), state.get("level").and_then(Value::as_u64))
    else {
        return Ok(Err(format!(
            "the run names the state in no form the generator reads: {state}"
        )));
    };
    let request = json!({ "state": tla, "level": level, "site": "invariant", "invariant": name });
    match evaluate(run, &request) {
        Ok(found) => Ok(raised_kind(&found).ok_or_else(|| {
            found["refused"]
                .as_str()
                .unwrap_or("the generator finds no error there")
                .to_string()
        })),
        Err(EvalFailure::Generator(stop)) => Err(stop),
        Err(EvalFailure::Failed(e)) => Ok(Err(e)),
    }
}

/// Settles what TLC's replay raised first where the run names the successor but not the
/// class; `Err(why)` where the generator cannot tell it
fn classify_replay(
    run: &AfterCheck,
    replay: &mut InvariantReplay,
) -> Result<Result<(), String>, Stop> {
    let InvariantReplay::Unclassified {
        check,
        invariant,
        state,
    } = replay
    else {
        return Ok(Ok(()));
    };
    let kind = match state_class(run, invariant, state)? {
        Ok(kind) => kind,
        Err(why) => {
            return Ok(Err(format!(
                "cannot tell which error TLC's replay raises evaluating invariant {invariant} on another successor, which decides TLC's exit code: {why}"
            )));
        }
    };
    *replay = InvariantReplay::Raised {
        check: *check,
        kind,
    };
    Ok(Ok(()))
}

/// Settles the classes the exit of the error `-continue` stops at reads. One the generator
/// cannot tell stays unknown, which `warpspec tlc -continue` refuses and `warpspec check
/// --continue`, which ranks its failures, does not read
fn classify_continued(
    run: &AfterCheck,
    name: &str,
    raised: &mut ContinuedRaise,
) -> Result<(), Stop> {
    // a failed classification leaves the replay unsettled
    let _ = classify_replay(run, &mut raised.replay)?;
    if raised.own.is_none()
        && let Some(state) = &raised.state
    {
        raised.own = state_class(run, name, state)?.ok();
    }
    Ok(())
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

/// Whether the trace `trace` ends in a successor the constraints prune
fn ends_pruned(trace: Option<&Value>) -> bool {
    trace
        .and_then(Value::as_array)
        .and_then(|steps| steps.last())
        .is_some_and(|last| last["pruned"].as_bool() == Some(true))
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
    if let Verdict::Error(EvalError::ContinuedInvariant { name, raised }) = verdict {
        if continued_needs_class(raised) {
            classify_continued(run, name, raised)?;
        }
        if let Some(why) = raised.unsettled(name) {
            return Err(Stop::new(StopKind::Runner, why));
        }
        return Ok(());
    }
    if let Verdict::Violations { found, .. } = verdict {
        for f in found.all_mut() {
            if let Failure::Evaluation {
                name,
                on: EvaluatedOn::Later(raised),
            } = &mut f.failure
            {
                if continued_needs_class(raised) {
                    classify_continued(run, name, raised)?;
                }
                continue;
            }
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
    if let Verdict::Error(EvalError::Invariant { replay, .. }) = verdict
        && let Err(why) = classify_replay(run, replay)?
    {
        return Err(Stop::new(StopKind::Generation, why));
    }
    if let Some(Site::Next { action }) =
        raised_before_deadlock_site(verdict, draft.stopped_bfs.as_ref(), tlc_ints)
    {
        if let Some((tla, level, _)) = state_and_level(draft.trace.as_ref(), None) {
            let request = json!({ "state": tla, "level": level, "site": "next" });
            match evaluate(run, &request) {
                Ok(found) => {
                    if let Some(error) = integer_error(&found)?
                        && let Some(StopTotals::Interrupted(stop)) = &mut draft.stopped_bfs
                    {
                        stop.raised = Some(EvalError::Int {
                            at: OverflowAt::Next { action },
                            error,
                        });
                    }
                }
                Err(EvalFailure::Generator(stop)) => return Err(stop),
                Err(EvalFailure::Failed(e)) => {
                    draft.notes.push(format!(
                        "--tlc-ints could not tell whether the trace ends in TLC's integer overflow: {e}"
                    ));
                }
            }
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
        // a diagnostic replay cannot invalidate an already classified module error
        Err(EvalFailure::Generator(stop)) if !tlc_ints && !needs_class(verdict) => {
            draft.notes.push(stop.message);
            return Ok(());
        }
        Err(EvalFailure::Generator(stop)) => return Err(stop),
        Err(EvalFailure::Failed(e)) => {
            if let Site::Invariant { name, pruned: true } = &site {
                return Err(unclassified(name, &e));
            }
            draft.notes.push(format!(
                "the checker could not tell whether the trace ends in TLC's integer overflow: {e}"
            ));
            return Ok(());
        }
    };
    if (tlc_ints || !matches!(site, Site::Invariant { pruned: true, .. }))
        && let Some(error) = integer_error(&found)?
    {
        // a breadth-first check reports an invariant's error on a pruned successor as on any
        // successor where the replay told its class, its trace ending in the pruned one; DFID
        // exits 76 for either
        let pruned_end = draft.mode == Mode::Exhaustive && ends_pruned(draft.trace.as_ref());
        // TLC's liveness step after the stop cleared its call stack, so no replay runs and the
        // invariant's error stands
        let cleared = matches!(
            verdict,
            Verdict::Error(
                EvalError::PrunedInvariant {
                    keep_call_stack: KeepCallStack::Cleared,
                    ..
                } | EvalError::Invariant {
                    replay: InvariantReplay::Skipped,
                    ..
                }
            )
        );
        // TLC's integer overflow is the invariant's own error, and the exit of a replay that
        // replaced its code takes its message where warpspec has no verdict for both; a
        // breadth-first or depth-first check's replay sets the exit, as a simulation has
        // none, and a pruned successor's replay raises that overflow again first, as the
        // siblings before it passed
        let replay_mode = match draft.mode {
            Mode::Exhaustive => Some(CheckMode::Bfs),
            Mode::Dfid => Some(CheckMode::Dfid),
            Mode::Simulate => None,
        };
        if let Verdict::Error(EvalError::Invariant { replay, .. }) = verdict
            && let Some(mode) = replay_mode
            && replay.exit(mode, None) != InvariantReplay::Quiet.exit(mode, None)
            && !matches!(site, Site::Invariant { pruned: true, .. })
            && !pruned_end
        {
            return Err(Stop::new(
                StopKind::Generation,
                "TLC's integer overflow evaluating an invariant on a successor, where TLC's replay of the step may raise another error, which gives TLC's exit",
            ));
        }
        let at = match site {
            Site::Next { action } => OverflowAt::Next { action },
            Site::Constraint { action } | Site::ActionConstraint { action } => {
                // constraints evaluate on a successor Next already generated, so TLC does not
                // treat the parent state as deadlocked
                draft.then_deadlocked = false;
                OverflowAt::Next { action }
            }
            Site::Invariant { name, pruned } => OverflowAt::Invariant {
                name,
                initial,
                replayed: (pruned || pruned_end) && !cleared,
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
    if let Verdict::Error(EvalError::PrunedInvariant { name, cause, .. }) = verdict {
        *cause = classified(name, &found)?;
        return Ok(());
    }
    if let Some(r) = found["refused"].as_str() {
        draft.notes.push(format!(
            "the checker could not tell whether the trace ends in TLC's integer overflow: {r}"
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
    run.startup_request(&mut request);
    // and reads the state's variables as the model read them
    if let Some(s) = &run.stored_sets {
        request["stored_sets"] = json!(s);
    }
    std::fs::write(&input, request.to_string())
        .map_err(|e| format!("write {}: {e}", input.display()))?;
    run.eval(After::Explain, &input, &out)?;
    let text = std::fs::read_to_string(&out).map_err(|e| format!("read {}: {e}", out.display()))?;
    Ok(serde_json::from_str(&text).map_err(|e| format!("the generator's answer: {e}"))?)
}
