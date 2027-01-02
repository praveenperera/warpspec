//! Select the primary failure only after recovery has checked every occurrence
use super::{
    Output, TraceDisplay,
    answer::{AnswerKind, VerdictOutcome},
    totals::Search,
};
use serde_json::{Value, json};
use warpspec_abi::check_order::{
    CheckMode, ContinueExitPolicy, DoNextError, ReportRank, later_invariant_error_exit, replay_exit,
};
use warpspec_interp::{ContinueFailure, ContinueKind as K, ContinueRaise};

fn rank(f: &ContinueFailure) -> ReportRank {
    match f.kind {
        K::Invariant(_) => ReportRank::Violation,
        K::InvariantError { .. } => ReportRank::Evaluation,
        K::NextError { .. }
        | K::InitError { .. }
        | K::InitUnrepeated { .. }
        | K::InitIncomplete { .. } => ReportRank::Generation,
        K::Deadlock => ReportRank::Deadlock,
    }
}

pub(super) fn primary(items: &[ContinueFailure]) -> Option<&ContinueFailure> {
    items.iter().rev().max_by_key(|f| rank(f))
}

pub(super) fn outcome(items: &[ContinueFailure], policy: ContinueExitPolicy) -> VerdictOutcome {
    use VerdictOutcome as O;
    let Some(f) = primary(items) else {
        return O::Stopped("missing continued failure".into());
    };
    match &f.kind {
        K::Invariant(name) => O::answered(
            match policy {
                ContinueExitPolicy::TlcLastRaise => 0,
                ContinueExitPolicy::RankedPrimary => 12,
            },
            AnswerKind::Violation,
            format!("Invariant {name} is violated."),
        ),
        K::Deadlock => O::answered(11, AnswerKind::Deadlock, "Deadlock reached."),
        K::InitError { message, .. } => {
            O::error(Some(75), format!("Evaluating Init failed: {message}"))
        }
        K::InitUnrepeated { message } => {
            O::error(Some(255), format!("Evaluating Init failed: {message}"))
        }
        K::InitIncomplete { message } => O::error(Some(255), message.clone()),
        K::InvariantError { name, at, message } => O::error(
            match *at {
                ContinueRaise::Initial(_) => Some(75),
                ContinueRaise::Kept { own, replay } => {
                    later_invariant_error_exit(CheckMode::Continue, Some(own), replay)
                }
                ContinueRaise::Pruned(raised) => replay_exit(raised),
            },
            format!("Evaluating invariant {name} failed: {message}"),
        ),
        K::NextError {
            cause,
            action,
            message,
            keep_call_stack,
        } => O::error(
            DoNextError::Next.step_exit(CheckMode::Continue, *keep_call_stack, cause.raised()),
            format!(
                "Evaluating action {} failed: {message}",
                action.as_deref().unwrap_or("Next")
            ),
        ),
    }
}

fn fields(f: &ContinueFailure) -> (&'static str, Option<&str>) {
    use warpspec_interp::NextCause;
    match &f.kind {
        K::Invariant(name) => ("invariant", Some(name)),
        K::InvariantError { name, .. } => ("evaluation", Some(name)),
        K::InitError { .. } | K::InitUnrepeated { .. } | K::InitIncomplete { .. } => {
            ("init_evaluation", None)
        }
        K::NextError { action, cause, .. } => (
            match cause {
                NextCause::Assert | NextCause::ConstraintAssert(_) => "assert",
                NextCause::Composed => "composed_evaluation",
                NextCause::Incomplete => "incomplete_successor",
                NextCause::Eval
                | NextCause::Module
                | NextCause::Overflow
                | NextCause::ConstraintNotBoolean(_)
                | NextCause::ConstraintEval(_)
                | NextCause::ConstraintModule(_)
                | NextCause::ConstraintOverflow(_) => "next_evaluation",
            },
            action.as_deref(),
        ),
        K::Deadlock => ("deadlock", None),
    }
}

pub(super) fn json(
    out: &mut Value,
    items: &[ContinueFailure],
    output: &Output,
    message: &str,
    search: Search,
) {
    let trace = |f: &ContinueFailure| {
        f.trace
            .as_ref()
            .filter(|_| output.trace_display(f.depth) == TraceDisplay::Shown)
            .map(|t| &t.json["trace"])
            .cloned()
            .unwrap_or_default()
    };
    let list = || {
        let entries = items.iter().map(|f| {
            let (kind, name) = fields(f);
            let states = if f.depth == 0 { 0 } else { f.states };
            let error = output.trace_display(f.depth).omitted();
            json!({
                "kind":kind, "name":name, "states":states, "depth":f.depth,
                "trace":trace(f), "trace_error":error
            })
        });
        Value::Array(entries.collect())
    };
    let Some(f) = primary(items) else {
        out["violations"] = list();
        return;
    };
    out["trace"] = trace(f);
    let (kind, name) = fields(f);
    match &f.kind {
        K::Invariant(_) => out["violation"] = json!({"property":name}),
        K::Deadlock => {}
        K::NextError { .. } => out["error"] = next_error(kind, name, message),
        K::InvariantError { .. }
        | K::InitError { .. }
        | K::InitUnrepeated { .. }
        | K::InitIncomplete { .. } => {
            out["error"] = json!({"kind":kind,"invariant":name,"message":message,"hint":null});
        }
    }
    if search == Search::Stopped {
        let names = items.iter().filter_map(|v| match &v.kind {
            K::Invariant(name) => Some(name),
            K::InvariantError { .. }
            | K::NextError { .. }
            | K::InitError { .. }
            | K::InitUnrepeated { .. }
            | K::InitIncomplete { .. }
            | K::Deadlock => None,
        });
        out["invariants_before_stop"] = json!(names.collect::<Vec<_>>());
    }
    match &f.kind {
        // a deadlock outranks the step error it follows, which the report keeps beside it
        K::Deadlock => {
            if search == Search::Stopped
                && let Some((before, message)) = items.iter().find_map(step_error)
            {
                let (kind, action) = fields(before);
                out["error_before_stop"] = next_error(kind, action, &message);
            }
            out["failures_before_stop"] = list();
        }
        K::NextError { .. } => out["failures_before_stop"] = list(),
        K::Invariant(_)
        | K::InvariantError { .. }
        | K::InitError { .. }
        | K::InitUnrepeated { .. }
        | K::InitIncomplete { .. } => out["violations"] = list(),
    }
}

fn next_error(kind: &str, action: Option<&str>, message: &str) -> Value {
    json!({"kind":kind,"action":action,"invariant":null,"message":message,"hint":null})
}

/// `f` with its message where a step raised it
fn step_error(f: &ContinueFailure) -> Option<(&ContinueFailure, String)> {
    match &f.kind {
        K::NextError { message, .. } => Some((f, message.to_string())),
        K::Invariant(_)
        | K::InvariantError { .. }
        | K::InitError { .. }
        | K::InitUnrepeated { .. }
        | K::InitIncomplete { .. }
        | K::Deadlock => None,
    }
}

/// What a failure says on its own, none where its exit is not known
pub(super) fn message(f: &ContinueFailure, policy: ContinueExitPolicy) -> Option<String> {
    match outcome(std::slice::from_ref(f), policy) {
        VerdictOutcome::Answered { message, .. } => Some(message),
        VerdictOutcome::Stopped(_) => None,
    }
}
