//! Select the primary failure only after recovery has checked every occurrence
use super::{
    Output, TraceDisplay,
    answer::{AnswerKind, VerdictOutcome},
    totals::Search,
};
use serde_json::{Value, json};
use warpspec_abi::check_order::{
    CheckMode, ContinueExitPolicy, ReportRank, later_invariant_error_exit, replay_exit,
};
use warpspec_interp::{ContinueFailure, ContinueKind as K, ContinueRaise};

fn rank(f: &ContinueFailure) -> ReportRank {
    match f.kind {
        K::Invariant(_) => ReportRank::Violation,
        K::InvariantError { .. } => ReportRank::Evaluation,
        K::NextError { .. } | K::InitError { .. } | K::InitIncomplete { .. } => {
            ReportRank::Generation
        }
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
        } => O::error(
            replay_exit(cause.raised()),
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
        K::InitError { .. } | K::InitIncomplete { .. } => ("init_evaluation", None),
        K::NextError { action, cause, .. } => (
            match cause {
                NextCause::Assert | NextCause::ConstraintAssert(_) => "assert",
                NextCause::Composed => "composed_evaluation",
                NextCause::Incomplete => "incomplete_successor",
                _ => "next_evaluation",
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
    match rank(f) {
        ReportRank::Violation => out["violation"] = json!({"property":name}),
        ReportRank::Deadlock => {}
        ReportRank::Generation if matches!(f.kind, K::NextError { .. }) => {
            out["error"] =
                json!({"kind":kind,"action":name,"invariant":null,"message":message,"hint":null})
        }
        _ => out["error"] = json!({"kind":kind,"invariant":name,"message":message,"hint":null}),
    }
    if search == Search::Stopped {
        let names: Vec<_> = items
            .iter()
            .filter_map(|v| {
                if let K::Invariant(n) = &v.kind {
                    Some(n)
                } else {
                    None
                }
            })
            .collect();
        out["invariants_before_stop"] = json!(names);
        if matches!(f.kind, K::Deadlock)
            && let Some(e) = items.iter().find(|v| matches!(v.kind, K::NextError { .. }))
            && let K::NextError { message, .. } = &e.kind
        {
            let (kind, action) = fields(e);
            out["error_before_stop"] = json!({"kind":kind,"action":action,"invariant":null,"message":message.to_string(),"hint":null});
        }
    }
    if matches!(f.kind, K::Deadlock | K::NextError { .. }) {
        out["failures_before_stop"] = list();
    } else {
        out["violations"] = list();
    }
}

pub(super) fn text(items: &[ContinueFailure], output: &Output, search: Search) {
    let status = match search {
        Search::Stopped => "stopped",
        Search::Finished => "completed",
    };
    println!(
        "Model checking {status}. Found {} kinds of error:",
        items.len()
    );
    for f in items {
        if let K::Invariant(name) = &f.kind {
            println!(
                "  Invariant {name} is violated in {} states; the shortest trace has {} states.",
                f.states, f.depth
            );
        }
        let display = output.trace_display(f.depth);
        if let Some(why) = display.omitted() {
            println!("No counterexample trace: {why}.");
        } else if display == TraceDisplay::Shown
            && let Some(t) = &f.trace
        {
            println!("{}", t.text);
        } else if let VerdictOutcome::Answered { message, .. } =
            outcome(std::slice::from_ref(f), ContinueExitPolicy::RankedPrimary)
        {
            println!("Error: {message}");
        }
    }
}
