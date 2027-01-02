//! Where a report puts the counts its search closed with
use super::{Output, Path};
use serde_json::{Value, json};
use warpspec_interp::{Stats, Verdict};

/// Whether a breadth-first search ran to its end before its verdict
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Search {
    Finished,
    /// A failure stopped it, so its counts are no complete state graph's
    Stopped,
}

impl Search {
    /// How the search that found `verdict` ended
    pub(super) fn of(verdict: &Verdict) -> Self {
        match verdict {
            Verdict::Passed
            | Verdict::NoNextAction
            | Verdict::Assumption { .. }
            | Verdict::SpecError { .. }
            // a temporal formula is checked over the graph a finished search kept
            | Verdict::LivenessViolated { .. }
            | Verdict::TemporalError { .. } => Self::Finished,
            Verdict::PropertyViolated { .. }
            | Verdict::Violated { .. }
            | Verdict::InvariantError { .. }
            | Verdict::Deadlock
            | Verdict::NextError { .. }
            | Verdict::LivenessError { .. }
            | Verdict::InitError { .. }
            | Verdict::InitPropertyError { .. }
            | Verdict::InitTemporalError { .. }
            | Verdict::ActionPropertyError { .. } => Self::Stopped,
            Verdict::Continued(items) if items.iter().any(|f| f.stop_totals.is_some()) => {
                Self::Stopped
            }
            Verdict::Continued(_) => Self::Finished,
        }
    }
}

/// The totals of a search that ended, or paused at a checkpoint, as it reports them
pub(super) fn finished(s: &Stats) -> Value {
    let init = s.init.unwrap_or(warpspec_interp::InitCount {
        generated: s.generated,
        distinct: s.distinct,
    });
    let rate = |n: u64| (s.seconds > 0.).then_some(n as f64 / s.seconds);
    json!({"generated":s.generated,"distinct":s.distinct,"depth":s.depth,"queue":s.queue,
        "init":init.distinct,"init_generated":init.generated,"widest_level":s.widest_level,
        "seconds":s.seconds,"distinct_per_s":rate(s.distinct),"generated_per_s":rate(s.generated)})
}

/// The totals of a search a failure stopped, with `init` null while Init was not done
pub(super) fn at_stop(s: &Stats) -> Value {
    let mut totals = json!({"generated":s.generated,"distinct":s.distinct,"depth":s.depth,
        "queue":s.queue,"init":s.init.map(|i| i.distinct)});
    if let Some(init) = s.init {
        totals["init_generated"] = json!(init.generated);
    }
    totals
}

/// Writes the counts of the search that found `verdict` into `out`. A stopped breadth-first
/// search gives no `stats`: the interpreter's counts are TLC's closing totals, and a compiled
/// search's are its own, so they never share a field
pub(super) fn write(out: &mut Value, output: &Output, verdict: &Verdict, s: &Stats) {
    // a depth-first search reports its counts with every verdict, as TLC does
    if output.dfid.is_some() || Search::of(verdict) == Search::Finished {
        out["stats"] = finished(s);
        return;
    }
    let totals = at_stop(s);
    match output.path.as_ref().map(|p| &p.path) {
        Some(Path::Compiled(_) | Path::Device(..)) => {
            // the runner's record of the same stop, beside its index and liveness counts
            out["runner"]["stopped_bfs"] = totals.clone();
            out["compiled_bfs"] = totals;
        }
        // startup's own search is the interpreter's
        Some(Path::Interpreter | Path::Fallback(_) | Path::InitialStates(_)) | None => {
            out["stopped_bfs"] = totals;
        }
    }
}
