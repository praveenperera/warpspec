//! Walk reports have no exhaustive search totals
use serde_json::{Value, json};
use warpspec_interp::{InvariantErrorAt, NextCause, Simulation, Trace, Verdict};

/// The exit of a simulation that ended with `verdict`. An error met printing the trace replaces
/// it, since it leaves the simulator
pub(super) fn exit(verdict: &Verdict, trace: Option<&Trace>, default: u8) -> u8 {
    if trace.and_then(Trace::unshown).is_some() {
        return 255;
    }
    match verdict {
        Verdict::NextError {
            cause: NextCause::Incomplete,
            ..
        } => default,
        Verdict::NextError { .. }
        | Verdict::InitError { .. }
        | Verdict::InvariantError {
            at: InvariantErrorAt::Initial(_),
            ..
        } => 255,
        Verdict::ActionPropertyError { .. } => 13,
        Verdict::InvariantError {
            at: InvariantErrorAt::Successor(_),
            ..
        } => 76,
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::NoNextAction
        | Verdict::Assumption { .. }
        | Verdict::SpecError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::Continued(_) => default,
    }
}

pub(super) fn attach(out: &mut Value, sim: &Simulation) {
    let s = &sim.stats;
    let mut fields = json!({"seed":sim.seed,"traces":sim.traces,"depth":sim.depth,
        "traces_completed":s.traces_completed,"states_generated":s.states_generated,"temporal_checks":s.temporal_checks,
        "max_depth_reached":s.max_depth_reached,"mean_depth":s.mean_depth,"failing_trace":s.failing_trace,
        "seconds":s.seconds,"states_per_s":s.states_per_s});
    if let Some((generated, kept)) = s.initial {
        fields["init"] = json!(kept);
        fields["init_generated"] = json!(generated);
    }
    out["simulation"] = fields;
    out["timings"]["search_s"] = json!(s.seconds);
}
