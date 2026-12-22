//! Walk reports have no exhaustive search totals
use super::Output;
use crate::dispatch::Path;
use serde_json::{Value, json};
use warpspec_interp::{InvariantErrorAt, Simulation, Verdict};

pub(super) fn exit(verdict: &Verdict, default: u8) -> u8 {
    match verdict {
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

pub(super) fn text(output: &Output, sim: &Simulation, code: u8) {
    if output.quiet {
        return;
    }
    if let Some(r) = &output.request {
        let file = |s: &str| {
            std::path::Path::new(s)
                .file_name()
                .unwrap_or_default()
                .to_string_lossy()
                .into_owned()
        };
        println!(
            "simulating {} with {} on {}",
            file(&r.spec),
            file(&r.cfg),
            match output.path.as_ref().map(|started| &started.path) {
                Some(Path::Device(_, name)) => name.as_str(),
                Some(Path::Compiled(_) | Path::Interpreter | Path::Fallback(_)) | None => "the CPU",
            }
        );
    }
    if code == 0 {
        println!(
            "Simulation completed. No error has been found in {} behaviors of up to {} steps.",
            sim.stats.traces_completed, sim.depth
        );
    }
    let aril = if sim.aril > 0 {
        format!(" --aril {}", sim.aril)
    } else {
        String::new()
    };
    println!(
        "{} states generated; rerun with --seed {}{aril} to reproduce it.",
        sim.stats.states_generated, sim.seed
    );
}
