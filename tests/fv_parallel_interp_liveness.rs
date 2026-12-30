//! Check the interpreter's worker protocol, its shared temporal graph and its choice of
//! failure and lasso, with the invariant each injected fault breaks first
use std::process::Command;

use serde::Deserialize;

const DIR: &str = "formal/tla/parallel-interp-liveness";

#[derive(Deserialize)]
#[serde(tag = "result", rename_all = "lowercase")]
enum Report {
    Ok {
        cpu_backend: String,
        workers_ran: u32,
        stats: Stats,
    },
    Violation {
        stopped_bfs: Stats,
        violation: Violation,
        trace: Vec<serde_json::Value>,
    },
}

#[derive(Deserialize)]
struct Violation {
    property: String,
}

#[derive(Deserialize)]
struct Stats {
    generated: u64,
    distinct: u64,
    depth: usize,
}

impl Stats {
    fn counts(&self) -> Counts {
        (self.generated, self.distinct, self.depth)
    }
}

/// TLC's generated states, distinct states and depth
type Counts = (u64, u64, usize);

struct Model(&'static str);

impl Model {
    fn run(&self, config: &str, workers: u32, code: i32) -> Report {
        let Self(model) = self;
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(DIR)
            .args([
                "check",
                &format!("{model}.tla"),
                &format!("{config}.cfg"),
                "--cpu",
                "--cpu-backend",
                "interp",
                "--threads",
                &workers.to_string(),
                "--json",
            ])
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(code), "{config}: {output:?}");
        serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|e| panic!("{config}: {e}: {output:?}"))
    }

    fn baseline(&self, workers: u32, expected: Counts) {
        let Report::Ok {
            cpu_backend,
            workers_ran,
            stats,
        } = self.run(self.0, workers, 0)
        else {
            panic!("{} reports a violation", self.0)
        };
        assert_eq!((cpu_backend.as_str(), workers_ran), ("interp", workers));
        assert_eq!(stats.counts(), expected, "{} on {workers}", self.0);
    }

    fn fault(&self, config: &str, invariant: &str, expected: Counts) {
        let Report::Violation {
            stopped_bfs,
            violation,
            trace,
        } = self.run(config, 1, 12)
        else {
            panic!("{config} passes")
        };
        assert_eq!(violation.property, invariant, "{config}");
        assert_eq!(stopped_bfs.counts(), expected, "{config}");
        assert_eq!(trace.len(), stopped_bfs.depth, "{config}");
    }
}

const WITNESS: Model = Model("SharedTableauWitness");

#[test]
fn witness_model_passes_on_one_worker() {
    WITNESS.baseline(1, (55_032, 25_094, 37));
}

#[test]
fn witness_model_passes_on_four_workers() {
    WITNESS.baseline(4, (55_032, 25_094, 37));
}

#[test]
fn witness_faults_break_their_invariants() {
    WITNESS.fault(
        "EarlyWorkerStopMissesEarlierError",
        "FirstErrorExact",
        (239, 152, 9),
    );
    WITNESS.fault(
        "NonDeterministicWitnessTieBreak",
        "WitnessExact",
        (567, 401, 24),
    );
    WITNESS.fault(
        "NonDeterministicErrorTieBreak",
        "FirstErrorExact",
        (529, 366, 19),
    );
    WITNESS.fault("HandBackAfterCommit", "CountExact", (172, 118, 31));
    WITNESS.fault(
        "DeferredCheckOnLaterDuplicate",
        "FirstErrorExact",
        (345, 215, 34),
    );
}

const LIVENESS: Model = Model("ParallelInterpLiveness");

#[test]
fn liveness_model_passes_on_one_worker() {
    LIVENESS.baseline(1, (11_728, 6_658, 39));
}

#[test]
fn liveness_model_passes_on_four_workers() {
    LIVENESS.baseline(4, (11_728, 6_658, 39));
}

#[test]
fn liveness_faults_break_their_invariants() {
    LIVENESS.fault("LostFrontierHandoff", "NoLostFrontier", (51, 44, 4));
    LIVENESS.fault("RacyTableauEdgeDrop", "NoLostTransition", (512, 369, 22));
    LIVENESS.fault(
        "RacyTableauEdgeDropVerdict",
        "VerdictExact",
        (1_470, 1_102, 38),
    );
    LIVENESS.fault("UnfairCycleAccepted", "VerdictExact", (721, 542, 35));
    LIVENESS.fault("FairCycleMissed", "VerdictExact", (272, 205, 35));
    LIVENESS.fault("SkipRevisit", "PairsClosed", (240, 176, 30));
}
