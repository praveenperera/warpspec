//! Check the interpreter's worker protocol, its shared temporal graph, its choice of failure
//! and lasso, its resolved checks and its closure reclaim, with the invariant each injected
//! fault breaks first
#[path = "support/protocol_model.rs"]
mod protocol_model;

use protocol_model::{Counts, Model};

const DIR: &str = "formal/tla/parallel-interp-liveness";

impl Model {
    /// How many of `workers` took part in a run that passes
    fn baseline(&self, workers: u32, expected: Counts) -> u32 {
        self.run(self.1, Some(workers), None, expected)
            .expect("a passing run reports its workers")
    }

    /// A run that passes on four workers, in levels wide enough that two or more must share one
    fn shared(&self, expected: Counts) {
        let ran = self.baseline(4, expected);
        assert!(ran > 1, "{}: one worker of 4 took part", self.1);
    }

    fn fault(&self, config: &str, invariant: &str, expected: Counts) {
        self.run(config, Some(1), Some(invariant), expected);
    }
}

const WITNESS: Model = Model(DIR, "SharedTableauWitness");

#[test]
fn witness_model_passes_on_one_worker() {
    WITNESS.baseline(1, (55_032, 25_094, 37));
}

#[test]
fn witness_model_passes_on_four_workers() {
    WITNESS.shared((55_032, 25_094, 37));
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

const LIVENESS: Model = Model(DIR, "ParallelInterpLiveness");

#[test]
fn liveness_model_passes_on_one_worker() {
    LIVENESS.baseline(1, (11_728, 6_658, 39));
}

#[test]
fn liveness_model_passes_on_four_workers() {
    LIVENESS.shared((11_728, 6_658, 39));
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

const PLAN: Model = Model(DIR, "WorkerPlan");

/// The model's widest level is small enough for one of the four workers to finish it before
/// another wakes, so how many took part is open
#[test]
fn plan_model_passes_on_one_and_four_workers() {
    for workers in [1, 4] {
        PLAN.baseline(workers, (1_224, 648, 7));
    }
}

#[test]
fn plan_faults_break_their_invariants() {
    PLAN.fault("RawScheduleIndex", "NamesExact", (1_153, 613, 7));
    PLAN.fault("FirstWorkerWins", "NamesExact", (1_190, 668, 7));
    PLAN.fault("ResolveInWorker", "StartupOnce", (146, 146, 3));
    PLAN.fault("FallbackAfterWork", "FallbackClean", (723, 651, 5));
}

const RECLAIM: Model = Model(DIR, "WorkerClosureReclaim");

#[test]
fn reclaim_model_passes_on_one_and_four_workers() {
    let counts = (11_109, 5_497, 22);
    RECLAIM.baseline(1, counts);
    RECLAIM.shared(counts);
}

#[test]
fn reclaim_faults_break_their_invariants() {
    RECLAIM.fault("UnrootedReader", "ReaderRooted", (70, 51, 8));
    RECLAIM.fault("ForgetPropertyCaptures", "CapturesRooted", (103, 71, 9));
    RECLAIM.fault("ForgetMemo", "MemoRooted", (104, 72, 9));
    RECLAIM.fault("CollectInsideParent", "SuccessorsRooted", (6, 6, 4));
    RECLAIM.fault("WrongValueInResult", "ResultsExact", (16, 16, 5));
    RECLAIM.fault("HandleInResult", "ResultsDetached", (103, 71, 9));
    RECLAIM.fault("ReaderNeverCollects", "Bounded", (400, 224, 13));
    RECLAIM.fault("ScanForEmptySlots", "PaidScan", (343, 227, 12));
}
