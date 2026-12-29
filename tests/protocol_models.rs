//! Check bounded search protocols and the first failure of each injected fault
#[path = "support/capped.rs"]
mod capped;

use std::process::Command;

use serde::Deserialize;

#[derive(Deserialize)]
#[serde(tag = "result", rename_all = "lowercase")]
enum Report {
    Ok {
        cpu_backend: String,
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

struct Model(&'static str, &'static str);

impl Model {
    fn check(&self, config: &str, expected: Option<&str>, counts: (u64, u64, usize)) {
        let Self(dir, model) = self;
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(dir)
            .args([
                "check",
                &format!("{model}.tla"),
                &format!("{config}.cfg"),
                "--cpu",
                "--cpu-backend",
                "interp",
                "--json",
            ])
            .output()
            .unwrap();
        assert_eq!(
            output.status.code(),
            Some(if expected.is_some() { 12 } else { 0 }),
            "{config}: {output:?}"
        );
        let report = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|e| panic!("{config}: {e}: {output:?}"));
        let (stats, actual) = match report {
            Report::Ok { stats, cpu_backend } => {
                assert_eq!(cpu_backend, "interp");
                (stats, None)
            }
            Report::Violation {
                stopped_bfs,
                violation,
                trace,
            } => {
                assert_eq!(trace.len(), stopped_bfs.depth, "{config}");
                (stopped_bfs, Some(violation.property))
            }
        };
        assert_eq!(actual.as_deref(), expected, "{config}");
        assert_eq!(
            (stats.generated, stats.distinct, stats.depth),
            counts,
            "{config}"
        );
    }

    fn baseline(&self, counts: (u64, u64, usize)) {
        self.check(self.1, None, counts);
    }

    fn fault(&self, config: &str, invariant: &str, depth: usize) {
        // these faults follow a single path, so every generated state extends the trace
        self.check(config, Some(invariant), (depth as u64, depth as u64, depth));
    }
}

const PARALLEL: &str = "formal/tla/parallel-search";
const GPU: Model = Model(PARALLEL, "GpuBfsPauseRefill");

#[test]
fn search_protocols() {
    let ordered = Model(PARALLEL, "CpuParallelOrderedSearch");
    ordered.baseline((1101, 965, 19));
    ordered.fault("UnorderedFirstFailBefore", "FirstFailureExactness", 5);
    ordered.fault("UnorderedDuplicate", "ThreadCountIndependence", 5);

    let publish = Model(PARALLEL, "CpuFingerprintPublish");
    publish.baseline((526, 308, 16));
    publish.fault("SkipPublicationWait", "UniqueDiscovery", 9);

    GPU.fault(
        "ClearFailureOnRefill",
        "FailureNotMaskedByPauseOrOverflow",
        30,
    );
    GPU.fault("AcceptLostFrontier", "NoSilentDropOnOverflow", 30);

    let ranked = Model("formal/ranked-bfs/tla", "RankedLayerBfs");
    ranked.baseline((241, 210, 13));
    ranked.fault("SkipRankCheckBeforeDiscard", "ExactCountsMatchGlobal", 4);
    ranked.fault("SkipSymCanonRankCheck", "ExactCountsMatchGlobal", 3);
    ranked.fault("LeakVerdictOnRankFault", "FailClosedOnRankFault", 4);
    ranked.fault("PruneBeforeInvariantCheck", "PrunedInvariantChecked", 7);
    ranked.fault(
        "DropParentStreamWithoutFailClosed",
        "ValidTraceOrFailClosed",
        11,
    );
}

#[test]
fn gpu_pause_refill() {
    let out = capped::limited(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(PARALLEL)
        .args([
            "check",
            "GpuBfsPauseRefill.tla",
            "GpuBfsPauseRefill.cfg",
            "--cpu",
            "--threads",
            "1",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let Report::Ok { stats, cpu_backend } = serde_json::from_slice(&out.stdout).unwrap() else {
        panic!("{out:?}")
    };
    assert!(
        matches!(cpu_backend.as_str(), "interp" | "jit"),
        "{cpu_backend}"
    );
    assert_eq!(
        (stats.generated, stats.distinct, stats.depth),
        (8340, 6268, 86)
    );
}
#[test]
fn gpu_protocols() {
    let dir = "formal/tla/gpu-protocols";
    let symmetry = Model(dir, "GpuSymmetryRetry");
    symmetry.baseline((67, 49, 15));
    symmetry.fault("FirstArrivingWinner", "SerialOrder", 6);
    symmetry.check(
        "ClearInsertionsKeepPositions",
        Some("UniqueInsertion"),
        (12, 12, 9),
    );
    symmetry.check(
        "AdvanceOffsetByLastRetryOnly",
        Some("SerialOrder"),
        (23, 20, 14),
    );

    let metal = Model(dir, "MetalSplitFpPublish");
    metal.baseline((313, 152, 25));
    metal.fault("MatchHighWordOnly", "NoFalseDuplicate", 4);
    metal.fault("AdvancePastUnpublishedLow", "UniqueWinner", 7);
    metal.check("DropLowBitOnRehash", Some("Preserved"), (298, 141, 21));

    let replay = Model(dir, "GpuFailureReplay");
    replay.baseline((51, 31, 13));
    replay.fault("PublishMinCodeAsFirst", "FirstFailure", 5);
    replay.fault("AcceptDeadlockAfterLostCandidate", "CompleteEvidence", 5);
    replay.fault("ReconstructBySlotOnly", "ValidPath", 10);
}

#[test]
fn gpu_init_evidence_fallback() {
    let model = Model("formal/tla/gpu-init-fallback", "GpuInitEvidenceFallback");
    model.baseline((62, 48, 5));
    model.fault("BlockFallback", "Dispatch", 3);
    model.fault("KeptAsGenerated", "Counts", 5);
    model.fault("MinimumCode", "FirstFailure", 4);
}

#[test]
fn spill_and_speculative_cancellation() {
    const DIR: &str = "formal/tla/cpu-spill-cancel";
    let spill = Model(DIR, "CpuSpillAdmission");
    spill.baseline((173, 96, 13));
    spill.check("ClearBeforePublish", Some("Retained"), (28, 17, 5));
    spill.check("IgnoreFlushError", Some("FailClosed"), (270, 137, 15));

    let probe = Model(DIR, "Tier0SpeculativeGate");
    probe.baseline((134, 78, 8));
    probe.check("ReuseSkippedEffect", Some("CleanReuse"), (62, 40, 5));
    probe.check("LeakProbePrint", Some("Private"), (2, 2, 2));
}

#[test]
fn stopped_reports_and_dfid_ordering() {
    const DIR: &str = "formal/tla/report-dfid";
    let report = Model(DIR, "ReportStopFinalization");
    report.baseline((84, 65, 6));
    report.fault("LeakFinalizerAnswer", "StopEvidence", 6);
    report.fault("DropStartupPrints", "StartupPreserved", 5);

    let dfid = Model(DIR, "DfidOrdering");
    dfid.baseline((245, 220, 36));
    dfid.fault("AcceptTruncatedFrontier", "Exhaustion", 8);
    dfid.fault("DeeperFailureFirst", "ShallowestFirst", 14);
}

#[test]
fn queued_gpu_batches() {
    let batches = Model("formal/tla/queued-gpu-batches", "QueuedGpuBatches");
    batches.baseline((136, 87, 11));
    batches.check("MissedStop", Some("Frozen"), (16, 15, 3));
    batches.check("ReallocBeforeWritesComplete", Some("Drained"), (17, 16, 3));
    batches.check(
        "WrongFrontierAfterOddLevels",
        Some("ResumeFrontier"),
        (63, 46, 6),
    );
    batches.check("SumCumulativeSnapshots", Some("CountedOnce"), (24, 17, 10));
}

#[test]
fn compact_set_publish() {
    let set = Model("formal/tla/compact-set-publish", "CompactSetPublish");
    set.baseline((88, 54, 15));
    set.fault("CheckInvariantBeforeFilter", "AfterFilter", 2);
    set.check("EarlyReadBeforeComplete", Some("Published"), (31, 23, 10));
    set.check(
        "StaleKeyAfterAbandonedExpand",
        Some("ExactlyOnce"),
        (53, 38, 9),
    );
}

#[test]
fn worker_cancel() {
    let workers = Model("formal/tla/worker-cancel", "WorkerCancel");
    workers.baseline((221, 137, 6));
    workers.check(
        "CommitBeyondSerialFailure",
        Some("SerialPrefix"),
        (195, 130, 6),
    );
    workers.check(
        "IgnoreCapacityExhaustion",
        Some("FailClosed"),
        (184, 119, 6),
    );
}
