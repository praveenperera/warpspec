//! Check the snapshot adoption protocol, each injected fault, and the report of a real stop
use std::collections::BTreeSet;
use std::process::Command;

use serde::Deserialize;
use serde_json::{Value, json};

const DIR: &str = "formal/tla/speculation-adoption";
const MODEL: &str = "SpeculativeSnapshotAdoption";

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
        trace: Vec<Value>,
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

/// A configuration, the invariant it must break and TLC's generated states, distinct states
/// and depth
struct Case(&'static str, Option<&'static str>, (u64, u64, usize));

const BASELINE: Case = Case(MODEL, None, (43_806, 26_406, 13));
const DOUBLE_READS: &[Case] = &[
    Case(
        "DoubleReadNonRereadable",
        Some("PipeOpenedOnce"),
        (247, 205, 3),
    ),
    Case("DoubleReadProbe", Some("PipeOpenedOnce"), (512, 410, 4)),
    Case("DoubleReadInterner", Some("PipeOpenedOnce"), (961, 801, 5)),
    Case("DoubleReadHook", Some("PipeOpenedOnce"), (9436, 6133, 8)),
];
const ADOPTIONS: &[Case] = &[
    Case(
        "AdoptAcrossMissingDep",
        Some("AdoptedInputMatches"),
        (479, 374, 4),
    ),
    Case(
        "AdoptAcrossPossible",
        Some("AdoptedInputMatches"),
        (513, 408, 4),
    ),
    Case(
        "AdoptAcrossTlcTrace",
        Some("AdoptedInputMatches"),
        (513, 408, 4),
    ),
    Case(
        "AdoptAcrossOverride",
        Some("AdoptedInputMatches"),
        (513, 408, 4),
    ),
];
const LEAKS: &[Case] = &[
    Case(
        "SilentEmptyInterner",
        Some("InternerComplete"),
        (23_416, 17_155, 10),
    ),
    Case(
        "LeakSpeculativeEffect",
        Some("SpeculativeEffectsPrivate"),
        (27_600, 18_172, 11),
    ),
    Case(
        "LeakPartialAnswerOnStop",
        Some("StopCarriesNoAnswer"),
        (390, 294, 4),
    ),
];
/// Paths the invariants would otherwise hold without
const REACHED: &[Case] = &[
    Case("ReachWarmAnswer", Some("NoWarmAnswer"), (383, 293, 4)),
    Case(
        "ReachProbeAnswer",
        Some("NoProbeAnswer"),
        (18_481, 12_496, 10),
    ),
    Case(
        "ReachPipeAnswer",
        Some("NoPipeAnswer"),
        (25_714, 17_179, 10),
    ),
    Case(
        "ReachStopAfterAdoption",
        Some("NoStopAfterAdoption"),
        (18_488, 12_497, 10),
    ),
];

impl Case {
    fn check(&self) {
        let Self(config, expected, counts) = self;
        let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .current_dir(DIR)
            .args([
                "check",
                &format!("{MODEL}.tla"),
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
        let (stats, broken) = match report {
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
        assert_eq!(broken.as_deref(), *expected, "{config}");
        assert_eq!(
            (stats.generated, stats.distinct, stats.depth),
            *counts,
            "{config}"
        );
    }
}

#[test]
fn the_protocol_holds() {
    BASELINE.check();
}

#[test]
fn a_pipe_opened_twice_is_caught() {
    DOUBLE_READS.iter().for_each(Case::check);
}

#[test]
fn an_uncompared_dependency_is_caught() {
    ADOPTIONS.iter().for_each(Case::check);
}

#[test]
fn a_leak_into_the_report_is_caught() {
    LEAKS.iter().for_each(Case::check);
}

#[test]
fn every_way_to_end_is_reached() {
    REACHED.iter().for_each(Case::check);
}

#[test]
fn every_configuration_has_a_case() {
    let cases: BTreeSet<String> = [&BASELINE]
        .into_iter()
        .chain(
            [DOUBLE_READS, ADOPTIONS, LEAKS, REACHED]
                .into_iter()
                .flatten(),
        )
        .map(|Case(config, ..)| format!("{config}.cfg"))
        .collect();
    let files: BTreeSet<String> = std::fs::read_dir(DIR)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .filter(|name| name.ends_with(".cfg"))
        .collect();
    assert_eq!(files, cases);
}

/// The model keeps startup's prints and a full table's own, and no part of an answer
#[test]
fn a_full_table_reports_what_the_model_allows() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("Full.tla"),
        r#"---- MODULE Full ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME PrintT("startup")
Init == x = 0
Next == /\ x < 100000 /\ x' = x + 1
        /\ x # 0 \/ PrintT("search")
====
"#,
    )
    .unwrap();
    std::fs::write(dir.path().join("Full.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir.path())
        .args(["check", "Full.tla", "--cpu", "--cpu-backend", "interp"])
        .args(["--slots", "16", "--no-cache", "--json"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["result"], "stopped", "{report}");
    assert_eq!(report["error"]["kind"], "capacity", "{report}");
    assert_eq!(
        report["prints"],
        json!(["\"startup\"", "\"search\""]),
        "{report}"
    );
    for answer in [
        "stats",
        "stopped_bfs",
        "compiled_bfs",
        "simulation",
        "violation",
        "trace",
        "lasso_trace",
        "cache",
        "checkpoint",
        "runner",
    ] {
        assert!(report[answer].is_null(), "{answer}: {report}");
    }
}
