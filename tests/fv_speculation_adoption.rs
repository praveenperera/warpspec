//! Check who may own a check, which input an answer is for, each injected fault, and the
//! report of a real stop
#[path = "support/protocol_model.rs"]
mod protocol_model;

use std::collections::BTreeSet;
use std::process::Command;

use protocol_model::{Counts, Model};
use serde_json::{Value, json};

const DIR: &str = "formal/tla/speculation-adoption";

/// A configuration, the invariant it must break and TLC's counts
struct Case(&'static str, Option<&'static str>, Counts);

const OWNERSHIP: Model = Model(DIR, "ProbeOwnership");
const OWNERSHIP_HOLDS: Case = Case(OWNERSHIP.1, None, (6091, 3531, 15));
const OWNERSHIP_FAULTS: &[Case] = &[
    Case("AdoptAfterLiveStart", Some("OneOwner"), (904, 558, 6)),
    Case("ForgiveCaughtDenial", Some("NothingLost"), (1193, 730, 6)),
    Case("ProbeCausesEffect", Some("CausedOnce"), (58, 52, 3)),
    Case("AdoptChangedInput", Some("AdoptedInput"), (928, 573, 6)),
    Case("AdoptForeignGate", Some("AdoptedGate"), (405, 278, 5)),
    Case("KeepLoserCache", Some("OwnerPublishes"), (386, 265, 5)),
];
const OWNERSHIP_REACHED: Case = Case("ReachAdoption", Some("NeverAdopted"), (387, 266, 5));

const SNAPSHOT: Model = Model(DIR, "SpeculativeSnapshotAdoption");
const SNAPSHOT_HOLDS: Case = Case(SNAPSHOT.1, None, (43_806, 26_406, 13));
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
    fn check(&self, model: &Model) {
        let Self(config, broken, counts) = *self;
        model.run(config, None, broken, counts);
    }
}

#[test]
fn the_protocols_hold() {
    OWNERSHIP_HOLDS.check(&OWNERSHIP);
    SNAPSHOT_HOLDS.check(&SNAPSHOT);
}

#[test]
fn a_probe_that_may_not_own_the_check_is_caught() {
    for case in OWNERSHIP_FAULTS {
        case.check(&OWNERSHIP);
    }
}

#[test]
fn a_pipe_opened_twice_is_caught() {
    for case in DOUBLE_READS {
        case.check(&SNAPSHOT);
    }
}

#[test]
fn an_uncompared_dependency_is_caught() {
    for case in ADOPTIONS {
        case.check(&SNAPSHOT);
    }
}

#[test]
fn a_leak_into_the_report_is_caught() {
    for case in LEAKS {
        case.check(&SNAPSHOT);
    }
}

#[test]
fn every_way_to_end_is_reached() {
    for case in REACHED {
        case.check(&SNAPSHOT);
    }
    OWNERSHIP_REACHED.check(&OWNERSHIP);
}

#[test]
fn every_configuration_has_a_case() {
    let cases: BTreeSet<String> = [&OWNERSHIP_HOLDS, &OWNERSHIP_REACHED, &SNAPSHOT_HOLDS]
        .into_iter()
        .chain(
            [OWNERSHIP_FAULTS, DOUBLE_READS, ADOPTIONS, LEAKS, REACHED]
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
