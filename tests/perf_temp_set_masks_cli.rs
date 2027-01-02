//! Check temporary set comparisons and the pruned trace with the installed CPU backends.

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

enum Expected {
    Pruned,
    Pass([u64; 3]),
}

fn check(folder: &Path, spec: &str, cfg: &str, expected: Expected) {
    let dir = tempfile::tempdir().unwrap();
    for (backend, storage) in harness::active_rows(
        [
            ("auto", "exact"),
            ("jit", "exact"),
            ("rustc", "exact"),
            ("jit", "compact"),
            ("jit", "spill"),
        ],
        |row| row.0,
    ) {
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.arg("check")
            .arg(folder.join(format!("{spec}.tla")))
            .arg(folder.join(format!("{cfg}.cfg")))
            .args([
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
                "--cache-dir",
            ])
            .arg(dir.path().join("cache"));
        match storage {
            "compact" => {
                cmd.args(["--compact", "262144"]);
            }
            "spill" => {
                cmd.arg("--spill")
                    .arg(dir.path().join("spill"))
                    .args(["--spill-ram", "16M"]);
            }
            _ => {}
        }
        let run = cmd.output().unwrap();
        let report: serde_json::Value = serde_json::from_slice(&run.stdout)
            .unwrap_or_else(|_| panic!("{cmd:?}: {}", String::from_utf8_lossy(&run.stderr)));
        let trace = &report["trace"];
        let failure = matches!(expected, Expected::Pruned);
        assert_eq!(
            run.status.code(),
            Some(if failure { 12 } else { 0 }),
            "{cmd:?}: {report}"
        );
        if backend != "auto" {
            assert_eq!(report["cpu_backend"], backend, "{cmd:?}");
        }
        if failure {
            assert_eq!(report["violation"]["property"], "Inv");
            let xs: Vec<_> = trace
                .as_array()
                .unwrap()
                .iter()
                .map(|s| s["vars"]["x"].as_u64().unwrap())
                .collect();
            assert_eq!(xs, [0, 1, 2, 3]);
        } else {
            assert_eq!(report["result"], "ok");
            assert!(trace.is_null());
        }
        let stats = ["stats", "compiled_bfs", "stopped_bfs"]
            .into_iter()
            .find_map(|k| report[k].as_object())
            .unwrap();
        assert_eq!(
            ["distinct", "generated", "depth"].map(|key| stats[key].as_u64().unwrap()),
            match expected {
                Expected::Pruned => [3, 4, 3],
                Expected::Pass(counts) => counts,
            },
            "{cmd:?}"
        );
    }
}

#[test]
fn cli_storage_modes_match_tlc() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("crates/ptx/fixtures");
    check(
        &fixtures,
        "TemporaryMasks",
        "TemporaryMasks",
        Expected::Pruned,
    );
}

#[test]
#[ignore = "full Paxos graphs require the examples corpus and a release build"]
fn paxos_storage_modes_match_tlc() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("corpus/examples/specifications");
    check(
        &examples.join("PaxosHowToWinATuringAward"),
        "MCPaxos",
        "MCPaxosSmall",
        Expected::Pass([185369, 1361380, 25]),
    );
    check(
        &examples.join("byzpaxos"),
        "PConProof",
        "PConProof",
        Expected::Pass([1009133, 115774725, 28]),
    );
}
