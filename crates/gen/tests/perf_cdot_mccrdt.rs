//! Counts and traces for pure action composition, with TLC's cdot property enabled.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use serde_json::Value;

fn cli() -> &'static Path {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let build = Command::new(env!("CARGO"))
            .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .args([
                "build",
                "--locked",
                "--bin",
                "warpspec",
                "--message-format=json",
            ])
            .output()
            .expect("build CLI");
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        String::from_utf8(build.stdout)
            .unwrap()
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .find_map(|msg| msg["executable"].as_str().map(PathBuf::from))
            .expect("warpspec executable")
    })
}

fn check(body: &str, cfg: &str, exit: i32, counts: (u64, u64, u64), trace: &[i64]) {
    check_with(body, cfg, exit, counts, trace, &[]);
}

fn check_with(
    body: &str,
    cfg: &str,
    exit: i32,
    counts: (u64, u64, u64),
    trace: &[i64],
    options: &[&str],
) {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("Composition.tla"),
        format!("---- MODULE Composition ----\nEXTENDS Integers, TLC\n{body}\n====\n"),
    )
    .unwrap();
    let deadlock = if cfg.contains("CHECK_DEADLOCK") {
        ""
    } else {
        "CHECK_DEADLOCK FALSE\n"
    };
    fs::write(
        root.join("Composition.cfg"),
        format!("INIT Init\nNEXT Next\n{deadlock}{cfg}\n"),
    )
    .unwrap();
    for backend in ["interp", "jit", "rustc", "auto"] {
        for storage in [
            &[][..],
            &["--compact", "64"],
            &["--spill", "spill", "--spill-ram", "0"],
        ] {
            if backend == "interp" && !storage.is_empty() {
                continue;
            }
            let out = Command::new(cli())
                .current_dir(root)
                .args([
                    "check",
                    "Composition.tla",
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    "1",
                    "--json",
                ])
                .args(storage)
                .args(options)
                .env("WARPSPEC_NO_GPU", "1")
                .output()
                .unwrap();
            let v: Value =
                serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
            let at = format!("{body}\n{backend} {storage:?}: {v}");
            assert_eq!(out.status.code(), Some(exit), "{at}");
            assert_eq!(v["exit_code"], exit, "{at}");
            if backend != "auto" {
                assert_eq!(v["cpu_backend"], backend, "{at}");
            }
            let stats = [&v["stopped_bfs"], &v["runner"]["stopped_bfs"], &v["stats"]]
                .into_iter()
                .find(|s| s.is_object())
                .unwrap_or_else(|| panic!("{at}"));
            assert_eq!(stats["generated"], counts.0, "{at}");
            assert_eq!(stats["distinct"], counts.1, "{at}");
            assert_eq!(stats["depth"], counts.2, "{at}");
            if options.contains(&"--continue") {
                assert_eq!(v["violations"].as_array().unwrap().len(), 1, "{at}");
                assert_eq!(v["violations"][0]["name"], "Inv", "{at}");
                assert_eq!(v["violations"][0]["states"], 1, "{at}");
            }
            if exit == 0 {
                assert_eq!(v["result"], "ok", "{at}");
            } else {
                let got: Vec<_> = v["trace"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|s| s["vars"]["x"].as_i64().unwrap())
                    .collect();
                assert_eq!(got, trace, "{at}");
                match exit {
                    12 => assert_eq!(v["violation"]["property"], "Inv", "{at}"),
                    14 => assert_eq!(v["error"]["kind"], "assert", "{at}"),
                    255 => assert_eq!(v["error"]["kind"], "composed_evaluation", "{at}"),
                    75 => assert_eq!(v["result"], "error", "{at}"),
                    _ => panic!("{at}"),
                }
            }
        }
    }
}

#[test]
fn intermediate_states_count_without_becoming_successors() {
    let body = r"VARIABLE x
Init == x = 0
A == x < 3 /\ x' = x + 1
B == x' = x + 1
Next == A \cdot B
Even == x % 2 = 0
Inv == x < 4";
    check(body, "INVARIANT Even", 0, (5, 3, 3), &[]);
    check(body, "INVARIANT Even Inv", 12, (5, 3, 3), &[0, 2, 4]);
    check_with(
        &body.replace("Inv == x < 4", "Inv == x # 2"),
        "INVARIANT Even Inv",
        12,
        (5, 3, 3),
        &[0, 2],
        &["--continue"],
    );
}

#[test]
fn only_an_intermediate_prevents_deadlock() {
    check(
        r"VARIABLE x
Init == x = 0
A == x' = 1
B == x < 0 /\ UNCHANGED x
Next == A \cdot B",
        "CHECK_DEADLOCK TRUE",
        0,
        (2, 1, 1),
        &[],
    );
}

#[test]
fn nested_walks_only_count_outer_intermediates() {
    for next in [r"(A \cdot B) \cdot C", r"A \cdot (B \cdot C)"] {
        let body = format!(
            r"VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x' = x + 2
C == x' = x * 2
Next == {next}
Inv == x \in {{0,6}}"
        );
        check(&body, "INVARIANT Inv", 0, (3, 2, 2), &[]);
    }
}

#[test]
fn duplicate_paths_and_quantified_choices() {
    check(
        r"VARIABLE x
Init == x = 0
A == x' \in {1,2} \/ x' = 1
B == \E i \in 1..2 : x' = x + i
Next == x = 0 /\ (A \cdot B)
Inv == x = 0 \/ x \in 2..4",
        "INVARIANT Inv",
        0,
        (10, 4, 2),
        &[],
    );
}

#[test]
fn increment_and_reduce() {
    check(
        r"VARIABLES x, y
Init == x = 0 /\ y = 0
Inc(i) == x' = x + i /\ UNCHANGED y
Reduce == UNCHANGED x /\ y' = x % 2
Next == x < 3 /\ (\E i \in 1..2 : Inc(i) \cdot Reduce)
Inv == y = x % 2",
        "INVARIANT Inv",
        0,
        (13, 5, 3),
        &[],
    );
}

#[test]
fn partial_successor_and_primed_reads() {
    check(
        r"VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
A == x' = 1 /\ UNCHANGED z
B == x' = x + y /\ z' = x'
Next == x = 0 /\ y' = 2 /\ (A \cdot B)
Inv == x = 0 \/ (x = 1 /\ y = 2 /\ z = 1)",
        "INVARIANT Inv",
        0,
        (3, 2, 2),
        &[],
    );
}

#[test]
fn declines_effects_and_non_generating_contexts() {
    for (next, cfg) in [
        (r"(PrintT(x) /\ A) \cdot B", ""),
        (r"A \cdot (PrintT(x) /\ B)", ""),
        (r"ENABLED (A \cdot B) /\ UNCHANGED x", ""),
        (r"A \cdot B", "ACTION_CONSTRAINT Step"),
        (r"A \cdot B", "PROPERTY Safe"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        fs::write(
            root.join("Refuse.tla"),
            format!(
                r"---- MODULE Refuse ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A == x' = 1
B == x' = 0
Step == x' = x
Safe == [][Step]_x
Next == {next}
====
"
            ),
        )
        .unwrap();
        fs::write(
            root.join("Refuse.cfg"),
            format!("INIT Init\nNEXT Next\n{cfg}\n"),
        )
        .unwrap();
        for backend in ["jit", "rustc"] {
            let out = Command::new(cli())
                .current_dir(root)
                .args([
                    "check",
                    "Refuse.tla",
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    "1",
                    "--json",
                ])
                .output()
                .unwrap();
            let report: Value = serde_json::from_slice(&out.stdout).unwrap();
            assert_eq!(out.status.code(), Some(1), "{next}: {report}");
            assert_eq!(report["error"]["kind"], "generation", "{next}: {report}");
            assert!(
                report["stats"].is_null() && report["trace"].is_null(),
                "{report}"
            );
            assert_eq!(report["prints"], serde_json::json!([]), "{report}");
        }
    }
}

#[test]
fn no_intermediate_skips_the_right_action() {
    check(
        r"VARIABLE x
Init == x = 0
A == x > 0 /\ UNCHANGED x
B == x' = 1 \div x
Next == A \cdot B",
        "",
        0,
        (1, 1, 1),
        &[],
    );
}

#[test]
fn errors_follow_operand_order() {
    for (next, exit, generated) in [
        (
            r#"((x' = 1) \/ (Assert(FALSE, "left") /\ x' = 0)) \cdot (x' = 1 \div 0)"#,
            14,
            1,
        ),
        (
            r#"(x' = 1) \cdot (Assert(x = 0, "right") /\ x' = 2)"#,
            14,
            2,
        ),
        (r"(x' = 1) \cdot (x' = 1 \div (x - 1))", 255, 2),
        (r"((x' = 1) \/ (x' = 1 \div x)) \cdot UNCHANGED x", 255, 1),
        (r"(x' = 1) \cdot (x' = CHOOSE i \in {} : TRUE)", 75, 2),
    ] {
        check(
            &format!("VARIABLE x\nInit == x = 0\nNext == {next}"),
            "",
            exit,
            (generated, 1, 1),
            &[0],
        );
    }
}
