//! CLI verdicts and state counts from one-worker TLC on wide integer intervals.
use serde_json::Value;
use std::{path::PathBuf, process::Command, sync::OnceLock};

fn binary() -> &'static PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let build = Command::new(env!("CARGO"))
            .args([
                "build",
                "--locked",
                "--bin",
                "warpspec",
                "--message-format=json",
            ])
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        String::from_utf8(build.stdout)
            .unwrap()
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .find_map(|v| v["executable"].as_str().map(PathBuf::from))
            .unwrap()
    })
}

fn check(action: &str, backends: &[&str], exit: i32, generated: u64) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Wide.tla");
    let module = format!(
        "---- MODULE Wide ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == {action}\n====\n"
    );
    std::fs::write(&spec, module).unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    for &backend in backends {
        let out = Command::new(binary())
            .arg("check")
            .arg(&spec)
            .args(["--cpu", "--cpu-backend", backend, "--json"])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(exit), "{backend} {action}: {out:?}");
        let report: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(report["exit_code"], exit);
        if backend != "auto" {
            assert_eq!(report["cpu_backend"], backend);
        }
        let stats = if exit == 0 {
            assert_eq!(report["result"], "ok");
            &report["stats"]
        } else {
            assert_eq!(report["error"]["kind"], "next_evaluation");
            assert_eq!(report["trace"][0]["vars"]["x"], 0);
            if report["cpu_backend"] == "interp" {
                &report["stopped_bfs"]
            } else {
                &report["compiled_bfs"]
            }
        };
        assert_eq!(
            stats["generated"], generated,
            "{backend} {action}: {report}"
        );
        assert_eq!(stats["distinct"], 1);
        assert_eq!(stats["depth"], 1);
    }
}

#[test]
fn wide_guards_reach_the_last_member() {
    for (guard, generated) in [
        (r"\A i \in 1..60000 : i > 0", 2),
        (r"\A i \in 1..90000 : i < 90000", 1),
        (r"\E i \in 1..60000 : i = 60000", 2),
    ] {
        check(
            &format!(r"x' = 0 /\ ({guard})"),
            &["auto", "interp", "jit", "rustc"],
            0,
            generated,
        );
    }
}

#[test]
fn nested_existential_assigns_on_the_last_member() {
    // A top-level existential is split into separate actions at startup.
    check(
        r"x = 0 /\ (\E i \in 1..60000 : i = 60000 /\ x' = 0)",
        &["auto", "interp", "jit", "rustc"],
        0,
        2,
    );
}

#[test]
fn universal_action_visits_the_first_member_then_the_tail_in_reverse() {
    let backends = &["auto", "interp"];
    check(
        r"\A i \in 1..60000 : IF i = 1 THEN x' = 0 ELSE x' # i",
        backends,
        0,
        2,
    );
    // A false guard at the upper bound hides the fault. At 2 it comes too late.
    check(
        r"\A i \in 1..70000 : IF i = 1 THEN x' = 0 ELSE IF i = 70000 THEN FALSE ELSE 1 \div 0 = x'",
        backends,
        0,
        1,
    );
    check(
        r"\A i \in 1..60000 : IF i = 1 THEN x' = 0 ELSE IF i = 2 THEN FALSE ELSE 1 \div 0 = x'",
        backends,
        255,
        1,
    );
}

#[test]
fn wide_existential_choice_and_set_operations() {
    for action in [
        r"\E i \in 1..60000 : i = 60000 /\ x' = 0",
        r"x' = (CHOOSE i \in 1..60000 : i >= 59999) - 59999",
        r"x' = 0 /\ {i \in 1..60000 : i > 59999} = {60000}",
        r"x' = 0 /\ {i % 2 : i \in 1..60000} = {0,1}",
        r"x' = 0 /\ UNION {{i % 2} : i \in 1..60000} = {0,1}",
    ] {
        check(action, &["auto", "interp"], 0, 2);
    }
}
