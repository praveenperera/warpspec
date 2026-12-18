//! CLI answers pinned against TLC with one worker
use serde_json::{Value, json};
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
            .filter_map(|s| serde_json::from_str::<Value>(s).ok())
            .find_map(|v| v["executable"].as_str().map(PathBuf::from))
            .unwrap()
    })
}

fn run(extra: &str, cfg: &str, backend: &str, exit: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Cut.tla");
    std::fs::write(&spec,format!("---- MODULE Cut ----\nEXTENDS Naturals, TLC, TLCExt\n{extra}\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\nP == [](x < 2)\nKeep == x < 2\nStep == x' < 2\nInv == x < 2\nLive == <> (x = 2)\nShow == [count |-> x]\nPost == PrintT(TLCGet(\"distinct\"))\n====\n")).unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{cfg}\n"),
    )
    .unwrap();
    let mut cmd = Command::new(binary());
    cmd.arg("check").arg(spec).arg("--json");
    if backend == "gpu" {
        cmd.arg("--gpu");
    } else {
        cmd.args(["--cpu-backend", backend]);
    }
    let out = cmd.output().unwrap();
    assert_eq!(out.status.code(), Some(exit), "{backend} {cfg}: {out:?}");
    serde_json::from_slice(&out.stdout).unwrap()
}

#[test]
fn packed_verdict_and_first_failure() {
    for backend in ["auto", "jit", "rustc"] {
        let selected = if backend == "auto" { "jit" } else { backend };
        let pass = run("", "", backend, 0);
        assert_eq!(pass["cpu_backend"], selected);
        assert_eq!(pass["stats"], json!({"generated":4,"distinct":3,"depth":3}));
        for (cfg, name, distinct) in [
            ("PROPERTY P", "P", 3),
            ("CONSTRAINT Keep\nINVARIANT Inv", "Inv", 2),
            ("ACTION_CONSTRAINT Step\nINVARIANT Inv", "Inv", 2),
        ] {
            let r = run("", cfg, backend, 12);
            assert_eq!(r["cpu_backend"], selected);
            assert_eq!(r["violation"]["property"], name);
            assert_eq!(r["stats"]["generated"], 3);
            assert_eq!(r["stats"]["distinct"], distinct);
            let rows = r["trace"].as_array().unwrap();
            assert_eq!(
                rows.iter().map(|s| &s["vars"]["x"]).collect::<Vec<_>>(),
                vec![&json!(0), &json!(1), &json!(2)]
            );
            assert_eq!(rows[2]["pruned"] == true, distinct == 2);
        }
    }
}

#[test]
fn startup_print_is_not_repeated_on_decline() {
    for (backend, exit) in [("auto", 13), ("jit", 1), ("rustc", 1), ("gpu", 1)] {
        let r = run("ASSUME PrintT(\"once\")", "PROPERTY Live", backend, exit);
        assert_eq!(r["prints"], json!(["\"once\""]));
        if backend == "auto" {
            assert_eq!(r["cpu_backend"], "interp");
            assert_eq!(r["stats"]["generated"], 4);
            assert_eq!(r["stats"]["distinct"], 3);
            assert!(r["decline"].is_string());
        } else {
            assert_eq!(r["error"]["reason"], "unsupported");
            assert!(r.get("stats").is_none());
        }
    }
}

#[test]
fn failure_replay_finishes_alias_and_postcondition_once() {
    for backend in ["jit", "rustc"] {
        let pass = run("", "POSTCONDITION Post", backend, 0);
        assert_eq!(pass["cpu_backend"], backend);
        assert_eq!(pass["prints"], json!(["3"]));
        let r = run(
            "",
            "PROPERTY P\nALIAS Show\nPOSTCONDITION Post",
            backend,
            12,
        );
        assert_eq!(r["cpu_backend"], backend);
        assert_eq!(r["prints"], json!(["3"]));
        let rows = r["trace"].as_array().unwrap();
        assert_eq!(
            rows.iter()
                .map(|row| row["vars"].clone())
                .collect::<Vec<_>>(),
            [json!({"count":0}), json!({"count":1}), json!({"count":2})]
        );
    }
}

#[test]
fn postcondition_cannot_replace_the_first_failure() {
    let post = r#"Bad == TLCGet("distinct") = 99"#;
    let failed = run(post, "POSTCONDITION Bad", "jit", 10);
    assert_eq!(failed["result"], "error");
    let earlier = run(post, "INVARIANT Inv\nPOSTCONDITION Bad", "jit", 12);
    assert_eq!(earlier["violation"]["property"], "Inv");
    let missing = run("", "POSTCONDITION Missing", "jit", 255);
    assert_eq!(missing["result"], "error");
}

#[test]
fn stopped_without_snapshot_preserves_startup_output() {
    for backend in ["jit", "rustc", "gpu"] {
        let r = run(
            "ASSUME PrintT(42)\nF(k) == TLCCache(k + 1, k)\nASSUME F(1) = 2",
            "",
            backend,
            1,
        );
        assert_eq!(r["prints"], json!(["42"]));
        assert_eq!(r["result"], "stopped");
    }
}

#[test]
fn liveness_counterexample_shows_alias() {
    let r = run("", "PROPERTY Live\nALIAS Show", "auto", 13);
    assert_eq!(r["lasso_trace"]["cycle"][0]["vars"], json!({"count":0}));
}
