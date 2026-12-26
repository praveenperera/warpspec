//! The CPU must replay every initial occurrence, including rows with no visited key

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use serde_json::{Value, json};

fn check(spec: &Path, cfg: &Path, cache: &Path, backend: &str, flags: &[&str]) -> Value {
    let out = harness::warpspec(&["check", "--cpu", "--json", "--cpu-backend", backend])
        .arg(spec)
        .arg(cfg)
        .arg("--cache-dir")
        .arg(cache)
        .args(flags)
        .output()
        .unwrap();
    let report = harness::json(&out);
    assert_eq!(out.status.code().unwrap(), report["exit_code"], "{report}");
    report
}

enum Key {
    State,
    View,
}

/// Cold and warm searches give the same answer and the same single-state witness as TLC
fn compare(
    spec: &Path,
    cfg: &Path,
    key: Key,
    exit: i32,
    counts: Option<(u64, u64, u64)>,
    witness: Option<i64>,
    prints: &[&str],
) {
    let dir = tempfile::tempdir().unwrap();
    let spill = dir.path().join("spill");
    let run = |backend: &str, flags: &[&str]| {
        let cache = if backend == "rustc" {
            harness::cache_dir()
        } else {
            dir.path().join("images")
        };
        let r = check(spec, cfg, &cache, backend, flags);
        assert_eq!(r["exit_code"], exit, "{backend} {flags:?}: {r}");
        if backend != harness::AUTO_COLD {
            assert_eq!(
                r["cpu_backend"],
                if backend == "auto" { "jit" } else { backend },
                "{r}"
            );
        }
        assert_eq!(r["prints"], json!(prints), "{r}");
        if let Some((generated, distinct, depth)) = counts {
            let c = harness::closing(&r);
            assert_eq!(c["generated"], generated, "{r}");
            assert_eq!(c["distinct"], distinct, "{r}");
            assert_eq!(c["depth"], depth, "{r}");
        } else {
            assert!(r["stats"].is_null(), "{r}");
        }
        if let Some(x) = witness {
            assert_eq!(r["trace"].as_array().unwrap().len(), 1, "{r}");
            assert_eq!(r["trace"][0]["vars"], json!({"x":x}), "{r}");
            assert_eq!(r["trace"][0]["pruned"], true, "{r}");
        } else {
            assert!(r["trace"].is_null(), "{r}");
        }
        r
    };
    let reference = run("interp", &[]);
    for (backend, hit) in [
        (harness::AUTO_COLD, None),
        ("jit", Some(false)),
        ("jit", Some(true)),
        ("auto", Some(true)),
        ("rustc", None),
        ("rustc", Some(true)),
    ] {
        let r = run(backend, &[]);
        for field in ["result", "trace", "violation", "error"] {
            assert_eq!(r[field], reference[field], "{backend} {field}: {r}");
        }
        if let Some(hit) = hit {
            assert_eq!(r["cache"]["hit"], hit, "{r}");
        }
    }
    for backend in ["jit", "rustc"] {
        let compact = &["--compact", "16"];
        match key {
            Key::State => {
                let r = run(backend, compact);
                assert_eq!(r["trace"], reference["trace"], "{r}");
            }
            Key::View => {
                let r = check(spec, cfg, dir.path(), backend, compact);
                assert_eq!(r["exit_code"], 1, "{r}");
                assert_eq!(r["error"]["reason"], "unsupported", "{r}");
                assert!(r["stats"].is_null() && r["trace"].is_null(), "{r}");
            }
        }
        let r = run(
            backend,
            &["--spill", spill.to_str().unwrap(), "--spill-ram", "0"],
        );
        assert_eq!(r["trace"], reference["trace"], "{r}");
    }
}

#[test]
fn passing_pruned_rows_count_toward_generation_but_not_the_frontier() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("PassingPrefix.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r"---- MODULE PassingPrefix ----
EXTENDS Integers
VARIABLE x
Init == x \in -3..3
Next == x < 2 /\ x' = x + 1
Small == x < 2
Inv == x < 4
====
",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    compare(&spec, &cfg, Key::State, 0, Some((12, 5, 1)), None, &[]);
    for backend in ["interp", "jit", "rustc", "auto"] {
        let cache = harness::cache_dir();
        for flags in [&["--dfid", "3"][..], &["--continue"], &["--no-deadlock"]] {
            let r = check(&spec, &cfg, &cache, backend, flags);
            assert_eq!(r["exit_code"], 0, "{r}");
            let s = &r["stats"];
            for (key, count) in [
                ("init_generated", 7),
                ("init", 5),
                ("generated", 12),
                ("distinct", 5),
                ("depth", 1),
            ] {
                assert_eq!(s[key], count, "{r}");
            }
        }
        let r = check(
            &spec,
            &cfg,
            &cache,
            backend,
            &[
                "--simulate",
                "--num-traces",
                "1",
                "--depth",
                "3",
                "--seed",
                "1",
            ],
        );
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(r["exit_code"], 1, "{r}");
            assert_eq!(r["error"]["reason"], "unsupported", "{r}");
            assert!(r["simulation"].is_null(), "{r}");
        } else {
            assert_eq!(r["exit_code"], 0, "{r}");
            assert_eq!(r["simulation"]["init_generated"], 7, "{r}");
            assert_eq!(r["simulation"]["init"], 5, "{r}");
            assert_eq!(r["simulation"]["states_generated"], 10, "{r}");
        }
    }
}

#[test]
fn falling_back_prints_each_reached_check_once_in_mode_order() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("PrintOrder.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r"---- MODULE PrintOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..3 /\ PrintT(10+x)
Next == x' = x
Keep == PrintT(20+x) /\ x % 2 = 0
Inv == PrintT(30+x) /\ x # 1
====
",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n",
    )
    .unwrap();
    for (flags, prints) in [
        (&[][..], "10 20 30 11 21 31"),
        (&["--dfid", "3"], "10 11 12 13 20 30 21 31"),
        (
            &[
                "--simulate",
                "--num-traces",
                "1",
                "--depth",
                "3",
                "--seed",
                "1",
            ],
            "10 11 12 13 30 20 31",
        ),
        (&["--continue"], "10 20 30 11 21 31 12 22 32 13 23 33 20 22"),
    ] {
        for backend in ["interp", "jit", "rustc", "auto", harness::AUTO_COLD] {
            let r = check(&spec, &cfg, dir.path(), backend, flags);
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(r["exit_code"], 1, "{r}");
                assert_eq!(r["error"]["reason"], "unsupported", "{r}");
                assert_eq!(r["prints"], json!([]), "{r}");
            } else {
                assert_eq!(r["exit_code"], 12, "{r}");
                assert_eq!(
                    r["prints"],
                    json!(prints.split_whitespace().collect::<Vec<_>>()),
                    "{r}"
                );
            }
        }
    }
}

#[test]
fn unrepresentable_initial_depth_uses_the_interpreter() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Empty.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCONSTRAINT Keep\n").unwrap();
    for (domain, flags, generated, depth) in [
        ("{}", &["--continue"][..], 0, 0),
        ("0..3", &["--dfid", "3"], 4, 1),
    ] {
        std::fs::write(&spec, format!("---- MODULE Empty ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {domain}\nNext == x' = 0\nKeep == x < 0\n====\n")).unwrap();
        for backend in ["interp", "auto", "jit", "rustc"] {
            let r = check(&spec, &cfg, &harness::cache_dir(), backend, flags);
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(r["exit_code"], 1, "{r}");
                assert_eq!(r["error"]["reason"], "unsupported", "{r}");
                assert!(r["stats"].is_null() && r["trace"].is_null(), "{r}");
            } else {
                assert_eq!(r["exit_code"], 0, "{r}");
                assert_eq!(r["stats"]["generated"], generated, "{r}");
                assert_eq!(r["stats"]["distinct"], 0, "{r}");
                assert_eq!(r["stats"]["depth"], depth, "{r}");
            }
        }
    }
}

#[test]
fn failures_on_pruned_rows_keep_their_property_and_fault_counts() {
    for (spec, cfg, exit, counts, x) in [
        ("PrunedStart", "PrunedStartInv", 12, None, 3),
        ("PrunedStart", "PrunedStartProp", 13, None, 3),
        ("SpillAllPruned", "SpillAllPruned", 12, None, 1),
        (
            "InitPrunedInvError",
            "InitPrunedInvError",
            75,
            Some((2, 0, 1)),
            0,
        ),
    ] {
        compare(
            Path::new(&format!("specs/regress/{spec}.tla")),
            Path::new(&format!("specs/regress/{cfg}.cfg")),
            Key::State,
            exit,
            counts,
            Some(x),
            &[],
        );
    }
}

#[test]
fn an_incomplete_initial_row_needs_a_partial_state_not_a_generation_error() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Missing.tla");
    let cfg = spec.with_extension("cfg");
    for (prefix, constraint) in [
        ("x = 1", ""),
        ("x = 1", "CONSTRAINT Keep"),
        (
            r"(x = 0) \/ (x = 1) \/ (x = 0) \/ (x = 2)",
            "CONSTRAINT Keep",
        ),
    ] {
        std::fs::write(
            &spec,
            format!(
                r"---- MODULE Missing ----
EXTENDS Naturals
VARIABLE x
Init == ({prefix}) \/ TRUE
Next == x' = x
Keep == x % 2 = 0
Inv == x < 5
====
"
            ),
        )
        .unwrap();
        std::fs::write(
            &cfg,
            format!("INIT Init\nNEXT Next\n{constraint}\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n"),
        )
        .unwrap();
        for flags in [&[][..], &["--continue"], &["--dfid", "3"]] {
            for backend in ["interp", harness::AUTO_COLD, "auto", "jit", "rustc"] {
                let r = check(&spec, &cfg, dir.path(), backend, flags);
                for field in ["stats", "compiled_bfs", "stopped_bfs", "violation"] {
                    assert!(r[field].is_null(), "{r}");
                }
                if matches!(backend, "jit" | "rustc") {
                    assert_eq!(r["exit_code"], 1, "{r}");
                    assert_eq!(r["error"]["reason"], "unsupported", "{r}");
                    assert!(r["trace"].is_null(), "{r}");
                } else {
                    assert_eq!(r["exit_code"], 255, "{r}");
                    assert_eq!(r["error"]["kind"], "init_evaluation", "{r}");
                    assert_eq!(r["trace"].as_array().unwrap().len(), 1, "{r}");
                    assert_eq!(r["trace"][0]["vars"], json!({"x": null}), "{r}");
                }
            }
        }
    }
}

#[test]
fn a_view_fault_after_a_pruned_row_keeps_its_ordinal() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("ViewFault.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r"---- MODULE ViewFault ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in 0..3
Next == x' = x
Keep == x % 2 = 0
Inv == x < 5
V == 1 \div (2 - x)
====
",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nVIEW V\n",
    )
    .unwrap();
    compare(&spec, &cfg, Key::View, 75, Some((3, 1, 1)), None, &[]);
}

#[test]
fn empty_pruned_and_interrupted_prefixes_are_distinct() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Prefix.tla");
    let cfg = spec.with_extension("cfg");
    let fault = r"(x = 0) \/ (x = 1) \/ (x = 2) \/ (x = 1 \div 0)";
    for (init, keep, inv, exit, counts, x) in [
        (r"x \in {}", "x < 0", "x < 5", 0, Some((0, 0, 0)), None),
        (r"x \in 0..3", "x < 0", "x < 5", 0, Some((4, 0, 1)), None),
        (fault, "x % 2 = 0", "x < 5", 75, Some((3, 2, 1)), None),
        (fault, "x % 2 = 0", "x # 1", 12, None, Some(1)),
    ] {
        std::fs::write(&spec, format!("---- MODULE Prefix ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == {init}\nNext == x' = 0\nKeep == {keep}\nInv == {inv}\nPost == PrintT(TLCGet(\"distinct\"))\n====\n")).unwrap();
        let post = if exit == 0 { "POSTCONDITION Post" } else { "" };
        std::fs::write(
            &cfg,
            format!("INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n{post}\n"),
        )
        .unwrap();
        compare(
            &spec,
            &cfg,
            Key::State,
            exit,
            counts,
            x,
            if exit == 0 { &["0"] } else { &[] },
        );
    }
}
