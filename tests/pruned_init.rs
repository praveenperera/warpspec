//! The CPU must replay every initial occurrence, including rows with no visited key

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

fn check(spec: &Path, cfg: &Path, cache: &Path, backend: &str, flags: &[&str]) -> Value {
    let args = ["check", "--cpu", "--json", "--cpu-backend", backend];
    run(harness::warpspec(&args), spec, cfg, cache, flags)
}

fn warm_auto(spec: &Path, cfg: &Path, cache: &Path) -> Value {
    let cmd = harness::tier0(&["check", "--cpu", "--json", "--cpu-backend", "auto"]);
    run(cmd, spec, cfg, cache, &[])
}

fn run(mut cmd: Command, spec: &Path, cfg: &Path, cache: &Path, flags: &[&str]) -> Value {
    let out = cmd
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

/// The initial state a failure's trace ends on
#[derive(Clone, Copy)]
enum Witness {
    /// A constraint pruned it
    Pruned(i64),
    /// The error arose while checking it, before any constraint
    Working(i64),
}

/// Cold and warm searches give the same answer and the same single-state witness as TLC
fn compare(
    spec: &Path,
    cfg: &Path,
    key: Key,
    exit: i32,
    counts: Option<(u64, u64, u64)>,
    witness: Option<Witness>,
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
        if let Some(witness) = witness {
            let (x, pruned) = match witness {
                Witness::Pruned(x) => (x, json!(true)),
                Witness::Working(x) => (x, Value::Null),
            };
            assert_eq!(r["trace"].as_array().unwrap().len(), 1, "{r}");
            assert_eq!(r["trace"][0]["vars"], json!({"x":x}), "{r}");
            assert_eq!(r["trace"][0]["pruned"], pruned, "{r}");
        } else {
            assert!(r["trace"].is_null(), "{r}");
        }
        r
    };
    let reference = run("interp", &[]);
    for (backend, hit) in harness::active_rows(
        [
            (harness::AUTO_COLD, None),
            ("jit", Some(false)),
            ("jit", Some(true)),
            ("auto", Some(true)),
            ("rustc", None),
            ("rustc", Some(true)),
        ],
        |row| row.0,
    ) {
        let r = run(backend, &[]);
        for field in ["result", "trace", "violation", "error"] {
            assert_eq!(r[field], reference[field], "{backend} {field}: {r}");
        }
        if let Some(hit) = hit {
            assert_eq!(r["cache"]["hit"], hit, "{r}");
        }
    }
    let warm = warm_auto(spec, cfg, &dir.path().join("images"));
    assert_eq!(warm["cache"]["hit"], true, "{warm}");
    assert_eq!(warm["exit_code"], exit, "{warm}");
    assert_eq!(warm["error"], reference["error"], "{warm}");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        // the wrapped-error cases insert 8,281 distinct roots before raising
        let compact = &["--compact", "32768"];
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
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", "auto"]) {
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
        for backend in
            crate::harness::active_backends(&["interp", "jit", "rustc", "auto", harness::AUTO_COLD])
        {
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
fn an_init_without_kept_states_counts_its_level() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Empty.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCONSTRAINT Keep\n").unwrap();
    // a continued replay of no initial state has no compiled answer
    for (domain, flags, generated, depth, compiled) in [
        ("{}", &["--continue"][..], 0, 0, false),
        ("0..3", &["--dfid", "3"], 4, 1, true),
        ("0..3", &["--dfid", "2"], 4, 1, true),
    ] {
        std::fs::write(&spec, format!("---- MODULE Empty ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {domain}\nNext == x' = 0\nKeep == x < 0\n====\n")).unwrap();
        for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
            let r = check(&spec, &cfg, &harness::cache_dir(), backend, flags);
            if matches!(backend, "jit" | "rustc") && !compiled {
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
    for (spec, cfg, exit, counts, witness) in [
        (
            "PrunedStart",
            "PrunedStartInv",
            12,
            None,
            Witness::Pruned(3),
        ),
        (
            "PrunedStart",
            "PrunedStartProp",
            13,
            None,
            Witness::Pruned(3),
        ),
        (
            "SpillAllPruned",
            "SpillAllPruned",
            12,
            None,
            Witness::Pruned(1),
        ),
        (
            "InitPrunedInvError",
            "InitPrunedInvError",
            75,
            Some((2, 0, 1)),
            Witness::Working(0),
        ),
    ] {
        compare(
            Path::new(&format!("specs/regress/{spec}.tla")),
            Path::new(&format!("specs/regress/{cfg}.cfg")),
            Key::State,
            exit,
            counts,
            Some(witness),
            &[],
        );
    }
}

#[test]
fn tlc_eval_wraps_initial_errors_after_a_complete_prefix() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Eval.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
    for operand in [
        r"1 \div 0",
        "Head(<<>>)",
        r#"Assert(FALSE, "no")"#,
        r"x \div 0",
        r"TLCEval(x \div 0)",
    ] {
        std::fs::write(
            &spec,
            format!(
                r"---- MODULE Eval ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, y
Init == (x \in 0..90 /\ y \in 0..90) \/ (TLCEval({operand}) = 1 /\ x = 1 /\ y = 1)
Next == UNCHANGED <<x,y>>
====
"
            ),
        )
        .unwrap();
        compare(
            &spec,
            &cfg,
            Key::State,
            75,
            Some((8281, 8281, 1)),
            None,
            &[],
        );
    }
}

#[test]
fn a_pass_does_not_replay_the_initial_register_read() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("GetPass.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r"---- MODULE GetPass ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 30)
Init == x \in 0..TLCGet(1)
Next == x' = x
====
",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
    compare(&spec, &cfg, Key::State, 0, Some((62, 31, 1)), None, &[]);
}

#[test]
fn replaying_init_with_register_reads_needs_the_live_interpreter() {
    #[derive(Clone, Copy)]
    enum Failure {
        Pruned,
        Late,
        BeforeEmission,
    }
    let dir = tempfile::tempdir().unwrap();
    let cfg = dir.path().join("Register.cfg");
    for (name, body, checks, failure) in [
        (
            "GetPruned",
            r"VARIABLES x, y
ASSUME TLCSet(1, 30)
Init == x \in 0..500 /\ y \in 0..TLCGet(1)
Next == UNCHANGED <<x,y>>
Keep == x % 50 = 0
Inv == ~(x = 499 /\ y = 30)",
            "CONSTRAINT Keep\nINVARIANT Inv",
            Failure::Pruned,
        ),
        (
            "GetLate",
            r"VARIABLE x
ASSUME TLCSet(1, 30)
Init == x \in 0..TLCGet(1) \/ x = 1 \div 0
Next == x' = x",
            "",
            Failure::Late,
        ),
        (
            "GetUnset",
            r"VARIABLE x
Init == x \in 0..30 \/ x = TLCGet(55)
Next == x' = x",
            "",
            Failure::Late,
        ),
        (
            "GetUnsetFirst",
            "VARIABLE x\nInit == x = TLCGet(55)\nNext == x' = x",
            "",
            Failure::BeforeEmission,
        ),
    ] {
        let spec = dir.path().join(format!("{name}.tla"));
        let cache = dir.path().join(name);
        std::fs::write(
            &spec,
            format!("---- MODULE {name} ----\nEXTENDS Naturals, Sequences, TLC\n{body}\n====\n"),
        )
        .unwrap();
        std::fs::write(
            &cfg,
            format!("INIT Init\nNEXT Next\n{checks}\nCHECK_DEADLOCK FALSE\n"),
        )
        .unwrap();
        let reference = check(&spec, &cfg, &cache, "interp", &[]);
        let verify = |r: &Value| {
            for field in [
                "exit_code",
                "result",
                "error",
                "trace",
                "violation",
                "prints",
            ] {
                assert_eq!(r[field], reference[field], "{field}: {r}");
            }
            match failure {
                Failure::Late | Failure::BeforeEmission => {
                    let (n, depth) = if matches!(failure, Failure::Late) {
                        (31, 1)
                    } else {
                        (0, 0)
                    };
                    assert_eq!(r["exit_code"], 75, "{r}");
                    assert_eq!(r["error"]["kind"], "init_evaluation", "{r}");
                    let totals = harness::closing(r);
                    assert_eq!(totals["generated"], n, "{r}");
                    assert_eq!(totals["distinct"], n, "{r}");
                    assert_eq!(totals["depth"], depth, "{r}");
                }
                Failure::Pruned => {
                    assert_eq!(r["exit_code"], 12, "{r}");
                    assert_eq!(r["violation"]["property"], "Inv", "{r}");
                    assert_eq!(r["trace"][0]["vars"], json!({"x":499,"y":30}), "{r}");
                    assert_eq!(r["trace"][0]["pruned"], true, "{r}");
                    assert!(r["stats"].is_null() && r["stopped_bfs"].is_null(), "{r}");
                }
            }
        };
        verify(&check(&spec, &cfg, &cache, harness::AUTO_COLD, &[]));
        // the regular harness disables tier zero. fallback clears cache details
        // from the report, so check the image pair before the warm runs
        verify(&check(&spec, &cfg, &cache, "auto", &[]));
        if !matches!(failure, Failure::BeforeEmission) {
            for (subdir, ext) in [("code", "wscode"), ("meta", "wsmeta")] {
                assert!(
                    std::fs::read_dir(cache.join("v1").join(subdir))
                        .unwrap()
                        .any(|file| file.unwrap().path().extension().is_some_and(|e| e == ext))
                );
            }
        }
        verify(&warm_auto(&spec, &cfg, &cache));
        verify(&check(&spec, &cfg, &cache, "auto", &[]));
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let images = if backend == "rustc" {
                harness::cache_dir()
            } else {
                cache.clone()
            };
            let r = check(&spec, &cfg, &images, backend, &[]);
            if matches!(failure, Failure::BeforeEmission) {
                // no compiled search starts before a first-branch fault
                verify(&r);
            } else {
                assert_eq!(r["exit_code"], 1, "{r}");
                assert_eq!(r["error"]["reason"], "unsupported", "{r}");
                assert!(r["trace"].is_null() && r["stats"].is_null(), "{r}");
            }
        }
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
            for backend in crate::harness::active_backends(&[
                "interp",
                harness::AUTO_COLD,
                "auto",
                "jit",
                "rustc",
            ]) {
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
fn tlc_eval_wraps_runtime_checks_while_building_view_keys() {
    enum Outcome {
        Pass,
        InitError,
        NextCore,
        NextModule,
    }
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("EvalView.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n").unwrap();
    let spill = dir.path().join("spill");
    let flags = ["--spill", spill.to_str().unwrap(), "--spill-ram", "0"];
    for (operand, outcome) in [
        (r"TLCEval(12 \div x)", Outcome::Pass),
        (r"TLCEval(12 \div 0)", Outcome::InitError),
        (r"TLCEval(12 \div x)", Outcome::NextCore),
        (
            r"TLCEval([i \in 1..2 |-> 12 \div (x+i-1)])",
            Outcome::NextCore,
        ),
        (
            r"TLCEval({12 \div (x+i-1) : i \in 1..2})",
            Outcome::NextCore,
        ),
        (
            r"LET a == 12 \div x IN <<a, TLCEval(a)>>",
            Outcome::NextModule,
        ),
        (
            r"LET a == 12 \div x IN <<TLCEval(a), a>>",
            Outcome::NextCore,
        ),
        (
            r"LET a == 12 \div x IN <<IF x = 0 THEN 0 ELSE a, TLCEval(a)>>",
            Outcome::NextCore,
        ),
        (
            r"LET a == 12 \div x IN <<IF x = 0 THEN 0 ELSE TLCEval(a), a>>",
            Outcome::NextModule,
        ),
    ] {
        let (next, exit) = match outcome {
            Outcome::Pass => ("(x % 5) + 1", 0),
            Outcome::InitError => ("x % 5", 75),
            Outcome::NextCore => ("(x + 1) % 5", 75),
            Outcome::NextModule => ("(x + 1) % 5", 255),
        };
        std::fs::write(
            &spec,
            format!(
                r"---- MODULE EvalView ----
EXTENDS Naturals, TLC
VARIABLES x, y
Init == x \in 1..3 /\ y = 0
Next == x' = {next} /\ y' = (y + 1) % 4
Inv == x < 9
V == <<x, y, {operand}>>
====
"
            ),
        )
        .unwrap();
        let cache = harness::cache_dir();
        let reference = check(&spec, &cfg, &cache, "interp", &[]);
        assert_eq!(reference["exit_code"], exit, "{reference}");
        match outcome {
            Outcome::Pass => {
                assert_eq!(harness::counts(&reference), (20, 23, 12));
            }
            Outcome::InitError => {
                assert_eq!(reference["error"]["kind"], "init_evaluation");
                assert_eq!(harness::counts(&reference), (0, 1, 1));
                let trace = reference["trace"].as_array().unwrap();
                assert_eq!(trace.len(), 1);
                assert_eq!(trace[0]["vars"], json!({"x":1, "y":0}));
            }
            Outcome::NextCore | Outcome::NextModule => {
                assert_eq!(reference["error"]["kind"], "next_evaluation");
                assert_eq!(harness::counts(&reference), (8, 9, 3));
                let trace = reference["trace"].as_array().unwrap();
                assert_eq!(trace.len(), 2);
                assert_eq!(trace[0]["vars"], json!({"x":3, "y":0}));
                assert_eq!(trace[1]["vars"], json!({"x":4, "y":1}));
            }
        }
        for backend in crate::harness::active_backends(&["jit", "rustc", "auto"]) {
            for args in [&[][..], &flags] {
                let r = check(&spec, &cfg, &cache, backend, args);
                let engine = if backend == "auto" { "jit" } else { backend };
                assert_eq!(r["cpu_backend"], engine, "{r}");
                for field in ["exit_code", "result", "error", "trace"] {
                    assert_eq!(r[field], reference[field], "{operand}: {r}");
                }
                assert_eq!(harness::counts(&r), harness::counts(&reference), "{r}");
                assert_eq!(
                    harness::closing(&r)["queue"],
                    harness::closing(&reference)["queue"]
                );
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
        (
            fault,
            "x % 2 = 0",
            "x # 1",
            12,
            None,
            Some(Witness::Pruned(1)),
        ),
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
