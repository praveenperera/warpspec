//! TLC evaluates the constant definitions and then the ASSUMEs once, at startup, with their
//! file reads and writes. POSTCONDITION and ALIAS were evaluated by a second generator run
//! after the check's own writes, so they read what the check wrote rather than what TLC read,
//! that run skipped the ASSUMEs' writes, and `--build-only` made the writes a check makes again

use std::path::Path;

use serde_json::Value;
use tempfile::tempdir;

use crate::harness::{counts, json, warpspec};
use crate::support::{BACKENDS, arg, write_spec};

/// `warpspec check --json` of `name` in `dir`, run there as TLC runs in its working directory
fn check_in(dir: &Path, name: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let (p, c) = (
        dir.join(format!("{name}.tla")),
        dir.join(format!("{name}.cfg")),
    );
    let mut args = vec![
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = warpspec(&args)
        .current_dir(dir)
        .output()
        .expect("run warpspec");
    (out.status.code(), json(&out))
}

/// The lines of the CSV file `name` in `dir`
fn rows(dir: &Path, name: &str) -> usize {
    std::fs::read_to_string(dir.join(name))
        .expect("the CSV file")
        .lines()
        .count()
}

/// `N` reads the file before `W` appends to it, so TLC 2.19 evaluates `N = 1` and finds the
/// POSTCONDITION false (exit 10), leaving 2 rows; the second evaluation read the 2 rows and
/// passed
#[test]
fn a_postcondition_reads_the_files_as_startup_did() {
    let tla = "---- MODULE PC6 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nN == CSVRecords(\"PC6.csv\")\nW == CSVWrite(\"%1$s\", <<\"row\">>, \"PC6.csv\")\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == TLCGet(\"distinct\") >= 0 /\\ N = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--compact", "16"][..]] {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "PC6", tla, cfg);
            std::fs::write(dir.path().join("PC6.csv"), "row\n").unwrap();
            let (code, v) = check_in(dir.path(), "PC6", b, extra);
            assert_eq!(code, Some(10), "{b} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["kind"], "postcondition",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(v["violation"]["property"], "Post", "{b} {extra:?}: {v}");
            assert_eq!(rows(dir.path(), "PC6.csv"), 2, "{b} {extra:?}");
        }
    }
}

/// TLC 2.19 prints `n = 1`, what `N` read before `W` appended, in every state of the aliased
/// trace of `Inv`'s violation (exit 12, 3 states)
#[test]
fn an_alias_reads_the_files_as_startup_did() {
    let tla = "---- MODULE AL2 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nN == CSVRecords(\"AL2.csv\")\nW == CSVWrite(\"%1$s\", <<\"row\">>, \"AL2.csv\")\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == x < 2\nAl == [x |-> x, n |-> N]\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "AL2", tla, cfg);
        std::fs::write(dir.path().join("AL2.csv"), "row\n").unwrap();
        let (code, v) = check_in(dir.path(), "AL2", b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        let got: Vec<(i64, i64)> = trace
            .iter()
            .map(|s| {
                (
                    s["vars"]["x"].as_i64().expect("x"),
                    s["vars"]["n"].as_i64().expect("n"),
                )
            })
            .collect();
        assert_eq!(got, [(0, 1), (1, 1), (2, 1)], "{b}: {v}");
        assert_eq!(rows(dir.path(), "AL2.csv"), 2, "{b}");
    }
}

/// TLC evaluates the ASSUMEs at startup, after the constant definitions, so `Post` reads the
/// row the ASSUME appended: TLC 2.19 prints "assumed" once, finds no error, 3 distinct of 3
/// generated states, depth 3, and leaves 2 rows. The second evaluation skipped the ASSUME and
/// read the file as it was before it, so `Post` was false (exit 10)
#[test]
fn a_postcondition_reads_what_an_assume_wrote() {
    let tla = "---- MODULE AW2 ----\nEXTENDS Naturals, TLC, CSV\nASSUME PrintT(\"assumed\") /\\ CSVWrite(\"%1$s\", <<\"row\">>, \"AW2.csv\")\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == TLCGet(\"distinct\") >= 0 /\\ CSVRecords(\"AW2.csv\") = 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--compact", "16"][..]] {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "AW2", tla, cfg);
            std::fs::write(dir.path().join("AW2.csv"), "row\n").unwrap();
            let (code, v) = check_in(dir.path(), "AW2", b, extra);
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (3, 3, 3), "{b} {extra:?}: {v}");
            assert_eq!(
                v["postcondition"]["checked"][0]["outcome"], "true",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(
                v["prints"],
                serde_json::json!(["\"assumed\""]),
                "{b} {extra:?}: {v}"
            );
            assert_eq!(rows(dir.path(), "AW2.csv"), 2, "{b} {extra:?}");
        }
    }
}

/// `--build-only` builds the model without the constants' prints and writes, so building and
/// then checking writes the row once, as one TLC run does; constants that need a process's
/// output to generate still run it, as the build needs it
#[test]
fn build_only_makes_no_writes_the_check_makes() {
    let tla = "---- MODULE G1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nC == PrintT(\"const\") /\\ CSVWrite(\"%1$s\", <<\"c\">>, \"G1.csv\")\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(
            dir.path(),
            "G1",
            tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let (code, v) = check_in(dir.path(), "G1", b, &["--build-only"]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert!(
            !dir.path().join("G1.csv").exists(),
            "{b}: --build-only wrote"
        );
        assert_eq!(v["prints"], Value::Array(Vec::new()), "{b}: {v}");
        let (code, v) = check_in(dir.path(), "G1", b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["\"const\""]), "{b}: {v}");
        assert_eq!(rows(dir.path(), "G1.csv"), 1, "{b}");
    }
}

/// The ASSUME's command takes the time as an argument it ignores and sleeps past the second,
/// so an after-check evaluation that read the clock again missed the recorded run and started
/// the process a second time, leaving 2 rows and a false `Post` (exit 10). TLC 2.19 runs it
/// once: no error, 3 distinct of 3 generated states, depth 3, 1 row
#[test]
fn a_postcondition_replays_the_startup_process_and_clock() {
    let tla = "---- MODULE RT1 ----\nEXTENDS Naturals, TLC, CSV, IOUtils\nVARIABLE x\nASSUME IOExec(<<\"/bin/sh\", \"-c\", \"sleep 2; echo row >> RT1.csv\", ToString(JavaTime)>>).exitValue = 0\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == TLCGet(\"distinct\") = 3 /\\ CSVRecords(\"RT1.csv\") = 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "RT1", tla, cfg);
        std::fs::write(dir.path().join("RT1.csv"), "").unwrap();
        let (code, v) = check_in(dir.path(), "RT1", b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "{b}: {v}");
        assert_eq!(
            v["postcondition"]["checked"][0]["outcome"], "true",
            "{b}: {v}"
        );
        assert_eq!(rows(dir.path(), "RT1.csv"), 1, "{b}");
    }
}

/// A false ASSUME fails the build whatever the build skipped, so `--build-only` stops with
/// TLC's assumption error (exit 10) without printing or writing: it retried with the effects
/// performed whenever it had skipped any, and printed "assume" and wrote the row
#[test]
fn a_failed_build_only_makes_no_prints_or_writes() {
    let tla = "---- MODULE BF1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nASSUME PrintT(\"assume\") /\\ CSVWrite(\"%1$s\", <<\"row\">>, \"BF1.csv\") /\\ FALSE\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "BF1", tla, cfg);
        std::fs::write(dir.path().join("BF1.csv"), "").unwrap();
        let (code, v) = check_in(dir.path(), "BF1", b, &["--build-only"]);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["prints"], Value::Array(Vec::new()), "{b}: {v}");
        assert_eq!(rows(dir.path(), "BF1.csv"), 0, "{b}");
    }
}

/// An effectful startup definition that constructs a record with non-sorted fields must keep
/// its constructor field order when referenced in an ALIAS, printing the startup message once:
/// TLC prints `info = [z |-> 1, a |-> 2]` in both states of the trace (exit 12)
#[test]
fn an_alias_keeps_record_field_order_from_a_cached_startup_definition() {
    let tla = "---- MODULE AO1 ----\nEXTENDS Naturals, TLC\nVARIABLE x\nR == IF PrintT(\"startup\") THEN [z |-> 1, a |-> 2] ELSE [z |-> 3, a |-> 4]\nInit == x = 0\nNext == x' = x + 1\nInv == x = 0\nShow == [info |-> R, x |-> x]\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Show\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "AO1", tla, cfg);
        let (code, v) = check_in(dir.path(), "AO1", b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["\"startup\""]), "{b}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 2, "{b}: {v}");
        for (i, step) in trace.iter().enumerate() {
            assert_eq!(
                step["tla"]["info"], "[z |-> 1, a |-> 2]",
                "{b} state {i}: {v}"
            );
            assert_eq!(step["tla"]["x"], i.to_string(), "{b} state {i}: {v}");
        }
    }
}

/// `Before` reads `graph.dot` once at startup before `--dump-dot graph.dot` writes the state
/// graph, while `POSTCONDITION`'s own `CSVRecords("graph.dot")` reads the live file after the
/// search finishes: TLC exits 10 (`Post` false)
#[test]
fn a_postcondition_reads_live_dump_file_after_startup_snapshot() {
    let tla = "---- MODULE DR1 ----\nEXTENDS Naturals, TLC, CSV\nVARIABLE x\nBefore == CSVRecords(\"graph.dot\")\nInit == x = 0\nNext == x < 500 /\\ x' = x + 1\nInv == x \\in 0..500\nPost == TLCGet(\"distinct\") = 501 /\\ CSVRecords(\"graph.dot\") = Before\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "DR1", tla, cfg);
        std::fs::write(dir.path().join("graph.dot"), "").unwrap();
        let (code, v) = check_in(dir.path(), "DR1", b, &["--dump-dot", "graph.dot"]);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["violation"]["kind"], "postcondition", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Post", "{b}: {v}");
    }
}

/// `Started == JavaTime` is a constant-level definition that TLC evaluates once at startup
/// before `ASSUME` sleeps and writes the later timestamp, so `Post` is false (exit 10)
#[test]
fn a_startup_clock_definition_evaluates_before_assumes() {
    let tla = "---- MODULE SC1 ----\nEXTENDS Naturals, Sequences, TLC, CSV, IOUtils\nVARIABLE x\nStarted == JavaTime\nASSUME IOExec(<<\"/bin/sh\", \"-c\", \"sleep 2; date +%s > time.csv\">>).exitValue = 0\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nPost == TLCGet(\"distinct\") = 3 /\\ Started >= atoi(CSVRead(<<\"n\">>, \",\", \"time.csv\")[1].n)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "SC1", tla, cfg);
        let (code, v) = check_in(dir.path(), "SC1", b, &[]);
        assert_eq!(code, Some(10), "{b}: {v}");
        assert_eq!(v["violation"]["kind"], "postcondition", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Post", "{b}: {v}");
    }
}

/// A record field ALIAS's shape check finds missing evaluated its operand once to look and
/// again for the value, so an Assert in a startup definition wrote the file twice. TLC 2.19
/// appends one row, so `Post` reads 1 row and is false (exit 10)
#[test]
fn a_startup_assert_writes_once() {
    let tla = "---- MODULE DoubleWrite ----\nEXTENDS Integers, TLC, CSV\nVARIABLE x\nSetup == [ok |-> Assert(CSVWrite(\"%1$s\", <<1>>, \"events.csv\"), \"unexpected\"), a |-> 0]\nInit == x = Setup.a\nNext == UNCHANGED x\nPost == TLCGet(\"distinct\") = 1 /\\ CSVRecords(\"events.csv\") # 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--no-trace"][..]] {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "DoubleWrite", tla, cfg);
            let (code, v) = check_in(dir.path(), "DoubleWrite", b, extra);
            assert_eq!(code, Some(10), "{b} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["kind"], "postcondition",
                "{b} {extra:?}: {v}"
            );
            assert_eq!(v["violation"]["property"], "Post", "{b} {extra:?}: {v}");
            assert_eq!(rows(dir.path(), "events.csv"), 1, "{b} {extra:?}");
        }
    }
}

/// The same twice-evaluated operand printed a startup PrintT twice; TLC 2.19 prints
/// "started" once and finds no error in its 1 state
#[test]
fn a_startup_assert_prints_once() {
    let tla = "---- MODULE DoublePrint ----\nEXTENDS Integers, TLC\nVARIABLE x\nSetup == [b |-> Assert(PrintT(\"started\"), \"unexpected\"), a |-> 0]\nInit == x = Setup.a\nNext == UNCHANGED x\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "DoublePrint", tla, cfg);
        let (code, v) = check_in(dir.path(), "DoublePrint", b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["\"started\""]), "{b}: {v}");
        assert_eq!(counts(&v).0, 1, "{b}: {v}");
    }
}

/// TLC appends one row and passes with 132 generated, 66 distinct, depth 1. The process
/// forces pending writes to disk before ToString makes the generator retry with an enum
#[cfg(unix)]
#[test]
fn nullable_retry_keeps_the_first_write() {
    if !Path::new("/usr/bin/true").is_file() {
        return;
    }
    let append = r#"ASSUME CSVWrite("%s", <<1>>, "out.csv")"#;
    let run = r#"ASSUME IOExec(<<"/usr/bin/true">>).exitValue = 0"#;
    let read = r#"ASSUME CSVRecords("out.csv") = 1"#;
    let show = r#"ToString(x) # """#;
    let cfg = "INIT Init\nNEXT Next\nCONSTANT NULL = NULL\nINVARIANT Inv\n";
    for (startup, inv) in [
        ([append, run, ""], show),
        ([append, run, read], show),
        ([run, append, read], show),
        ([append, run, read], r"x = NULL \/ x.f <= 64"),
    ] {
        let tla = format!(
            r"---- MODULE Retry ----
EXTENDS Naturals, TLC, CSV, IOUtils
CONSTANT NULL
VARIABLE x
{}
Init == x \in {{NULL}} \cup [f : 0..64]
Next == UNCHANGED x
Inv == {inv}
====
",
            startup.join("\n")
        );
        for backend in BACKENDS {
            let dir = tempdir().unwrap();
            let (p, c) = write_spec(dir.path(), "Retry", &tla, cfg);
            let csv = dir.path().join("out.csv");
            if backend == "jit" && startup == [append, run, read] && inv == show {
                let probe = crate::harness::gen_cmd()
                    .current_dir(dir.path())
                    .args(["--no-effects", arg(&p), arg(&c), "probe.rs"])
                    .output()
                    .unwrap();
                assert!(!probe.status.success());
                assert!(String::from_utf8_lossy(&probe.stderr).contains("--no-effects"));
                assert!(!csv.exists());
            }
            let (code, v) = check_in(dir.path(), "Retry", backend, &[]);
            let at = format!("{tla} on {backend}: {v}");
            assert_eq!(std::fs::read(csv).unwrap(), b"1\n", "{at}");
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(counts(&v), (66, 132, 1), "{at}");
            if v["cpu_backend"] != "interp" {
                let retried = v["notes"].as_array().unwrap().iter().any(|note| {
                    note.as_str()
                        .unwrap()
                        .contains("variant records the model failed")
                });
                assert_eq!(retried, inv == show, "{at}");
            }
        }
    }
}

/// A spec defining `Prep`, which starts a process that appends a line to `log.txt` and gives
/// the count of lines, with `init` as its initial predicate
fn process_spec(init: &str) -> String {
    format!(
        "---- MODULE P ----\nEXTENDS Naturals, TLC, IOUtils\nCONSTANT C\nVARIABLE x\nPrep == IOExec(<<\"/bin/sh\", \"-c\", \"echo r >> log.txt; wc -l < log.txt\">>).stdout\nInit == {init}\nNext == x' = x\n====\n"
    )
}

/// TLC implements `IOExec` with `minLevel = 1`, so it never computes `Prep` at startup: an
/// unused one starts no process (exit 0, 1 distinct, 2 generated, no `log.txt`). The cfg's
/// `C <- Prep` starts it once for the substitution and again at each use of `C`, printing
/// `"2\n"`, or once when the spec never reads `C`. Every backend refuses the substitution
/// before it starts a process (TLC 2026.11.28)
#[test]
fn a_process_definition_runs_only_where_tlc_runs_it() {
    let unused = "INIT Init\nNEXT Next\nCONSTANT C = 1\nCHECK_DEADLOCK FALSE\n";
    let substituted = "INIT Init\nNEXT Next\nCONSTANT C <- Prep\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempdir().unwrap();
        write_spec(dir.path(), "P", &process_spec("x = 0"), unused);
        let (code, v) = check_in(dir.path(), "P", b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
        assert!(!dir.path().join("log.txt").exists(), "{b}: {v}");

        for init in ["x = 0 /\\ PrintT(C)", "x = 0"] {
            let dir = tempdir().unwrap();
            write_spec(dir.path(), "P", &process_spec(init), substituted);
            let (code, v) = check_in(dir.path(), "P", b, &[]);
            assert_eq!(code, Some(1), "{b} {init}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{b} {init}: {v}");
            assert_eq!(v["prints"], serde_json::json!([]), "{b} {init}: {v}");
            assert!(v["stats"].is_null(), "{b} {init}: {v}");
            assert!(!dir.path().join("log.txt").exists(), "{b} {init}: {v}");
        }
    }
}
